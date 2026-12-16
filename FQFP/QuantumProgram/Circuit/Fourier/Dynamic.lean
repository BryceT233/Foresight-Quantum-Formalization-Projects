/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch5/Problem5_2.lean: recursive Fourier readout with classical phase feedback.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Fourier.Semiclassical
public import FQFP.QuantumProgram.Circuit.Dynamic
public import FQFP.QuantumProgram.Logic.Register.WeakestPrecondition
import Mathlib.Data.List.Sort

/-! # Dynamic semiclassical Fourier readout

Each instruction measures one wire in a basis chosen by the classical prefix.
The output store is in logical order, whereas the measured qubits stay on their
physical wires. The branch semantics makes this register reversal explicit.
-/

@[expose] public noncomputable section

open CategoryTheory DaggerCategory Qudit Qudit.Qubit
open scoped TensorProduct

namespace QuantumProgram.FourierIteration

namespace Feedback

variable {n : ℕ}

/-- Logical transcript, written from the last position to the first. -/
abbrev Word (n : ℕ) := Fin n → Fin 2

/-- Only one-wire readout instructions are needed. -/
abbrev Circuit (n : ℕ) := DynamicCircuit (Word n)
  (RegisterReadout (Word n) (fun _ : Fin n => Qubit))
  (fun g : Empty => g.elim)

/-- Use the standard compiler with the instruments and updates carried by the labels. -/
def compile (c : Circuit n) : Command (Word n) (Fin n) (Memory n) :=
  c.compile (D := fun _ => Qubit) (fun g => g.elim) (fun _ m => m)

/-- The single physical wire selected at this step. -/
def wire (i : Fin n) : Fin 1 ↪ Fin n := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim ..⟩

/-- Embed a single-qubit operator into the one-wire register. -/
def localLift := (Register.site (fun _ : Fin 1 => Qubit) 0).liftOperator

variable [NeZero n]

/-- Kraus operator for a phase correction followed by Hadamard and Z readout.
The measured qubit is retained in the reported computational basis state. -/
def localOp (s : Word n) (k : Fin n) (b : Fin 2) : Operator Qubit :=
  Operator.outer (ZBasis 2 b) (feedbackKet (Function.update s k b) k).val

/-- Decompose a native readout into the adjoint basis change and Z projection.
The phase is chosen entirely from the transcript before this measurement. -/
theorem localOp_eq (s : Word n) (k : Fin n) (b : Fin 2) :
    localOp s k b = (POVM.ofBasis (ZBasis 2)).op b ∘ₗ
      (Qubit.H.asHom ≫ (phaseShift (-feedbackAngle s k)).asHom).hom.adjoint := by
  have ha : feedbackAngle (Function.update s k b) k = feedbackAngle s k :=
    feedbackAngle_congr k fun _ hj => Function.update_of_ne hj.ne' _ _
  apply LinearMap.ext
  intro x
  simp only [localOp, feedbackKet, Function.update_self, ha, POVM.ofBasis,
    Operator.outer_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rfl

lemma localOp_effect (s : Word n) (k : Fin n) (b : Fin 2) :
    (localOp s k b).adjoint * localOp s k b = (feedbackMeasurement s k).op b := by
  let t := Function.update s k b
  have he : feedbackMeasurement s k = feedbackMeasurement t k :=
    feedbackMeasurement_congr k fun j hj => (Function.update_of_ne hj.ne' _ _).symm
  have hb : (feedbackMeasurement t k).op b = Operator.outer (feedbackKet t k).val
      (feedbackKet t k).val := by simpa [t] using feedbackMeasurement_op t k
  rw [he, hb, localOp, Operator.adjoint_outer, Operator.mul_outer, Operator.outer_apply,
    (ZBasis 2).inner_eq_ite, ite_eq_left rfl, one_smul]

/-- Native one-wire instrument, with the register's trailing tensor unit. -/
def localInstrument (s : Word n) (k : Fin n) : Instrument (Memory 1) (Memory 1) (Fin 2) :=
  Instrument.ofOperators (fun b => localLift (localOp s k b)) (by
    change ∑ b, star (localLift (localOp s k b)) * localLift (localOp s k b) = 1
    simp only [← map_star, ← map_mul, ← map_sum]
    change localLift (∑ b, (localOp s k b).adjoint * localOp s k b) = 1
    rw [show (∑ b, (localOp s k b).adjoint * localOp s k b) = 1 by
      simp only [localOp_effect, POVM.sum_op], map_one])

/-- Read the next physical wire and choose the continuation by testing its recorded bit. -/
def tree : List (Fin n) → Word n → Circuit n
  | [], _ => .skip
  | i :: is, s =>
    .seq (.measure (wire i) (m := 2)
      ⟨localInstrument s i.rev, fun b t => Function.update t i.rev b⟩)
      (.ite (fun t => decide (t i.rev = 0))
        (tree is (Function.update s i.rev 0)) (tree is (Function.update s i.rev 1)))

/-- Every path uses exactly one local readout per remaining wire. -/
theorem resourceBound_tree (is : List (Fin n)) (s : Word n) :
    (tree is s).resourceBound (fun g => g.elim) (fun _ _ => 1) = is.length := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [tree, DynamicCircuit.resourceBound, ih, max_self, List.length_cons, Nat.add_comm]

/-- One step acts only on its declared physical site. -/
theorem branch_site (s : Word n) (i : Fin n) (b : Fin 2) :
    (orderedInstrument (fun _ => Qubit) (wire i) (localInstrument s i.rev)).branch b =
      Superoperator.conjugate ((Register.site (fun _ => Qubit) i).liftOperator
        (localOp s i.rev b)) := by
  rw [orderedInstrument_branch]
  change orderedSuperoperator (fun _ => Qubit) (wire i)
    (Superoperator.conjugate (localLift (localOp s i.rev b))) = _
  rw [orderedSuperoperator_conjugate]
  exact congrArg Superoperator.conjugate
    (orderedLift_site (fun _ => Qubit) (wire i) 0 (localOp s i.rev b))

/-- The Kraus operator along one transcript, last instruction on the left. -/
def pathOp (is : List (Fin n)) (y : Word n) : Operator (Memory n) :=
  (is.reverse.map fun i =>
    (Register.site (fun _ => Qubit) i).liftOperator (localOp y i.rev (y i.rev))).prod

lemma pathOp_cons (i : Fin n) (is : List (Fin n)) (y : Word n) :
    pathOp (i :: is) y = pathOp is y *
      (Register.site (fun _ => Qubit) i).liftOperator (localOp y i.rev (y i.rev)) := by
  simp [pathOp]

omit [NeZero n] in
private theorem prod_site_outer (v w : Fin n → UnitState Qubit) :
    ((List.finRange n).reverse.map fun i => (Register.site (fun _ => Qubit) i).liftOperator
      (Operator.outer (v i).val (w i).val)).prod =
      Operator.outer (product v).val (product w).val := by
  induction n with
  | zero =>
    apply LinearMap.ext
    intro x
    change (x : ℂ) = inner ℂ (1 : ℂ) x • (1 : ℂ)
    exact (show ∀ z : ℂ, z = inner ℂ (1 : ℂ) z • (1 : ℂ) by
      simp [RCLike.inner_apply]) x
  | succ n ih =>
    rw [List.finRange_succ, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, ← List.map_reverse, List.map_map]
    let F := Operator.oneTensorHom Qubit (Memory n)
    let ops := (List.finRange n).reverse.map fun i =>
      (Register.site (fun _ => Qubit) i).liftOperator (Operator.outer (v i.succ).val (w i.succ).val)
    change ((List.finRange n).reverse.map (F ∘ fun i =>
      (Register.site (fun _ => Qubit) i).liftOperator
        (Operator.outer (v i.succ).val (w i.succ).val))).prod *
      Operator.tensor (Operator.outer (v 0).val (w 0).val)
      (1 : Operator (Memory n)) = _
    rw [← List.map_map, ← map_list_prod]
    have he : ops.prod = Operator.outer (product (Fin.tail v)).val (product (Fin.tail w)).val :=
      ih (Fin.tail v) (Fin.tail w)
    change F ops.prod * _ = _
    rw [he, show F = Operator.oneTensorHom Qubit (Memory n) from rfl, Operator.oneTensorHom_apply,
      Operator.tensor_mul_tensor, one_mul, mul_one, Operator.tensor_outer]
    rfl

/-- All the local readouts together analyze the feedback product and leave the
physical wires in the bit-reversed computational word. -/
theorem pathOp_full (y : Word n) :
    pathOp (List.finRange n) y =
      Operator.outer (registerBasis (ZBasis 2) n (y ∘ Fin.rev)) (feedbackProduct y).val := by
  simp only [pathOp, localOp, Function.update_eq_self, registerBasis_apply]
  exact prod_site_outer (fun i => UnitState.ofBasis (ZBasis 2) (y i.rev))
    (fun i => feedbackKet y i.rev)

private lemma wp_tree_cons (i : Fin n) (is : List (Fin n)) (s : Word n)
    (B : Assertion (Word n) (Memory n)) (X : Operator (Memory n)) :
    ((wp (compile (tree (i :: is) s)) B s).val * X).trace =
      ∑ b : Fin 2, let t := Function.update s i.rev b
        ((wp (compile (tree is t)) B t).val *
          Superoperator.conjugate ((Register.site (fun _ => Qubit) i).liftOperator
            (localOp s i.rev b)) X).trace := by
  rw [tree, compile, DynamicCircuit.compile, wp_seq, DynamicCircuit.compile,
    wp_measureOnRegister]
  simp only [instrumentEffect, Finset.sum_mul, Operator.trace, map_sum, CPMap.trace_dual]
  apply Finset.sum_congr rfl
  intro b _
  have hb := branch_site s i b
  rw [Instrument.branch] at hb
  rw [hb, DynamicCircuit.compile, wp_ite]
  fin_cases b <;> simp [compile]

omit [NeZero n] in
private lemma agrees_update (i : Fin n) (is : List (Fin n)) (hi : i ∉ is) (s y : Word n)
    (b : Fin 2) :
    (∀ j ∉ is, Function.update s i.rev b (Fin.rev j) = y j.rev) ↔
      b = y i.rev ∧ ∀ j ∉ i :: is, s (Fin.rev j) = y j.rev := by
  constructor
  · intro h
    refine ⟨by simpa using h i hi, fun j hj => ?_⟩
    simp only [List.mem_cons, not_or] at hj
    simpa [Function.update_of_ne (Fin.rev_injective.ne hj.1)] using h j hj.2
  · rintro ⟨hb, h⟩ j hj
    by_cases hji : j = i
    · simp [hji, hb]
    rw [Function.update_of_ne (Fin.rev_injective.ne hji)]
    exact h j (by simp [hji, hj])

private lemma localOp_congr (i : Fin n) (is : List (Fin n)) (hi : ∀ j ∈ is, i < j)
    (s y : Word n) (h : ∀ j ∉ i :: is, s (Fin.rev j) = y j.rev) :
    localOp s i.rev (y i.rev) = localOp y i.rev (y i.rev) := by
  have ha : feedbackAngle (Function.update s i.rev (y i.rev)) i.rev = feedbackAngle y i.rev := by
    apply feedbackAngle_congr
    intro k hk
    have hki : k.rev < i := by simpa using Fin.rev_lt_rev.mpr hk
    have hn : k.rev ∉ i :: is := by
      simp only [List.mem_cons, not_or]
      exact ⟨hki.ne, fun hm => (hi _ hm).not_ge hki.le⟩
    rw [Function.update_of_ne hk.ne']
    simpa using h _ hn
  simp only [localOp, feedbackKet, Function.update_self, Function.update_eq_self, ha]

/-- At every intermediate node only transcripts agreeing on all completed wires
can contribute. The trace pairing tests the surviving branch on arbitrary inputs. -/
theorem wp_tree (is : List (Fin n)) (hs : is.Pairwise (· < ·)) (s y : Word n)
    (B : Assertion (Word n) (Memory n)) (X : Operator (Memory n)) :
    ((wp (compile (tree is s)) (B.mask (· = y)) s).val * X).trace =
      if ∀ j ∉ is, s (Fin.rev j) = y j.rev then
        ((B y).val * Superoperator.conjugate (pathOp is y) X).trace else 0 := by
  induction is generalizing s X with
  | nil =>
    have he : (∀ j ∉ ([] : List (Fin n)), s (Fin.rev j) = y j.rev) ↔ s = y :=
      ⟨fun h => funext fun j => by simpa using h j.rev (by simp), by rintro rfl; simp⟩
    simp only [he, tree, compile, DynamicCircuit.compile, wp_skip]
    by_cases h : s = y
    · subst s
      rw [Assertion.mask_of_pos B (φ := (· = y)) (σ := y) rfl, ite_eq_left rfl]
      change _ = (_ * Superoperator.conjugate (LinearMap.id : Operator (Memory n)) X).trace
      rw [Superoperator.conjugate_id, LinearMap.id_apply]
    rw [Assertion.mask_of_neg B (φ := (· = y)) h, zero_mul, ite_eq_right h]
    exact map_zero _
  | cons i is ih =>
    obtain ⟨hi, ht⟩ := List.pairwise_cons.mp hs
    have hn : i ∉ is := fun h => (hi i h).false
    rw [wp_tree_cons]
    simp only [ih ht, agrees_update i is hn]
    rw [Finset.sum_eq_single (y i.rev)]
    · simp only [true_and]
      split
      next h =>
        rw [localOp_congr i is hi s y h, pathOp_cons, Module.End.mul_eq_comp (pathOp is y),
          Superoperator.conjugate_comp, LinearMap.comp_apply]
      next => rfl
    · intro b _ hb
      simp [hb]
    · simp

end Feedback

open Feedback

variable {n : ℕ} [NeZero n]

/-- Semiclassical QFT as a finite dynamic circuit. The initial transcript is zero. -/
def dynamicReadout (n : ℕ) [NeZero n] : Circuit n := tree (List.finRange n) 0

/-- Each execution needs at most one adaptive single-qubit measurement per wire. -/
theorem resourceBound_dynamicReadout (n : ℕ) [NeZero n] :
    (dynamicReadout n).resourceBound (fun g => g.elim) (fun _ _ => 1) = n := by
  rw [dynamicReadout, resourceBound_tree, List.length_finRange]

/-- The compiled circuit terminates without an address fault or loss of mass. -/
theorem lossless_dynamicReadout (n : ℕ) [NeZero n] :
    Lossless (Feedback.compile (dynamicReadout n)) := by
  unfold Feedback.compile
  exact DynamicCircuit.lossless_compile _ _ (dynamicReadout n)

/-- Charging one unit for each readout bounds the expected cost of the compiled command. -/
theorem costBound_dynamicReadout (n : ℕ) [NeZero n] :
    CostBound { measurementCost := fun _ => 1 } (Feedback.compile (dynamicReadout n)) n := by
  have h := (dynamicReadout n).costBound_compile_of_prices (D := fun _ => Qubit)
    (fun g => g.elim) (fun _ m => m) (fun g => g.elim) (fun _ _ => 1)
    { measurementCost := fun _ => 1 } (fun g => g.elim) (fun _ _ => le_rfl)
  rwa [resourceBound_dynamicReadout] at h

/-- Convert the logical output register to the physical ordering of the measured wires. -/
def physicalOrder (n : ℕ) : UnitaryProgram (Memory n) :=
  UnitaryProgram.permuteSites (ZBasis 2) Fin.revPerm

omit [NeZero n] in
lemma physicalOrder_basis (y : Word n) :
    (physicalOrder n).toOperator (registerBasis (ZBasis 2) n y) =
      registerBasis (ZBasis 2) n (y ∘ Fin.rev) := by
  rw [physicalOrder, registerBasis_apply, registerBasis_apply,
    UnitaryProgram.permuteSites_productState]
  rfl

/-- The measured physical register differs from the logical instrument by wire order only. -/
theorem conjugate_pathOp (y : Word n) (X : Operator (Memory n)) :
    Superoperator.conjugate (pathOp (List.finRange n) y) X =
      Superoperator.conjugate (physicalOrder n).toOperator
        ((semiclassicalInstrument n).branch y X) := by
  rw [pathOp_full, Operator.outer_eq_ket_comp_bra, Superoperator.conjugate_ket_comp_bra,
    semiclassicalInstrument, POVM.measurePrepareInstrument_branch, map_smul,
    Density.op_pure, Superoperator.conjugate_outer, UnitState.coe_ofBasis, physicalOrder_basis]
  rfl

/-- The compiled circuit reproduces each unnormalized branch of the semiclassical
instrument on every input operator and for every output effect. -/
theorem wp_dynamicReadout (y : Word n) (B : Assertion (Word n) (Memory n))
    (X : Operator (Memory n)) :
    ((wp (Feedback.compile (dynamicReadout n)) (B.mask (· = y)) 0).val * X).trace =
      ((B y).val * Superoperator.conjugate (physicalOrder n).toOperator
        ((semiclassicalInstrument n).branch y X)).trace := by
  rw [dynamicReadout, wp_tree _ (List.sortedLT_finRange n).pairwise,
    ite_eq_left (by simp), conjugate_pathOp]

/-- End-to-end deferred measurement for the compiled dynamic circuit and the usual QFT. -/
theorem wp_dynamicReadout_eq_qft (y : Word n) (B : Assertion (Word n) (Memory n))
    (X : Operator (Memory n)) :
    ((wp (Feedback.compile (dynamicReadout n)) (B.mask (· = y)) 0).val * X).trace =
      ((B y).val * Superoperator.conjugate (physicalOrder n).toOperator
        ((POVM.ofBasis (registerBasis (ZBasis 2) n)).luders.branch y
          (Superoperator.conjugate (qftGate n).hom X))).trace := by
  rw [wp_dynamicReadout]
  exact congrArg (fun Z => ((B y).val *
    Superoperator.conjugate (physicalOrder n).toOperator Z).trace) ((defers_qft n) y X).symm

/-- The classical output law needs no quantum wire permutation. -/
theorem wp_dynamicReadout_probability (y : Word n) (ρ : Density (Memory n)) :
    ρ.expectation (wp (Feedback.compile (dynamicReadout n))
      (Assertion.identity.mask (· = y)) 0).val =
        (POVM.ofBasis (registerBasis (ZBasis 2) n)).probability (ρ.map (qftGate n)) y := by
  rw [probability_semiclassical, Density.expectation, Density.expectationComplex,
    dynamicReadout, wp_tree _ (List.sortedLT_finRange n).pairwise, ite_eq_left (by simp),
    pathOp_full, Operator.outer_eq_ket_comp_bra, Superoperator.conjugate_ket_comp_bra]
  change ((1 : Operator (Memory n)) * (_ • _)).trace.re = _
  rw [one_mul, Operator.trace, map_smul, ← Operator.trace, Operator.trace_outer,
    (registerBasis (ZBasis 2) n).inner_eq_ite, ite_eq_left rfl, smul_eq_mul, mul_one]
  rfl

end QuantumProgram.FourierIteration
