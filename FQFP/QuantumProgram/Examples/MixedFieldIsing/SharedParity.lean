/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Parametric.MultiControl
import all Mathlib.Data.List.Sort

/-!
# Shared parity computations in a four-site Ising step

Alternating the two ring matchings lets four fields retain the parities of two disjoint edges.
The certificate compares computational-basis paths in neighboring layouts. It records Hadamard
signs and the exponents of all phase factors, including global phases.
-/

@[expose] public section

namespace QuantumProgram.Examples.MixedFieldIsing

open Parametric Qudit

/-- Ordered one-qubit register at a site of the ring. -/
abbrev wire (i : Fin 4) : Fin 1 ↪ Fin 4 :=
  ⟨fun _ => i, Function.injective_of_subsingleton _⟩

namespace SharedParity

open CategoryTheory Complex
open scoped TensorProduct

private abbrev Bits (n : ℕ) := Fin n → Fin 2
private noncomputable abbrev ket {n : ℕ} (x : Bits n) := registerBasis (ZBasis 2) n x
private noncomputable abbrev scaleH : ℂ := ((Real.sqrt 2 : ℂ)⁻¹)

private theorem hbit (b : Fin 2) : Qubit.H.asHom (ZBasis 2 b) =
    scaleH • (ZBasis 2 0 + (if b = 0 then ZBasis 2 1 else -ZBasis 2 1)) := by
  rw [Qubit.H, matrixToEnd_apply_basis, Fin.sum_univ_two]
  fin_cases b <;> simp [smul_add, scaleH]

private theorem word_succ {n : ℕ} (x : Bits (n + 1)) :
    ket x = ZBasis 2 (x 0) ⊗ₜ[ℂ] ket (Fin.tail x) := by
  simp only [ket, registerBasis_apply]
  rfl

private theorem hsite {n : ℕ} (i : Fin n) (x : Bits n) :
    (Register.site (fun _ => Qubit) i).liftOperator Qubit.H.asHom.hom (ket x) =
      scaleH • (ket (Function.update x i 0) +
        (if x i = 0 then ket (Function.update x i 1) else -ket (Function.update x i 1))) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [smul_add, apply_ite (fun z : (qubitMemory (n + 1)).state => scaleH • z), smul_neg]
    rw [word_succ x, word_succ (Function.update x i 0), word_succ (Function.update x i 1)]
    cases i using Fin.cases with
    | zero =>
      change Qubit.H.asHom.hom (ZBasis 2 (x 0)) ⊗ₜ[ℂ] ket (Fin.tail x) = _
      rw [hbit]
      by_cases h : x 0 = 0 <;>
        simp [h, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', smul_add,
        TensorProduct.neg_tmul] <;> rfl
    | succ j =>
      change ZBasis 2 (x 0) ⊗ₜ[ℂ]
        ((Register.site (fun _ => Qubit) j).liftOperator Qubit.H.asHom.hom (ket (Fin.tail x))) = _
      rw [ih]
      by_cases h : x j.succ = 0 <;>
        simp [h, Fin.tail, Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Fin.tail_update_succ, smul_add, TensorProduct.tmul_add,
          TensorProduct.tmul_smul, TensorProduct.tmul_neg] <;> rfl

/-- A four-wire instruction with one of three symbolic phase parameters. -/
inductive Gate where
  | h (i : Fin 4)
  | cx (wires : Fin 2 ↪ Fin 4)
  | phase (i : Fin 4) (a : Fin 3)
  | scalar (a : Fin 3)

/-- Instantiate the angles at the instruction's ordered operands. -/
def Gate.emit (θ : Fin 3 → ℝ) : Gate → Instruction 4
  | .h i => .h (wire i)
  | .cx r => .cnot r
  | .phase i a => .phase (θ a) (wire i)
  | .scalar a => .globalPhase (θ a)

private structure Term where
  bits : Bits 4
  neg : Bool := false
  powers : Fin 3 → ℕ := fun _ => 0
  deriving DecidableEq

private def Term.bump (v : Term) (a : Fin 3) : Term :=
  {v with powers := Function.update v.powers a (v.powers a + 1)}

private def branch (g : Gate) (v : Term) : List Term :=
  match g with
  | .cx r => [{v with bits := Function.update v.bits (r 1) (v.bits (r 0) + v.bits (r 1))}]
  | .scalar a => [v.bump a]
  | .phase i a => [if v.bits i = 1 then v.bump a else v]
  | .h i => [{v with bits := Function.update v.bits i 0},
      {v with bits := Function.update v.bits i 1, neg := if v.bits i = 0 then v.neg else !v.neg}]

private def paths : List Gate → Term → List Term
  | [], v => [v]
  | g :: gs, v => (branch g v).flatMap (paths gs)

private noncomputable def weight (θ : Fin 3 → ℝ) (v : Term) : ℂ :=
  (if v.neg then -1 else 1) * ∏ j, (exp ((θ j : ℂ) * I)) ^ v.powers j

private noncomputable def evalTerm (θ : Fin 3 → ℝ) (v : Term) := weight θ v • ket v.bits

private theorem weight_bump (θ : Fin 3 → ℝ) (v : Term) (a : Fin 3) :
    weight θ (v.bump a) = exp ((θ a : ℂ) * I) * weight θ v := by
  cases hn : v.neg <;> fin_cases a <;>
    simp [weight, Term.bump, hn, Fin.prod_univ_three, pow_succ] <;> ring

private def hadamardCount : Gate → ℕ | .h _ => 1 | _ => 0

private theorem branch_sound (θ : Fin 3 → ℝ) (g : Gate) (v : Term) :
    (g.emit θ).program.toOperator (evalTerm θ v) =
      scaleH ^ hadamardCount g • ((branch g v).map (evalTerm θ)).sum := by
  cases g with
  | cx r =>
    simp only [Gate.emit, evalTerm, branch, hadamardCount, pow_zero, one_smul,
      List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, map_smul]
    rw [cnot_apply_registerBasis]
    rfl
  | scalar a =>
    simp [Gate.emit, evalTerm, branch, hadamardCount, toOperator_globalPhase,
      weight_bump, smul_smul, mul_comm]
    rfl
  | phase i a =>
    have hp := multiControlledPhase_apply_registerBasis [] i (by simp) (θ a) v.bits
    change (Instruction.phase (θ a) (wire i)).program.toOperator (ket v.bits) = _ at hp
    by_cases h : v.bits i = 1 <;> simp [Gate.emit, evalTerm, branch, hadamardCount, map_smul, hp, h,
      weight_bump, smul_smul, mul_comm]
    rfl
  | h i =>
    have hh := orderedLift_site (fun _ : Fin 4 => Qubit) (wire i) 0 Qubit.H.asHom.hom
    change (Instruction.h (wire i)).program.toOperator = _ at hh
    simp only [Gate.emit, evalTerm, map_smul, hh, hsite, hadamardCount, pow_one, branch,
      List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change _ • (scaleH • (_ + (if v.bits i = 0 then _ else _))) = _
    by_cases h : v.bits i = 0 <;> cases hn : v.neg <;>
      simp [weight, h, hn, smul_add, smul_comm (∏ j, _) scaleH]

private theorem paths_sound (θ : Fin 3 → ℝ) (gs : List Gate) (v : Term) :
    denote (gs.map (Gate.emit θ)) (evalTerm θ v) =
      scaleH ^ (gs.map hadamardCount).sum • ((paths gs v).map (evalTerm θ)).sum := by
  induction gs generalizing v with
  | nil => simp [paths, StraightLine.denote_nil]
  | cons g gs ih =>
    simp only [List.map_cons, StraightLine.denote_cons, mul_apply_eq_comp, branch_sound, map_smul,
      map_list_sum, List.map_map, List.sum_cons, pow_add, paths, List.flatMap_def,
      List.map_flatten, List.sum_flatten, List.map_map]
    simp only [Function.comp_def, ih, mul_smul, List.smul_sum, List.map_map]

-- Compare sorted path signatures using only finite bit values and exact integer exponents.
private def signature (v : Term) : List ℕ :=
  [(v.bits 0).val, (v.bits 1).val, (v.bits 2).val, (v.bits 3).val, v.neg.toNat,
    v.powers 0, v.powers 1, v.powers 2]

private theorem signature_injective : Function.Injective signature := by
  rintro ⟨x, b, p⟩ ⟨y, c, q⟩ h
  simp only [signature, List.cons.injEq, and_true] at h
  obtain ⟨hx₀, hx₁, hx₂, hx₃, hb, hp₀, hp₁, hp₂⟩ := h
  congr 1
  · funext i
    apply Fin.ext
    fin_cases i <;> assumption
  · cases b <;> cases c <;> simp_all
  · funext i
    fin_cases i <;> assumption

private def spectrum (gs : List Gate) (x : Bits 4) :=
  ((paths gs {bits := x}).map signature).insertionSort (fun a b => (compare a b).isLE = true)

private theorem spectrum_sound {lhs rhs : List Gate} {x : Bits 4}
    (h : spectrum lhs x = spectrum rhs x) :
    (paths lhs {bits := x}).Perm (paths rhs {bits := x}) := by
  apply (List.map_perm_map_iff signature_injective).mp
  have perm (gs : List Gate) :
      (spectrum gs x).Perm ((paths gs {bits := x}).map signature) := List.perm_insertionSort _ _
  exact (perm lhs).symm.trans (h ▸ perm rhs)

private def agrees (lhs rhs : List Gate) : Prop :=
  (lhs.map hadamardCount).sum = (rhs.map hadamardCount).sum ∧ ∀ a b c d : Fin 2,
    spectrum lhs ![a, b, c, d] = spectrum rhs ![a, b, c, d]

private instance (lhs rhs : List Gate) : Decidable (agrees lhs rhs) := by
  unfold agrees
  infer_instance

private theorem agrees_sound {lhs rhs : List Gate} (h : agrees lhs rhs) (θ : Fin 3 → ℝ) :
    denote (lhs.map (Gate.emit θ)) = denote (rhs.map (Gate.emit θ)) := by
  apply (registerBasis (ZBasis 2) 4).toBasis.ext
  intro x
  have v : evalTerm θ {bits := x} = ket x := by simp [evalTerm, weight]
  have hx : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
  have hs := h.2 (x 0) (x 1) (x 2) (x 3)
  rw [hx] at hs
  change denote _ (ket x) = denote _ (ket x)
  rw [← v, paths_sound, paths_sound, h.1, ((spectrum_sound hs).map (evalTerm θ)).sum_eq]

/-- The matching on edges 0–1 and 2–3. -/
def evenBonds : List (Fin 2 ↪ Fin 4) := [cnotWires 0 1 (by decide), cnotWires 2 3 (by decide)]

/-- The complementary matching on edges 1–2 and 3–0. -/
def oddBonds : List (Fin 2 ↪ Fin 4) := [cnotWires 1 2 (by decide), cnotWires 3 0 (by decide)]

/-- Emit the two phase rotations on each edge, optionally computing and restoring its parity. -/
def bondMatching (edges : List (Fin 2 ↪ Fin 4)) (compute uncompute : Bool) : List Gate :=
  edges.flatMap fun r => (if compute then [.cx r] else []) ++
    [.phase (r 0) 1, .scalar 2, .phase (r 1) 0] ++ (if uncompute then [.cx r] else [])

/-- Bond layer starting and ending in the computational basis. -/
def restoredBonds := bondMatching evenBonds true true ++ bondMatching oddBonds true true

/-- The basis change on all four sites of the ring. -/
def hadamards : List Gate := (List.finRange 4).map Gate.h

/-- Scalar phases of the four site rotations. -/
def fieldScalars : List Gate := (List.replicate 4 [Gate.scalar 1, Gate.scalar 2]).flatten

/-- The two implementations compared at a single cut of the Suzuki step. -/
structure Block where
  /-- Gates assuming the ordinary wire layout. -/
  restored : List Gate
  /-- Gates in the layout carrying parities through the field. -/
  shared : List Gate

/-- A bond layer or a field on the indicated matching. -/
inductive Layer where
  | bonds (gates : List Gate)
  | field (carry : Option (List (Fin 2 ↪ Fin 4)))

/-- The matching changes across the first four fields. The fifth uses the ordinary layout. -/
def layer : Fin 11 → Layer :=
  let a := bondMatching evenBonds
  let b := bondMatching oddBonds
  ![.bonds (a true true ++ b true false), .field (some oddBonds),
    .bonds (b false true ++ a true false), .field (some evenBonds),
    .bonds (a false true ++ b true false), .field (some oddBonds),
    .bonds (b false true ++ a true false), .field (some evenBonds),
    .bonds (a false true ++ b true true), .field none, .bonds restoredBonds]

/-- Divide a field at its two transversal Hadamards for the path comparison. -/
def Layer.piece : Layer → Fin 3 → Block
  | .bonds gates => ![⟨restoredBonds, gates⟩, ⟨[], []⟩, ⟨[], []⟩]
  | .field carry =>
    let phases := (List.finRange 4).map fun i => Gate.phase i 0
    let middle := carry.elim phases fun edges =>
      let targets := edges.map fun r => Gate.phase (r 1) 0
      targets ++ edges.map Gate.cx ++ targets
    ![⟨fieldScalars ++ hadamards, fieldScalars ++ hadamards⟩,
      ⟨phases, middle⟩, ⟨hadamards, hadamards⟩]

/-- The restored and shared instruction lists of one entire layer. -/
def block (i : Fin 11) : Block :=
  let p := (layer i).piece
  ⟨(p 0).restored ++ (p 1).restored ++ (p 2).restored,
    (p 0).shared ++ (p 1).shared ++ (p 2).shared⟩

private def swapMatching (edges : List (Fin 2 ↪ Fin 4)) : List Gate :=
  edges.flatMap fun r => [.cx r, .cx (reverseWires r), .cx r]

-- These basis changes witness the layout at each cut. Only blocks enter the emitted circuit.
private def frame : Fin 12 → List Gate :=
  let b := swapMatching oddBonds
  let ba := b ++ swapMatching evenBonds
  let bab := ba ++ b
  let even := evenBonds.map Gate.cx
  let odd := oddBonds.map Gate.cx
  ![[], odd, b ++ odd, b ++ even, ba ++ even, ba ++ odd, bab ++ odd, bab ++ even,
    even, [], [], []]

private def dual (g : Gate) : Gate := match g with
  | .cx r => .cx (reverseWires r)
  | _ => g

private def cut (i : Fin 11) : Fin 4 → List Gate :=
  let enter := frame i.castSucc
  let leave := frame i.succ
  match layer i with
  | .bonds _ => ![enter, leave, leave, leave]
  | .field _ => ![enter, enter.map dual, leave.map dual, leave]

private theorem certificates (i : Fin 11) (j : Fin 3) :
    agrees (cut i j.castSucc ++ ((layer i).piece j).shared)
      (((layer i).piece j).restored ++ cut i j.succ) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Emit eleven consecutive blocks with their own angle assignments. -/
def body (select : Block → List Gate) (θ : Fin 11 → Fin 3 → ℝ) : List (Instruction 4) :=
  let emit (i : Fin 11) := (select (block i)).map (Gate.emit (θ i))
  emit 0 ++ emit 1 ++ emit 2 ++ emit 3 ++ emit 4 ++ emit 5 ++
    emit 6 ++ emit 7 ++ emit 8 ++ emit 9 ++ emit 10

private def Rel (input output : Operator (qubitMemory 4)) (short orig : List (Instruction 4)) :=
  denote short * input = output * denote orig

private theorem Rel.append {u v w : Operator (qubitMemory 4)} {s t a b : List (Instruction 4)}
    (h : Rel u v s a) (k : Rel v w t b) : Rel u w (s ++ t) (a ++ b) := by
  unfold Rel at *
  simp only [StraightLine.denote_append] at *
  rw [mul_assoc, h, ← mul_assoc, k, mul_assoc]

private noncomputable def layout (gs : List Gate) := denote (gs.map (Gate.emit (fun _ => 0)))

private theorem part (i : Fin 11) (θ : Fin 3 → ℝ) :
    Rel (layout (frame i.castSucc)) (layout (frame i.succ))
      ((block i).shared.map (Gate.emit θ)) ((block i).restored.map (Gate.emit θ)) := by
  have independent (j : Fin 4) : denote ((cut i j).map (Gate.emit θ)) = layout (cut i j) := by
    fin_cases i <;> fin_cases j <;> rfl
  have localRel (j : Fin 3) : Rel (layout (cut i j.castSucc)) (layout (cut i j.succ))
      (((layer i).piece j).shared.map (Gate.emit θ))
      (((layer i).piece j).restored.map (Gate.emit θ)) := by
    unfold Rel
    simpa only [List.map_append, StraightLine.denote_append, independent] using
      agrees_sound (certificates i j) θ
  have enter : cut i (0 : Fin 3).castSucc = frame i.castSucc := by
    unfold cut
    cases layer i <;> rfl
  have leave : cut i (2 : Fin 3).succ = frame i.succ := by
    unfold cut
    cases layer i <;> rfl
  simpa only [block, List.map_append, enter, leave] using
    ((localRel 0).append (localRel 1)).append (localRel 2)

/-- Sharing parities across four fields preserves the operator for arbitrary layer angles. -/
theorem denote_body (θ : Fin 11 → Fin 3 → ℝ) : denote (body Block.shared θ) =
    denote (body Block.restored θ) := by
  have h (i : Fin 11) := part i (θ i)
  have joined := ((((((((((h 0).append (h 1)).append (h 2)).append (h 3)).append (h 4)).append
    (h 5)).append (h 6)).append (h 7)).append (h 8)).append (h 9)).append (h 10)
  change denote (body Block.shared θ) * 1 = 1 * denote (body Block.restored θ) at joined
  simpa only [mul_one, one_mul] using joined

end SharedParity

end QuantumProgram.Examples.MixedFieldIsing
