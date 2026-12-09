/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for the phase ladder and the output of a Fourier stage.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Register/Fourier.lean
Qhl/Examples/QFTTriple.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Circuit.Fourier.Ladder
public import FQFP.QuantumProgram.Logic.Iteration.ForUnitary

/-!
# The controlled-phase ladder of a Fourier stage

Wire zero carries an equatorial state and the following wires carry computational basis bits.
Each two-wire gate contributes its angle to the first wire precisely when its target is one.
The list program can execute any ordered sublist, including an empty or repeated list.
-/

@[expose] public section

open CategoryTheory MonoidalCategory DaggerCategory Qudit
open scoped TensorProduct

namespace QuantumProgram.FourierLadder

noncomputable section

variable {Store : Type*} {n : ℕ}

/-- The first wire carries the accumulated phase and the tail carries the basis word. -/
def state (x : Fin n → Fin 2) (φ : ℝ) : UnitState (tensorMemory (fun _ : Fin (n + 1) => Qubit)) :=
  (Qubit.phaseState φ).tensor (registerProductState (fun _ => Qubit)
    (fun j => UnitState.ofBasis (ZBasis 2) (x j)))

/-- Controlled phase between wire zero and the indicated wire of the tail. -/
def rung (j : Fin n) (θ : ℝ) : Command Store (Fin (n + 1))
    (tensorMemory (fun _ : Fin (n + 1) => Qubit)) :=
  .checkedGlobalUnitary (fun _ => ![0, j.succ]) (fun _ _ => headPhaseGate j θ)

/-- The one-rung source derivation retains any classical predicate and the entire basis word. -/
theorem sourceDeriv_rung (j : Fin n) (θ φ : ℝ) (x : Fin n → Fin 2) (P : Store → Prop) :
    SourceDerivTot (.ofEffect (Assertion.pure (state x φ)) P) (rung j θ)
      (.ofEffect (Assertion.pure (state x (φ + if x j = 0 then 0 else θ))) P) := by
  refine SourceDerivTot.unitary_pure _ _ (fun _ => state x φ) (fun _ => state x _) ?_ ?_
  · intro σ _ a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm (Fin.succ_ne_zero j)]
  · intro σ _
    let v := Fin.cons (α := fun _ : Fin (n + 1) => UnitState Qubit)
      (Qubit.phaseState φ) (fun i => UnitState.ofBasis (ZBasis 2) (x i))
    have h := phaseGate_productState 0 j.succ (Fin.succ_pos j) θ φ (x j) v rfl rfl
    simp only [registerProductState_succ, Function.update_self, Fin.tail_update_zero, v,
      Fin.tail_cons, Fin.cons_zero] at h
    exact h

/-- Executing a list of rungs accumulates the angles selected by its target bits. -/
theorem derivTot_ladder (θ : Fin n → ℝ) (x : Fin n → Fin 2) (l : List (Fin n)) (φ : ℝ) :
    DerivTot (Store := Store) (Assertion.pure (state x φ)) (.forList l fun j => rung j (θ j))
      (Assertion.pure (state x (φ + (l.map fun j => if x j = 0 then 0 else θ j).sum))) := by
  refine Command.forList_sum_rel (r := fun p angle => ∀ φ : ℝ,
    DerivTot (Assertion.pure (state x φ)) p (Assertion.pure (state x (φ + angle)))) l ?_ ?_ φ
  · intro φ
    rw [add_zero]
    exact .skip _
  · intro j _ _ _ hrest φ
    have hrung : DerivTot (Store := Store) (Assertion.pure (state x φ)) (rung j (θ j))
        (Assertion.pure (state x (φ + if x j = 0 then 0 else θ j))) := by
      simpa only [CQAssertion.toAssn_ofEffect_true] using
        (sourceDeriv_rung j (θ j) φ x (fun _ : Store => True)).toDerivTot
    simpa only [add_assoc] using hrung.seq (hrest _)

/-- Total correctness of the full QFT phase ladder with its dyadic gate angles. -/
theorem validTot_fourierLadder (x : Fin n → Fin 2) (φ : ℝ) :
    let θ := fun j : Fin n => 2 * Real.pi / 2 ^ (j.val + 2)
    validTot (Store := Store) (Assertion.pure (state x φ))
      (.forList (List.finRange n) fun j => rung j (θ j))
      (Assertion.pure (state x (φ + ∑ j, if x j = 0 then 0 else θ j))) := by
  intro θ
  simpa only [Fin.sum_univ_def] using (derivTot_ladder (Store := Store) θ x
    (List.finRange n) φ).sound

/-- Apply Hadamard to the first bit, then the dyadic controlled phases in increasing order. -/
def stage (n : ℕ) : Command Store (Fin (n + 1)) (tensorMemory (fun _ : Fin (n + 1) => Qubit)) :=
  (.unitaryAt (D := fun _ => Qubit) 0 Qubit.H : Command Store (Fin (n + 1)) _).seq
    (.forList (List.finRange n) fun j => rung j (2 * Real.pi / 2 ^ (j.val + 2)))

/-- A complete Fourier stage converts the leading basis bit to the phase of the whole word.
The target bits keep their computational basis values. -/
theorem derivTot_stage (x : Fin (n + 1) → Fin 2) :
    DerivTot (Store := Store)
      (Assertion.pure (registerProductState (fun _ => Qubit) fun i => UnitState.ofBasis (ZBasis 2)
        (x i))) (stage n) (Assertion.pure (state (Fin.tail x) (basisAngle x))) := by
  let D := fun _ : Fin (n + 1) => Qubit
  let v := fun i => UnitState.ofBasis (ZBasis 2) (x i)
  let φ : ℝ := if x 0 = 0 then 0 else Real.pi
  have head := DerivTot.unitaryAt_productState (Store := Store) (D := D) 0 Qubit.H v
  have he : registerProductState D (Function.update v 0 (UnitState.map Qubit.H.asHom (v 0))) =
      state (Fin.tail x) φ := by
    simp only [registerProductState_succ, Function.update_self, Fin.tail_update_zero]
    rw [show UnitState.map Qubit.H.asHom (v 0) = Qubit.phaseState φ from
      Qubit.hadamard_basis_phaseState (x 0)]
    rfl
  rw [he] at head
  apply DerivTot.seq head
  rw [basisAngle, Fin.sum_univ_succ, show 2 * Real.pi / 2 ^ ((0 : Fin (n + 1)).val + 1) =
    Real.pi by norm_num]
  rw [Fin.sum_univ_def]
  exact derivTot_ladder (fun j : Fin n => 2 * Real.pi / 2 ^ (j.val + 2)) (Fin.tail x)
    (List.finRange n) φ

/-- Total correctness of one Fourier stage for every basis word. -/
theorem validTot_stage (x : Fin (n + 1) → Fin 2) :
    validTot (Store := Store)
      (Assertion.pure (registerProductState (fun _ => Qubit) fun i => UnitState.ofBasis (ZBasis 2)
        (x i))) (stage n) (Assertion.pure (state (Fin.tail x) (basisAngle x))) :=
  (derivTot_stage x).sound

end

end QuantumProgram.FourierLadder
