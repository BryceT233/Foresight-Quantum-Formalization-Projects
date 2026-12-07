/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for the reversal loop and its composition with the Fourier stages.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Examples/QFTTriple.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Circuit.Fourier.Stages
public import FQFP.QuantumProgram.Register.Permutation

/-!
# The mirror swaps of the Fourier circuit
-/

@[expose] public section

open Qudit

namespace QuantumProgram.FourierIteration

noncomputable section

section

variable (n : ℕ) [NeZero n]

/-- Exchange wire `k` and its mirror image in the full register. -/
def mirrorGate (k : ℕ) : UnitaryProgram (Memory n) :=
  .permuteSites (ZBasis 2) (Equiv.swap (control n k) (control n k).rev)

end

variable {n : ℕ}

/-- After `k` mirror swaps the two outer runs of length `k` hold their final factors. -/
def reversalFactors (v : Fin n → UnitState Qubit) (k : ℕ) (i : Fin n) : UnitState Qubit :=
  if i.val < k ∨ i.rev.val < k then v i.rev else v i

/-- Before the first swap each factor is in its original position. -/
theorem reversalFactors_zero (v : Fin n → UnitState Qubit) : reversalFactors v 0 = v := by
  funext i
  simp [reversalFactors]

/-- Half the width in mirror swaps reverses every factor. -/
theorem reversalFactors_full (v : Fin n → UnitState Qubit) :
    reversalFactors v (n / 2) = v ∘ Fin.rev := by
  funext i
  unfold reversalFactors
  split
  · rfl
  · rename_i h
    have hm : i = i.rev := Fin.ext (by have := i.isLt; simp only [Fin.val_rev] at *; lia)
    exact congrArg v hm

variable [NeZero n]

private theorem control_val {k : ℕ} (hk : k < n / 2) : (control n k).val = k :=
  Nat.mod_eq_of_lt (by lia)

private theorem reversalFactors_step (v : Fin n → UnitState Qubit) {k : ℕ} (hk : k < n / 2) :
    reversalFactors v k ∘ (Equiv.swap (control n k) (control n k).rev).symm =
      reversalFactors v (k + 1) := by
  let c := control n k
  have hc : c.val = k := control_val hk
  have hr : ¬n - (k + 1) < k := by lia
  funext i
  change reversalFactors v k (Equiv.swap c c.rev i) = reversalFactors v (k + 1) i
  by_cases h : i = c
  · subst i
    simp [reversalFactors, hc, hr]
  by_cases h' : i = c.rev
  · subst i
    simp [reversalFactors, hc, hr]
  have h₁ : i.val ≠ k := fun hi => h (Fin.ext (hi.trans hc.symm))
  have h₂ : i.rev.val ≠ k := by
    intro hi
    have he : i.rev = c := Fin.ext (hi.trans hc.symm)
    exact h' (by rw [← he, Fin.rev_rev])
  rw [Equiv.swap_apply_of_ne_of_ne h h']
  simp only [reversalFactors, show i.val < k + 1 ↔ i.val < k by lia,
    show i.rev.val < k + 1 ↔ i.rev.val < k by lia]

/-- The physical swap advances the product vector in the reversal loop. -/
theorem mirrorGate_product (v : Fin n → UnitState Qubit) {k : ℕ} (hk : k < n / 2) :
    (mirrorGate n k).toOperator (product (reversalFactors v k)).val =
      (product (reversalFactors v (k + 1))).val :=
  (UnitaryProgram.permuteSites_productState (ZBasis 2) _ (reversalFactors v k)).trans
    (congrArg (fun w => (product w).val) (reversalFactors_step v hk))

end

end QuantumProgram.FourierIteration
