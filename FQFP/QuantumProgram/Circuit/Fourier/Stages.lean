/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for the nested stage and phase counters.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Examples/QFTTriple.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Circuit.Fourier.Ladder

/-!
# Hadamard and phase stages on a Fourier register
-/

@[expose] public section

open Qudit

namespace QuantumProgram.FourierIteration

noncomputable section

/-- The ordered register of qubits used by both loops. -/
abbrev Memory (n : ℕ) := tensorMemory (fun _ : Fin n => Qubit)

variable (n : ℕ) [NeZero n]

/-- Control wire of stage `k`. -/
def control (k : ℕ) := Fin.ofNat n k

/-- Target wire of rung `t` in stage `k`. -/
def target (k t : ℕ) := Fin.ofNat n (k + 1 + t)

/-- Controlled phase angle of the zero-indexed rung. -/
def angle (t : ℕ) : ℝ := 2 * Real.pi / 2 ^ (t + 2)

/-- Hadamard on the wire selected by the stage counter. -/
def hadamardGate (k : ℕ) : UnitaryProgram (Memory n) :=
  .gate (Register.site (fun _ => Qubit) (control n k)) Qubit.H

/-- Controlled phase selected by the stage and rung counters. -/
def rungGate (k t : ℕ) : UnitaryProgram (Memory n) :=
  FourierLadder.phaseGate (control n k) (target n k t) (angle t)

variable {n} (x : Fin n → Fin 2)

/-- Big-endian Fourier angle of the input suffix starting at wire `i`. -/
def suffixAngle (i : Fin n) : ℝ :=
  FourierLadder.basisAngle fun t : Fin (n - 1 - i.val + 1) => x (Fin.ofNat n (i.val + t.val))

/-- Phase on wire `k` after its Hadamard and first `t` rungs. -/
def partialAngle (k t : ℕ) : ℝ :=
  (if x (control n k) = 0 then 0 else Real.pi) +
    ∑ j ∈ Finset.range t, if x (target n k j) = 0 then 0 else angle j

/-- At the ladder bound the accumulated phase is the full binary suffix angle. -/
theorem partialAngle_full (k : ℕ) (hk : k < n) :
    partialAngle x k (n - 1 - k) = suffixAngle x (control n k) := by
  have hc : (control n k).val = k := Nat.mod_eq_of_lt hk
  rw [suffixAngle, hc, FourierLadder.basisAngle, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.add_zero, zero_add, pow_one, Fin.val_succ]
  rw [show 2 * Real.pi / 2 = Real.pi by ring]
  unfold partialAngle control target angle
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [show k + 1 + i.val = k + (i.val + 1) by lia]

/-- Local factors before the stage with index `k`. -/
def factors (k : ℕ) (i : Fin n) : UnitState Qubit :=
  if i.val < k then Qubit.phaseState (suffixAngle x i) else UnitState.ofBasis (ZBasis 2) (x i)

/-- Local factors after the Hadamard and `t` rungs of stage `k`. -/
def mid (k t : ℕ) : Fin n → UnitState Qubit :=
  Function.update (factors x k) (control n k) (Qubit.phaseState (partialAngle x k t))

/-- Completing all rungs produces the next stage’s factors. -/
private theorem mid_full (k : ℕ) (hk : k < n) :
    mid x k (n - 1 - k) = factors x (k + 1) := by
  have hc : (control n k).val = k := Nat.mod_eq_of_lt hk
  funext i
  by_cases hi : i = control n k
  · subst i
    simp [mid, factors, hc, partialAngle_full x k hk]
  · have hne : i.val ≠ k := fun h => hi (Fin.ext (h.trans hc.symm))
    simp only [mid, Function.update_of_ne hi, factors, show i.val < k + 1 ↔ i.val < k by lia]

/-- Each active rung targets a wire strictly to the right of its control. -/
theorem control_lt_target {k t : ℕ} (ht : t < n - 1 - k) :
    control n k < target n k t := by
  change k % n < (k + 1 + t) % n
  rw [Nat.mod_eq_of_lt (by lia : k < n), Nat.mod_eq_of_lt (by lia : k + 1 + t < n)]
  lia

/-- Tensor product of the qubit factors in register order. -/
abbrev product {n : ℕ} (v : Fin n → UnitState Qubit) :=
  registerProductState (fun _ => Qubit) v

/-- Product state after the first `k` stages. Earlier wires hold their suffix phases and
the remaining wires still hold the input basis bits. -/
def stageState (k : ℕ) : UnitState (Memory n) := product (factors x k)

/-- All sites still carry the input basis bits at the first stage. -/
theorem stageState_zero :
    stageState x 0 = product (fun i => UnitState.ofBasis (ZBasis 2) (x i)) := by
  apply congrArg product
  funext i
  simp [factors]

/-- Every site carries its suffix phase after the last stage. -/
theorem stageState_full :
    stageState x n = product (fun i => Qubit.phaseState (suffixAngle x i)) := by
  apply congrArg product
  funext i
  simp [factors]

/-- Product state at rung `t` of the stage currently selected by the first counter. -/
def ladderState (k t : ℕ) : UnitState (Memory n) := product (mid x k t)

/-- The Hadamard pass initializes the ladder vector, with its exact phase. -/
theorem hadamardGate_stageState (k : ℕ) (hk : k < n) :
    (hadamardGate n k).toOperator (stageState x k).val = (ladderState x k 0).val := by
  change ((Register.site (fun _ => Qubit) (control n k)).liftEnd Qubit.H).asHom
    (product (factors x k)).val = (product (mid x k 0)).val
  rw [Register.liftEnd_site_productState]
  have hc : (control n k).val = k := Nat.mod_eq_of_lt hk
  have hv : factors x k (control n k) = UnitState.ofBasis (ZBasis 2) (x (control n k)) := by
    simp [factors, hc]
  simp [mid, hv, Qubit.hadamard_basis_phaseState, partialAngle, product]

/-- Each controlled phase advances the ladder vector by one rung. -/
theorem rungGate_ladderState (k t : ℕ) (ht : t < n - 1 - k) :
    (rungGate n k t).toOperator (ladderState x k t).val = (ladderState x k (t + 1)).val := by
  change (FourierLadder.phaseGate (control n k) (target n k t) (angle t)).toOperator
    (product (mid x k t)).val = (product (mid x k (t + 1))).val
  have hlt := control_lt_target ht
  have hj : (target n k t).val = k + 1 + t := Nat.mod_eq_of_lt (by lia)
  have hv : mid x k t (target n k t) = UnitState.ofBasis (ZBasis 2) (x (target n k t)) := by
    simp [mid, Function.update_of_ne hlt.ne', factors, hj, show ¬k + 1 + t < k by lia]
  rw [FourierLadder.phaseGate_productState _ _ hlt _ (partialAngle x k t) _ _ (by simp [mid]) hv]
  simp only [mid, Function.update_idem, partialAngle, Finset.sum_range_succ, add_assoc]

/-- The last ladder vector is the entry vector of the next stage. -/
theorem ladderState_full (k : ℕ) (hk : k < n) :
    ladderState x k (n - 1 - k) = stageState x (k + 1) :=
  congrArg product (mid_full x k hk)

end

end QuantumProgram.FourierIteration
