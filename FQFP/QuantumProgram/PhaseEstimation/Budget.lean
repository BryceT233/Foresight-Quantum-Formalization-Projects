/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.ControlledQDrift
public import Mathlib.Data.Nat.Log

/-!
# Finite rotation budgets for binary phase estimation

Stage `j : Fin m` has physical duration `π * 2^(j+1)`. The normalized nonidentity
Hamiltonian has total strength one half. Each qDRIFT sample costs two target rotations.
-/

@[expose] public section

namespace QuantumProgram.PhaseEstimation

open Qudit

noncomputable section

/-- Power of two multiplying π at a stage, starting at two. -/
def weight (j : ℕ) : ℝ := 2 ^ (j + 1)

/-- Sum of the stage weights. -/
def weightSum (m : ℕ) : ℝ := ∑ j : Fin m, weight j

lemma weightSum_eq (m : ℕ) : weightSum m = 2 * (2 ^ m - 1) := by
  induction m with
  | zero => simp [weightSum]
  | succ m ih =>
    rw [weightSum, Fin.sum_univ_castSucc]
    change weightSum m + weight m = _
    rw [ih, weight, pow_succ]
    ring

lemma weightSum_pos {m : ℕ} (hm : 0 < m) : 0 < weightSum m := by
  let i : Fin m := ⟨0, hm⟩
  exact lt_of_lt_of_le (by dsimp [weight]; positivity : 0 < weight i)
    (Finset.single_le_sum (f := fun j : Fin m => weight j)
      (fun j _ => by unfold weight; positivity) (Finset.mem_univ i))

/-- Tolerance of step `j` in a trajectory stopped after `m` steps. -/
def tolerance (m : ℕ) (E : ℝ) (j : ℕ) : ℝ := E * weight j / weightSum m

/-- Proportional tolerances restricted to the stages that are executed. -/
def allocation (m : ℕ) (E : ℝ) (j : Fin m) : ℝ := tolerance m E j

lemma allocation_pos {m : ℕ} {E : ℝ} (hE : 0 < E) (j : Fin m) : 0 < allocation m E j :=
  div_pos (mul_pos hE (by unfold weight; positivity)) (weightSum_pos (Nat.zero_lt_of_lt j.isLt))

lemma sum_allocation {m : ℕ} (hm : 0 < m) (E : ℝ) : ∑ j, allocation m E j = E := by
  simp only [allocation, tolerance, ← Finset.sum_div, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ E (weightSum_pos hm).ne'

lemma sum_tolerance {m : ℕ} (hm : 0 < m) (E : ℝ) :
    ∑ j ∈ Finset.range m, tolerance m E j = E := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_allocation hm E

/-- Continuous two-rotation cost before rounding the sample count of each stage. -/
def continuousRotations {m : ℕ} (ε : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (Real.pi * weight j) ^ 2 / ε j

/-- Actual number of target rotations after rounding each stage separately. -/
def rotations {m : ℕ} (ε : Fin m → ℝ) : ℕ :=
  ∑ j : Fin m, 2 * qDriftSteps (1 / 2) (Real.pi * weight j) (ε j)

/-- Cauchy-Schwarz lower bound for every strictly positive allocation. -/
theorem continuousRotations_lower {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ j, 0 < ε j)
    (hs : 0 < ∑ j, ε j) :
    (Real.pi * weightSum m) ^ 2 / (∑ j, ε j) ≤ continuousRotations ε := by
  apply (div_le_iff₀ hs).mpr
  rw [weightSum, Finset.mul_sum]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => div_nonneg (sq_nonneg _) (hε j).le)
    (fun j _ => (hε j).le) (fun j _ => le_of_eq (div_mul_cancel₀ _ (hε j).ne').symm)

/-- The proportional allocation attains the lower bound. -/
theorem continuousRotations_allocation {m : ℕ} (hm : 0 < m) {E : ℝ} (hE : 0 < E) :
    continuousRotations (allocation m E) = (Real.pi * weightSum m) ^ 2 / E := by
  have hw (j : Fin m) : 0 < weight j := by unfold weight; positivity
  calc
    _ = ∑ j : Fin m, (Real.pi ^ 2 * weightSum m / E) * weight j := by
      apply Finset.sum_congr rfl
      intro j _
      unfold allocation tolerance
      field_simp [hE.ne', (hw j).ne', (weightSum_pos hm).ne']
    _ = _ := by rw [← Finset.mul_sum]; change _ * weightSum m = _; ring

/-- Rounding contributes fewer than two rotations per stage, with a weak upper endpoint. -/
theorem rotations_bounds {m : ℕ} (ε : Fin m → ℝ) (hε : ∀ j, 0 < ε j) :
    continuousRotations ε ≤ rotations ε ∧ (rotations ε : ℝ) ≤ continuousRotations ε + 2 * m := by
  unfold rotations continuousRotations
  push_cast
  constructor
  · apply Finset.sum_le_sum
    intro j _
    have hb := Nat.le_ceil (2 * ((1 / 2 : ℝ) * (Real.pi * weight j)) ^ 2 / ε j)
    change _ ≤ 2 * (qDriftSteps _ _ _ : ℝ)
    exact (by ring : (Real.pi * weight j) ^ 2 / ε j =
      2 * (2 * ((1 / 2 : ℝ) * (Real.pi * weight j)) ^ 2 / ε j)) ▸
        mul_le_mul_of_nonneg_left hb (by norm_num)
  · calc
      _ ≤ ∑ j : Fin m, ((Real.pi * weight j) ^ 2 / ε j + 2) := by
        apply Finset.sum_le_sum
        intro j _
        refine (mul_le_mul_of_nonneg_left (qDriftSteps_le (hε j))
          (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
        ring
      _ = _ := by simp [Finset.sum_add_distrib, mul_comm]

/-- End-to-end integer rounding bound for the optimal continuous allocation. -/
theorem rotations_allocation_le {m : ℕ} (hm : 0 < m) {E : ℝ} (hE : 0 < E) :
    (rotations (allocation m E) : ℝ) ≤ (Real.pi * (2 * (2 ^ m - 1))) ^ 2 / E + 2 * m := by
  simpa only [continuousRotations_allocation hm hE, weightSum_eq] using
    (rotations_bounds (allocation m E) (allocation_pos hE)).2

/-- Minimum nonnegative integer bit count for a real lower bound on register size. -/
def bitsForSize (x : ℝ) : ℕ := Nat.clog 2 ⌈x⌉₊

lemma le_pow_bitsForSize (x : ℝ) : x ≤ (2 : ℝ) ^ bitsForSize x := by
  exact (Nat.le_ceil x).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈x⌉₊)

lemma pow_bitsForSize_lt {x : ℝ} (hx : 1 < x) : (2 : ℝ) ^ bitsForSize x < 2 * x := by
  have hn : 1 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by simpa using hx)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.clog_pos (by decide : 1 < 2) hn).ne'
  have h := Nat.pow_lt_of_lt_clog (b := 2) (x := ⌈x⌉₊) (y := k) (by lia)
  have hkx : (2 : ℝ) ^ k < x := by exact_mod_cast (Nat.lt_ceil.mp h)
  rw [bitsForSize, hk, pow_succ]
  linarith

/-- The reported integer cost counts target rotations in the actual half-angle paths.
The path label can depend on the stage, and no restriction on the sampled labels is needed. -/
theorem sum_path_rotations {H : Qudit} {ι : Type*} [Fintype ι] {m : ℕ}
    (K : ι → selfAdjoint (Operator H)) (w : ι → ℝ) (hw : ∑ i, w i = 1 / 2)
    (Q : ι → unitary (Operator H)) (ε : Fin m → ℝ)
    (ω : ∀ j : Fin m, Fin (qDriftSteps (∑ i, w i) (-(Real.pi * weight j)) (ε j)) → ι) :
    ∑ j : Fin m, (qDriftHalfAngleGates K w Q (-(Real.pi * weight j)) (ω j)).countP
      ControlledRotationGate.isRotation = rotations ε := by
  apply Finset.sum_congr rfl
  intro j _
  rw [(qDriftHalfAngleGates_counts K w Q _ (ω j)).1, hw]
  simp [qDriftSteps]

end

end QuantumProgram.PhaseEstimation
