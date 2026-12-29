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
  rw [weightSum, Fin.sum_univ_eq_sum_range]
  simp only [weight, pow_succ', ← Finset.mul_sum]
  have h := geom_sum_mul (2 : ℝ) m
  norm_num at h
  rw [h]

lemma weightSum_pos {m : ℕ} (hm : 0 < m) : 0 < weightSum m := by
  rw [weightSum_eq]
  exact mul_pos zero_lt_two (sub_pos.mpr (one_lt_pow₀ one_lt_two hm.ne'))

/-- Tolerance of step `j` in a trajectory stopped after `m` steps. -/
def tolerance (m : ℕ) (E : ℝ) (j : ℕ) : ℝ := E * weight j / weightSum m

/-- A positive budget at positive depth gives a positive tolerance at every index. -/
lemma tolerance_pos {m : ℕ} (hm : 0 < m) {E : ℝ} (hE : 0 < E) (j : ℕ) :
    0 < tolerance m E j :=
  div_pos (mul_pos hE (by unfold weight; positivity)) (weightSum_pos hm)

/-- Proportional tolerances restricted to the stages that are executed. -/
def allocation (m : ℕ) (E : ℝ) (j : Fin m) : ℝ := tolerance m E j

lemma allocation_pos {m : ℕ} {E : ℝ} (hE : 0 < E) (j : Fin m) : 0 < allocation m E j :=
  tolerance_pos (Nat.zero_lt_of_lt j.isLt) hE j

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
  have stage (j : Fin m) :
      let t := Real.pi * weight j
      t ^ 2 / ε j ≤ 2 * (qDriftSteps (1 / 2) t (ε j) : ℝ) ∧
        2 * (qDriftSteps (1 / 2) t (ε j) : ℝ) ≤ t ^ 2 / ε j + 2 := by
    let t := Real.pi * weight j
    have hlo := le_qDriftSteps (1 / 2) t (ε j)
    have hhi := qDriftSteps_le (Λ := 1 / 2) (t := t) (hε j)
    have hscale : 2 * ((1 / 2 : ℝ) * t) ^ 2 / ε j = (t ^ 2 / ε j) / 2 := by ring
    rw [hscale] at hlo hhi
    change t ^ 2 / ε j ≤ _ ∧ _ ≤ t ^ 2 / ε j + 2
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  simp only [rotations, continuousRotations, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat]
  constructor
  · exact Finset.sum_le_sum fun j _ => (stage j).1
  · calc
      _ ≤ ∑ j : Fin m, ((Real.pi * weight j) ^ 2 / ε j + 2) :=
        Finset.sum_le_sum fun j _ => (stage j).2
      _ = _ := by simp [Finset.sum_add_distrib, mul_comm]

/-- End-to-end integer rounding bound for the optimal continuous allocation. -/
theorem rotations_allocation_le {m : ℕ} (hm : 0 < m) {E : ℝ} (hE : 0 < E) :
    (rotations (allocation m E) : ℝ) ≤ (Real.pi * (2 * (2 ^ m - 1))) ^ 2 / E + 2 * m := by
  simpa only [continuousRotations_allocation hm hE, weightSum_eq] using
    (rotations_bounds (allocation m E) (allocation_pos hE)).2

/-- Doubling the total tolerance halves the rotation count up to one rotation per stage. -/
theorem rotations_allocation_two_mul_le (m : ℕ) (E : ℝ) :
    rotations (allocation m (2 * E)) ≤ rotations (allocation m E) / 2 + m := by
  let draws (j : Fin m) := qDriftSteps (1 / 2) (Real.pi * weight j) (allocation m E j)
  have hscale (j : Fin m) : allocation m (2 * E) j = 2 * allocation m E j := by
    rw [allocation, allocation, tolerance, tolerance, mul_assoc, mul_div_assoc]
  calc
    _ ≤ ∑ j : Fin m, (draws j + 1) := by
      apply Finset.sum_le_sum
      intro j _
      rw [hscale, qDriftSteps_two_mul]
      unfold draws
      lia
    _ = _ := by
      rw [rotations, ← Finset.mul_sum, Nat.mul_div_cancel_left _ zero_lt_two]
      simp [Finset.sum_add_distrib, draws]

/-- Minimum nonnegative integer bit count for a real lower bound on register size. -/
def bitsForSize (x : ℝ) : ℕ := Nat.clog 2 ⌈x⌉₊

lemma le_pow_bitsForSize (x : ℝ) : x ≤ (2 : ℝ) ^ bitsForSize x :=
  (Nat.le_ceil x).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈x⌉₊)

/-- The register needs a positive number of bits exactly when size one is insufficient. -/
lemma bitsForSize_pos_iff {x : ℝ} : 0 < bitsForSize x ↔ 1 < x := by
  rw [bitsForSize, Nat.lt_clog_iff_pow_lt (by decide : 1 < 2), pow_zero, Nat.lt_ceil, Nat.cast_one]

lemma pow_bitsForSize_lt {x : ℝ} (hx : 1 < x) : (2 : ℝ) ^ bitsForSize x < 2 * x := by
  have hn : 1 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hx)
  have h : (2 : ℝ) ^ (bitsForSize x).pred < x := by
    exact_mod_cast Nat.lt_ceil.mp (Nat.pow_pred_clog_lt_self 2 hn)
  calc
    (2 : ℝ) ^ bitsForSize x = 2 * 2 ^ (bitsForSize x).pred := by
      rw [← pow_succ', ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos (bitsForSize_pos_iff.mpr hx)]
    _ < 2 * x := mul_lt_mul_of_pos_left h (by norm_num)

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
