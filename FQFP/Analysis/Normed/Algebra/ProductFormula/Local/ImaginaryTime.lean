/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Local.Interaction
public import FQFP.Analysis.ODE.TimeOrderedConjugation
import Mathlib.Analysis.Analytic.Binomial

/-!
# Imaginary-time conjugation of an operator with specified support

The first bracket costs the strength incident on the initial support. Each subsequent
bracket can add at most `k` sites. Summing these rising-factorial bounds gives a
dimension-independent bound on a short imaginary-time interval.
-/

@[expose] public noncomputable section

namespace TrotterError.Interaction

open Finset NormedSpace
attribute [local instance] LieRing.ofAssociativeRing
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
variable {N : ℕ} {D : LocalAlgebras N A}

private def growth (k : ℕ) (g : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, r => growth k g n (r + k) * (2 * r * g)

private lemma growth_nonneg {k : ℕ} {g : ℝ} (hg : 0 ≤ g) (n r : ℕ) : 0 ≤ growth k g n r := by
  induction n generalizing r with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (ih _) (by positivity)

private lemma norm_action_pow_le (P : Interaction D) {k : ℕ} {g : ℝ} (hg : 0 ≤ g)
    (hb : P.Bounded k g) (n r : ℕ) {X : Finset (Fin N)} (hr : X.card ≤ r)
    {O : A} (hO : O ∈ D.onSites X) :
    ‖(commutatorAction P.total ^ n) O‖ ≤ growth k g n r * ‖O‖ := by
  classical
  induction n generalizing r X O with
  | zero => simp [growth]
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, commutatorAction_apply, total, sum_lie, map_sum]
    let C := growth k g n (r + k)
    calc
      _ ≤ ∑ i, ‖(commutatorAction P.total ^ n) ⁅P.term i, O⁆‖ := norm_sum_le ..
      _ ≤ ∑ i, C * (2 * ‖O‖) * (if Disjoint X (P.support i) then 0 else ‖P.term i‖) := by
        apply sum_le_sum
        intro i _
        split
        · rename_i h
          simp [Ring.lie_def, (D.commute h.symm (P.supported i) hO).eq]
        · let B := D.onSites (X ∪ P.support i)
          have h₁ : O ∈ B := D.mono subset_union_left hO
          have h₂ : P.term i ∈ B := D.mono subset_union_right (P.supported i)
          have hm : ⁅P.term i, O⁆ ∈ B := B.sub_mem (B.mul_mem h₂ h₁) (B.mul_mem h₁ h₂)
          have hc := (card_union_le X (P.support i)).trans (Nat.add_le_add hr (hb.1 i))
          apply (ih (r + k) hc hm).trans
          calc
            _ ≤ C * (2 * ‖P.term i‖ * ‖O‖) :=
              mul_le_mul_of_nonneg_left (norm_commutator_le ..) (growth_nonneg hg ..)
            _ = _ := by ring
      _ ≤ C * (2 * ‖O‖) * (r * g) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((P.overlap_le X hb.2).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) hg))
          (mul_nonneg (growth_nonneg hg ..) (by positivity))
      _ = _ := by dsimp [C, growth]; ring

private lemma growth_eq (k : ℕ) (hk : 0 < k) (g : ℝ) (n r : ℕ) :
    growth k g n r = (2 * k * g) ^ n *
      (ascPochhammer ℕ n).smeval ((r : ℝ) / k) := by
  induction n generalizing r with
  | zero => simp [growth, Polynomial.smeval_one]
  | succ n ih =>
    have hk' : (k : ℝ) ≠ 0 := by positivity
    rw [growth, ih, ascPochhammer_succ_left, Polynomial.smeval_X_mul, Polynomial.smeval_comp]
    simp only [Polynomial.smeval_add, Polynomial.smeval_X, Polynomial.smeval_one,
      pow_zero, one_smul, Nat.cast_add, pow_succ]
    rw [add_div, div_self hk']
    field_simp

/-- Imaginary-time growth for a local observable under a bounded interaction. -/
theorem norm_exp_conj_le_of_supported [CompleteSpace A] (P : Interaction D)
    {k : ℕ} {g s : ℝ} (hk : 0 < k) (hg : 0 ≤ g) (hb : P.Bounded k g)
    {X : Finset (Fin N)} {O : A} (hO : O ∈ D.onSites X) (hs : 0 ≤ s)
    (ht : 2 * k * g * s < 1) :
    ‖exp (s • P.total) * O * exp ((-s) • P.total)‖ ≤
      ‖O‖ / (1 - 2 * k * g * s) ^ ((X.card : ℝ) / k) := by
  let a := (X.card : ℝ) / k
  let z := 2 * (k : ℝ) * g * s
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hball : z ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_dist, Real.dist_eq, abs_of_nonneg hz, ENNReal.ofReal_lt_one]
      using ht
  have hbin := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum hball
  have hseries : HasSum (fun n : ℕ ↦ Ring.multichoose a n * z ^ n) (1 / (1 - z) ^ a) := by
    convert hbin using 1
    · funext n
      simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Ring.choose]
      congr 2
      ring
    · simp
  have h := hasSum_dysonTerm_commutatorAction (fun _ ↦ P.total) continuous_const 0 s O
  simp only [dysonTerm_const_real, timeOrderedExp_const_real, sub_zero, zero_sub,
    smul_apply] at h
  convert h.norm_le_of_bounded (hseries.mul_left ‖O‖) (fun n ↦ ?_) using 1
  · simp [z, a, div_eq_mul_inv]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (norm_action_pow_le P hg hb n X.card le_rfl hO)
    (by positivity)).trans_eq
  rw [growth_eq k hk, ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, nsmul_eq_mul]
  dsimp [a, z]
  simp only [mul_pow]
  field_simp

end TrotterError.Interaction
