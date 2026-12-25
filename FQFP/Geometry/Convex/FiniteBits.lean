/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

/-
the-matter-lab/fqchem @ a4e0da36f74e29b52dd3681a57dc1938bb3d0b36
FQChem/StatePrep/ImaginaryTimeProjection/FerromagneticRandomBits.lean
acceptedStrings, acceptanceError and finiteStepError motivate average_draw and
variation_le. Here we allocate integer counts to arbitrary finite distributions.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.Geometry.Convex.StdSimplex
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # Sampling a finite distribution with a fixed number of fair bits

Allocate floor counts and give all remaining words to one designated label.
Only the draw uses random bits. Computing the counts requires the input weights.
-/

@[expose] public noncomputable section

namespace Convexity.StdSimplex

variable {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι)

/-- Total variation on a finite alphabet. -/
def variation (q : StdSimplex ℝ ι) := (∑ i, |p.weights i - q.weights i|) / 2

namespace FiniteBits

variable (b : ℕ) (d : ι)

/-- Guaranteed number of bit strings for each label before distributing the remainder. -/
def quota (i : ι) : ℕ := ⌊p.weights i * 2 ^ b⌋₊

omit [Fintype ι] in
theorem quota_le (i : ι) : (quota p b i : ℝ) ≤ p.weights i * 2 ^ b :=
  Nat.floor_le (mul_nonneg (p.weights_nonneg i) (by positivity))

theorem sum_quota_le : ∑ i, quota p b i ≤ 2 ^ b := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => quota_le p b i
  rw [← Finset.sum_mul, p.total_of_fintype, one_mul] at h
  exact_mod_cast h

variable [DecidableEq ι]

/-- Number of words assigned to a label, including the remainder for d. -/
def count (i : ι) := quota p b i + if i = d then 2 ^ b - ∑ j, quota p b j else 0

theorem sum_count : ∑ i, count p b d i = 2 ^ b := by
  simp [count, Finset.sum_add_distrib, Nat.add_sub_of_le (sum_quota_le p b)]

/-- Partition the equiprobable words into the prescribed fibers. -/
def partition : Fin (2 ^ b) ≃ Σ i, Fin (count p b d i) :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sigma, sum_count])

/-- Decode one uniformly sampled b-bit integer. -/
def draw (x : Fin (2 ^ b)) : ι := (partition p b d x).1

/-- Distribution implemented by the decoder. -/
def rounded : StdSimplex ℝ ι :=
  ofWeights (fun i => count p b d i / (2 : ℝ) ^ b) (fun _ => by positivity) (by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, sum_count]
    simp)

/-- Exact frequency of each outcome over the uniform source words. -/
theorem draw_probability (i : ι) :
    ((Finset.univ.filter fun x => draw p b d x = i).card : ℝ) / 2 ^ b =
      (rounded p b d).weights i := by
  have he : (Finset.univ.filter fun x => draw p b d x = i).card = count p b d i := by
    rw [Finset.card_filter, ← Equiv.sum_comp (partition p b d).symm]
    simp only [draw, Equiv.apply_symm_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [he]
  rfl

theorem average_draw {E : Type*} [AddCommMonoid E] [Module ℂ E] (f : ι → E) :
    ∑ x, ((2 : ℂ) ^ b)⁻¹ • f (draw p b d x) =
      ∑ i, ((rounded p b d).weights i : ℂ) • f i := by
  rw [← Equiv.sum_comp (partition p b d).symm]
  simp only [draw, Equiv.apply_symm_apply, Fintype.sum_sigma, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, rounded, weights_ofWeights]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  simp [div_eq_mul_inv]

/-- At most one word per label is lost to rounding. -/
theorem variation_le : p.variation (rounded p b d) ≤ Fintype.card ι / (2 : ℝ) ^ b := by
  let q := rounded p b d
  have step (i : ι) : |p.weights i - q.weights i| ≤
      q.weights i - p.weights i + 2 / (2 : ℝ) ^ b := by
    have hl : p.weights i - q.weights i ≤ 1 / (2 : ℝ) ^ b := by
      change p.weights i - (count p b d i : ℝ) / 2 ^ b ≤ _
      have hq : (quota p b i : ℝ) ≤ count p b d i := by
        exact_mod_cast Nat.le_add_right _ _
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
      unfold quota at hq
      linarith only [hq, Nat.lt_floor_add_one (p.weights i * 2 ^ b)]
    rw [show 2 / (2 : ℝ) ^ b = 2 * (1 / (2 : ℝ) ^ b) by ring, abs_le]
    constructor <;> linarith [show 0 ≤ 1 / (2 : ℝ) ^ b by positivity]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => step i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, p.total_of_fintype, q.total_of_fintype,
    sub_self, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold variation
  exact (div_le_div_of_nonneg_right hs zero_le_two).trans_eq (by ring)

end FiniteBits

end Convexity.StdSimplex
