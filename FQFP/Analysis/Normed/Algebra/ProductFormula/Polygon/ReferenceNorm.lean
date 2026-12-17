/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Polygon.Disk
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.DressedEvolution
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.GrowthComparison

/-!
# Norm estimates for the relative comparison polygon

In the interaction picture the ideal evolution acts by unitary conjugation,
so only the integrated norm of the clock correction enters the exponential bound.
-/

@[expose] public noncomputable section

namespace TrotterError

open Filter MeasureTheory Set FQFP

attribute [local instance] sweepCellRealAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
variable [StarRing A] [CStarRing A] [StarModule ℂ A] [StarModule ℝ A] {m : ℕ}

/-- Integral of the uniform quadratic correction majorant, without the Hamiltonian scales. -/
def polygonCorrectionConstant (m : ℕ) : ℝ :=
  8 * (2 * sweepCoefficientBase m) ^ 3 * ∫ s in Ioi (0 : ℝ), sweepWeight s

/-- The integrated clock correction has a nonnegative majorant. -/
theorem polygonCorrectionConstant_nonneg (m : ℕ) : 0 ≤ polygonCorrectionConstant m := by
  apply mul_nonneg _ (integral_nonneg sweepWeight_nonneg)
  positivity [sweepCoefficientBase_pos m]

omit [StarModule ℝ A] in
/-- On a complex step disk the relative comparison factor is within `b exp b` of one,
where `b` only counts the clock corrections to the ideal unitary evolution. -/
theorem norm_sweepRelativeEvolution_sub_one_le [NormOneClass A] (X : Fin m → A)
    (hX : ∀ i, star (X i) = -X i) (q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hRq : (2 * sweepCoefficientBase m) * (4 * q) * R ≤ 1 / 2)
    (hsmall : commutatorGrowth X ≤ 1 ∨ generatorNormSum X ≤ q) {z : ℂ} (hz : ‖z‖ ≤ R) :
    let b := polygonCorrectionConstant m * pairCommutatorNormSum X * commutatorGrowth X * R ^ 2
    ‖sweepRelativeEvolution (List.ofFn X) q (z ^ 2) - 1‖ ≤ b * Real.exp b := by
  intro b
  let l := List.ofFn X
  let K := dressedSweepGenerator l q (z ^ 2)
  let c := 2 * (2 * sweepCoefficientBase m) ^ 3 *
    (4 * pairCommutatorNormSum X * commutatorGrowth X) * R ^ 2
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity [sweepCoefficientBase_pos m, pairCommutatorNormSum_nonneg X,
      commutatorGrowth_nonneg X]
  have hl : ∀ a ∈ l, star a = -a := by simpa [l] using hX
  have hK : Continuous K := continuous_dressedSweepGenerator l q (z ^ 2)
  have hnorm (s : ℝ) : ‖K s‖ ≤ c * sweepWeight s := by
    unfold K
    rw [norm_dressedSweepGenerator_sq l hl]
    exact norm_sweepComparisonGenerator_sub_le X q hsmall hR hRq s (by simp) hz
  have hi (t : ℝ) (ht : 0 ≤ t) : |∫ s in (0 : ℝ)..t, ‖K s‖| ≤ b := by
    rw [intervalIntegral.integral_of_le ht, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc
      _ ≤ ∫ s in Ioc (0 : ℝ) t, c * sweepWeight s := by
        apply setIntegral_mono_on (hK.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (IntegrableOn.mono_set (integrableOn_sweepWeight.const_mul c) Ioc_subset_Ioi_self)
          measurableSet_Ioc
        exact fun s _ ↦ hnorm s
      _ ≤ ∫ s in Ioi (0 : ℝ), c * sweepWeight s :=
        setIntegral_mono_set (integrableOn_sweepWeight.const_mul c)
          (ae_of_all _ fun s ↦ mul_nonneg hc (sweepWeight_nonneg s))
          Ioc_subset_Ioi_self.eventuallySubset
      _ = b := by
        rw [integral_const_mul]
        dsimp only [b, c, polygonCorrectionConstant]
        ring
  apply le_of_tendsto ((tendsto_dressedSweepEvolution l hl q z).sub_const 1).norm
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hd := timeOrderedExp_dist_le K (dressedSweepGenerator l q 0) hK
    (continuous_dressedSweepGenerator l q 0) 0 t
  change ‖dressedSweepEvolution l q t (z ^ 2) - dressedSweepEvolution l q t 0‖ ≤ _ at hd
  simp only [dressedSweepEvolution_zero, dressedSweepGenerator_zero, sub_zero, norm_zero,
    add_zero] at hd
  have hb := hi t ht
  exact hd.trans (mul_le_mul hb (Real.exp_le_exp.mpr hb) (Real.exp_pos _).le
    ((abs_nonneg _).trans hb))

/-- Radius numerator shared by the norm estimate and the finite-vertex replacements.
The polygon estimate tests a disk of triple radius. Only the linear generator constraint
and the quadratic correction constraint need to hold on that larger disk. -/
def polygonRadius (m : ℕ) : ℝ :=
  min (sweepUniformRadius m)
    (1 / max (16 * sweepCoefficientBase m) (Real.sqrt (polygonCorrectionConstant m * Real.exp 1))
      / 3)

/-- The polygon has positive working radius at every arity. -/
theorem polygonRadius_pos (m : ℕ) : 0 < polygonRadius m := by
  apply lt_min (sweepUniformRadius_pos m)
  positivity [sweepCoefficientBase_pos m]

/-- The polygon radius also lies in the disk for each individual sweep comparison. -/
theorem polygonRadius_le_uniform (m : ℕ) : polygonRadius m ≤ sweepUniformRadius m :=
  min_le_left ..

/-- Reference-polygon remainder on the full real step interval under the norm threshold.
The zero at the origin absorbs the cost of all complex factors at once. -/
theorem norm_polygonMap_sweepRelativeEvolution_le_of_norm (X : Fin m → A)
    (hX : ∀ i, star (X i) = -X i) {q : ℕ} (hq : 2 ≤ q)
    (hN : generatorNormSum X ≤ (q : ℝ) ^ (2 / 3 : ℝ)) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδr : δ ≤ polygonRadius m / q) :
    let r := polygonRadius m / q
    ‖polygonMap q (sweepRelativeEvolution (List.ofFn X) q) ((δ : ℂ) ^ 2) - 1‖ ≤
      (9 * polygonCorrectionConstant m * Real.exp 1) * pairCommutatorNormSum X *
        commutatorGrowth X * r ^ 2 * (δ / r) ^ (2 * q) := by
  have hD := polygonCorrectionConstant_nonneg m
  have ha := pairCommutatorNormSum_nonneg X
  have hJ := commutatorGrowth_nonneg X
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim (polygonMap ..) 1, sub_self, norm_zero]
    positivity [polygonRadius_pos m]
  let D := polygonCorrectionConstant m
  let C := sweepCoefficientBase m
  let d := max (16 * C) (Real.sqrt (D * Real.exp 1))
  let R₀ := polygonRadius m * 3
  let R := R₀ / q
  let b := D * pairCommutatorNormSum X * commutatorGrowth X * R ^ 2
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hd : 0 < d := lt_max_of_lt_left (mul_pos (by norm_num) (sweepCoefficientBase_pos m))
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (by lia : 1 ≤ q)
  have hq₀ := zero_lt_one.trans_le hq'
  have hR₀ : 0 < R₀ := mul_pos (polygonRadius_pos m) (by norm_num)
  have hR := div_pos hR₀ hq₀
  have hRd : R₀ * d ≤ 1 := (le_div_iff₀ hd).mp
    ((le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mp (min_le_right ..))
  have hRq : R * q = R₀ := div_mul_cancel₀ _ hq₀.ne'
  have hrad : (2 * C) * (4 * q) * R ≤ 1 / 2 := by
    have hlin := (mul_le_mul_of_nonneg_left (le_max_left ..) hR₀.le).trans hRd
    rw [← hRq] at hlin
    linarith only [hlin]
  have hs : generatorNormSum X ≤ q := hN.trans (Real.rpow_le_self_of_one_le hq' (by norm_num))
  have hcube : generatorNormSum X ^ 3 ≤ (q : ℝ) ^ 2 := by
    apply (pow_le_pow_left₀ (generatorNormSum_nonneg X) hN 3).trans_eq
    rw [← Real.rpow_mul_natCast hq₀.le]
    norm_num
  have hsc := (pairCommutatorNormSum_mul_commutatorGrowth_le_cube X).trans hcube
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbe : b * Real.exp 1 ≤ 1 := by
    calc
      _ = D * Real.exp 1 * (pairCommutatorNormSum X * commutatorGrowth X) * R ^ 2 := by
        dsimp only [b]; ring
      _ ≤ D * Real.exp 1 * (q : ℝ) ^ 2 * R ^ 2 := by gcongr
      _ = (R₀ * Real.sqrt (D * Real.exp 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← hRq]
        ring
      _ ≤ 1 := pow_le_one₀ (by positivity)
        ((mul_le_mul_of_nonneg_left (le_max_right ..) hR₀.le).trans hRd)
  have hb₁ : b ≤ 1 := (le_mul_of_one_le_right hb he).trans hbe
  let l := List.ofFn X
  have hl : ∀ x ∈ l, star x = -x := by simpa [l] using hX
  have hu := sweepRelativeEvolution_mem_unitary l hl q
  have hr : R / 3 = polygonRadius m / q := by
    dsimp only [R, R₀]
    ring
  have hh := norm_polygonMap_sq_sub_one_le (differentiable_sweepRelativeEvolution l q)
    (sweepRelativeEvolution_zero l hl q) hu hq hR (mul_nonneg hb (Real.exp_pos 1).le) hbe
    (fun z hz ↦ (norm_sweepRelativeEvolution_sub_one_le X hX q hR.le hrad (.inr hs) hz).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb₁) hb)) hδ (hr.symm ▸ hδr)
  apply hh.trans_eq
  rw [← hr]
  dsimp only [b, D]
  ring

end TrotterError
