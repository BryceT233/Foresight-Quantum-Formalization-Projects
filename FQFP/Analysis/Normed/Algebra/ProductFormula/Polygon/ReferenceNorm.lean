/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Polygon.Disk
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.GrowthComparison

/-!
# Norm estimates for the relative comparison polygon

In the interaction picture the ideal evolution acts by unitary conjugation,
so only the integrated norm of the clock correction enters the exponential bound.
-/

@[expose] public noncomputable section

namespace TrotterError

open Filter MeasureTheory Set NormedSpace FQFP Metric
open scoped Topology ComplexConjugate

attribute [local instance] sweepCellRealAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
variable [StarRing A] [CStarRing A] [StarModule ℂ A] [StarModule ℝ A] {m : ℕ}

/-- Integral of the uniform quadratic correction majorant, without the Hamiltonian scales. -/
def polygonCorrectionConstant (m : ℕ) : ℝ :=
  8 * (2 * sweepCoefficientBase m) ^ 3 * ∫ s in Ioi (0 : ℝ), sweepWeight s

/-- The integrated clock correction has a nonnegative majorant. -/
theorem polygonCorrectionConstant_nonneg (m : ℕ) : 0 ≤ polygonCorrectionConstant m := by
  apply mul_nonneg _ (integral_nonneg fun s ↦ (Real.exp_pos _).le)
  positivity [sweepCoefficientBase_pos m]

/-- On a complex step disk the relative comparison factor is within `b exp b` of one,
where `b` only counts the clock corrections to the ideal unitary evolution. -/
theorem norm_sweepRelativeEvolution_sub_one_le [NormOneClass A] (X : Fin m → A)
    (hX : ∀ i, star (X i) = -X i) (q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hRq : (2 * sweepCoefficientBase m) * (4 * q) * R ≤ 1 / 2)
    (hsmall : commutatorGrowth X ≤ 1 ∨ generatorNormSum X ≤ q) {z : ℂ} (hz : ‖z‖ ≤ R) :
    let b := polygonCorrectionConstant m * pairCommutatorNormSum X * commutatorGrowth X * R ^ 2
    ‖sweepRelativeEvolution (List.ofFn X) q (z ^ 2) - 1‖ ≤ b * Real.exp b := by
  let l := List.ofFn X
  let L (s : ℝ) := sweepDensity s • l.sum
  let M (s : ℝ) := sweepComparisonGenerator l q s z
  let B (s : ℝ) := M s - L s
  let K (s : ℝ) := timeOrderedExp L s 0 * B s * timeOrderedExp L 0 s
  let c := 2 * (2 * sweepCoefficientBase m) ^ 3 *
    (4 * pairCommutatorNormSum X * commutatorGrowth X) * R ^ 2
  let b := c * ∫ s in Ioi (0 : ℝ), sweepWeight s
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity [sweepCoefficientBase_pos m, pairCommutatorNormSum_nonneg X,
      commutatorGrowth_nonneg X]
  have hL : Continuous L := (differentiable_sweepDensity.continuous.comp
    Complex.continuous_ofReal).smul continuous_const
  have hM : Continuous M := (differentiable_sweepComparisonGenerator l q z).continuous.comp
    Complex.continuous_ofReal
  have hB := hM.sub hL
  have hK : Continuous K := ((continuous_timeOrderedExp_lower L hL 0).mul hB).mul
    (continuous_timeOrderedExp L hL 0)
  have he (s : ℝ) : sweepComparisonGenerator l q s 0 = L s := by
    simp [L, sweepComparisonGenerator]
  have hl : ∀ a ∈ l, star a = -a := by simpa [l] using hX
  have hu (s t : ℝ) : timeOrderedExp L s t ∈ unitary A := by
    apply timeOrderedExp_mem_unitary_of_skewAdjoint L hL _ s t
    intro v
    simpa only [Complex.ofReal_zero, he] using star_sweepComparisonGenerator_real l hl q v 0
  have hnorm (s : ℝ) : ‖K s‖ ≤ c * sweepWeight s := by
    let u : unitary A := ⟨_, hu s 0⟩
    let v : unitary A := ⟨_, hu 0 s⟩
    change ‖(u : A) * B s * (v : A)‖ ≤ _
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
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
          (ae_of_all _ fun s ↦ mul_nonneg hc (Real.exp_pos _).le)
          Ioc_subset_Ioi_self.eventuallySubset
      _ = b := integral_const_mul ..
  have hfinite (t : ℝ) (ht : 0 ≤ t) :
      ‖timeOrderedExp M 0 t - timeOrderedExp L 0 t‖ ≤ b * Real.exp b := by
    have h := timeOrderedExp_interaction_picture L B hL hB t
    have hML : (fun s ↦ L s + B s) = M := funext fun s ↦ by dsimp [B]; abel
    rw [hML] at h
    let u : unitary A := ⟨_, hu 0 t⟩
    rw [h]
    change ‖(u : A) * timeOrderedExp K 0 t - (u : A)‖ ≤ _
    rw [← mul_sub_one, CStarRing.norm_coe_unitary_mul]
    have hd := timeOrderedExp_dist_le K (fun _ ↦ (0 : A)) hK continuous_const 0 t
    have hzero : timeOrderedExp (fun _ : ℝ ↦ (0 : A)) 0 t = 1 := by
      rw [timeOrderedExp_eq_integral _ continuous_const]
      simp
    simp only [hzero, sub_zero, norm_zero, add_zero] at hd
    exact hd.trans (mul_le_mul (hi t ht) (Real.exp_le_exp.mpr (hi t ht)) (Real.exp_pos _).le
      ((abs_nonneg _).trans (hi t ht)))
  have ht := tendsto_sweepFullEvolution l q z
  have ht₀ := tendsto_sweepFullEvolution l q 0
  simp only [he, zero_pow (by decide : 2 ≠ 0), sweepFullEvolution_zero] at ht₀
  have hlim := le_of_tendsto (ht.sub ht₀).norm
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hfinite t ht)
  let u : unitary A := ⟨_, by simpa [sweepFullEvolution_zero] using
    sweepFullEvolution_mem_unitary l hl 0 0⟩
  have heq : (u : A) * (↑u⁻¹ : A) = 1 := congrArg Subtype.val (mul_inv_cancel u)
  change ‖sweepFullEvolution l q (z ^ 2) * (↑u⁻¹ : A) - 1‖ ≤ _
  rw [← heq, ← sub_mul, CStarRing.norm_mul_coe_unitary]
  convert hlim using 1
  dsimp only [b, c, polygonCorrectionConstant]
  ring_nf

/-- Radius numerator shared by the norm estimate and the finite-vertex replacements. -/
def polygonRadius (m : ℕ) : ℝ :=
  min (sweepUniformRadius m)
    (1 / (1 + 16 * sweepCoefficientBase m + 2 * polygonCorrectionConstant m * Real.exp 1)) / 3

/-- The polygon has positive working radius at every arity. -/
theorem polygonRadius_pos (m : ℕ) : 0 < polygonRadius m := by
  apply div_pos (lt_min (sweepUniformRadius_pos m) _) (by norm_num)
  positivity [sweepCoefficientBase_pos m, polygonCorrectionConstant_nonneg m]

/-- The polygon radius also lies in the disk for each individual sweep comparison. -/
theorem polygonRadius_le_uniform (m : ℕ) : polygonRadius m ≤ sweepUniformRadius m :=
  (div_le_self (le_min (sweepUniformRadius_pos m).le (by
    positivity [sweepCoefficientBase_pos m, polygonCorrectionConstant_nonneg m]))
    (by norm_num)).trans
    (min_le_left ..)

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
  let d := 1 + 16 * C + 2 * D * Real.exp 1
  let R₀ := min (sweepUniformRadius m) (1 / d)
  let R := R₀ / q
  let b := D * pairCommutatorNormSum X * commutatorGrowth X * R ^ 2
  have hC : 0 ≤ C := (sweepCoefficientBase_pos m).le
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hd : 1 ≤ d := by
    dsimp [d]
    linarith [mul_nonneg hD (Real.exp_pos 1).le]
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (by lia : 1 ≤ q)
  have hq₀ : (0 : ℝ) < q := by linarith
  have hR₀ : 0 < R₀ := lt_min (sweepUniformRadius_pos m) (by positivity [zero_lt_one.trans_le hd])
  have hR := div_pos hR₀ hq₀
  have hRd : R₀ * d ≤ 1 := (le_div_iff₀ (zero_lt_one.trans_le hd)).mp (min_le_right ..)
  have hR₁ : R₀ ≤ 1 := (min_le_right ..).trans ((div_le_one (zero_lt_one.trans_le hd)).mpr hd)
  have hRq : R * q = R₀ := div_mul_cancel₀ _ hq₀.ne'
  have hrad : (2 * C) * (4 * q) * R ≤ 1 / 2 := by
    dsimp only [d] at hRd
    nlinarith [mul_nonneg hR₀.le (mul_nonneg hD (Real.exp_pos 1).le)]
  have hs : generatorNormSum X ≤ q := hN.trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hq' (by norm_num : (2 / 3 : ℝ) ≤ 1))
  have hcube : generatorNormSum X ^ 3 ≤ (q : ℝ) ^ 2 := by
    apply (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hN 3).trans_eq
    rw [← Real.rpow_mul_natCast hq₀.le]
    norm_num
  have hsc : pairCommutatorNormSum X * commutatorGrowth X ≤ 2 * (q : ℝ) ^ 2 := by
    calc
      _ ≤ (2 * generatorNormSum X ^ 2) * generatorNormSum X :=
        mul_le_mul (pairCommutatorNormSum_le_two_mul_sq X)
          ((commutatorGrowth_le_maxGeneratorNorm X).trans (maxGeneratorNorm_le_generatorNormSum X))
          hJ (by positivity)
      _ = 2 * generatorNormSum X ^ 3 := by ring
      _ ≤ _ := by gcongr
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbe : b * Real.exp 1 ≤ 1 := by
    calc
      _ = D * Real.exp 1 * (pairCommutatorNormSum X * commutatorGrowth X) * R ^ 2 := by
        dsimp only [b]; ring
      _ ≤ D * Real.exp 1 * (2 * (q : ℝ) ^ 2) * R ^ 2 := by gcongr
      _ = 2 * D * Real.exp 1 * R₀ ^ 2 := by rw [← hRq]; ring
      _ ≤ 2 * D * Real.exp 1 * R₀ := by
        gcongr
        simpa using pow_le_pow_of_le_one hR₀.le hR₁ (by decide : 1 ≤ 2)
      _ ≤ R₀ * d := by
        dsimp only [d]; nlinarith [mul_nonneg hR₀.le hC]
      _ ≤ 1 := hRd
  have hb₁ : b ≤ 1 := (le_mul_of_one_le_right hb he).trans hbe
  let l := List.ofFn X
  have hl : ∀ x ∈ l, star x = -x := by simpa [l] using hX
  have hu := sweepRelativeEvolution_mem_unitary l hl q
  have hr : R / 3 = polygonRadius m / q := by dsimp only [R, R₀, polygonRadius, d, C, D]; ring
  have hh := norm_polygonMap_sq_sub_one_le (differentiable_sweepRelativeEvolution l q)
    (sweepRelativeEvolution_zero l hl q) hu hq hR (mul_nonneg hb (Real.exp_pos 1).le) hbe
    (fun z hz ↦ (norm_sweepRelativeEvolution_sub_one_le X hX q hR.le hrad (.inr hs) hz).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb₁) hb)) hδ (hr.symm ▸ hδr)
  apply hh.trans_eq
  rw [← hr]
  dsimp only [b, D]
  ring

end TrotterError
