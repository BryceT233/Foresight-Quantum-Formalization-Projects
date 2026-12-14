/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.ComplexCell
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.CorrectionBound
public import FQFP.Analysis.Normed.Algebra.ProductFormula.ErrorBounds
public import FQFP.Analysis.Normed.Algebra.ProductFormula.LowOrder

/-!
# Norm estimates on a complex comparison cell

The scaled complex Strang product uses the ordinary order-two commutator estimate.
The straight-segment comparison with the physical exponential uses Duhamel's formula.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP NormedSpace Finset Set Filter Asymptotics
open scoped Topology
attribute [local instance] LieRing.ofAssociativeRing
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
attribute [local instance] clockRealAlgebra
variable {m : ℕ}

/-- The Strang product at complex physical time, implemented by scaling its generators. -/
def complexStrang (X : Fin m → A) (z : ℂ) : A := suzuki2 (z • X) 1

omit [NormedAlgebra ℚ A] [CompleteSpace A] in
/-- At real physical time the complex Strang product recovers the original splitting. -/
theorem complexStrang_real (X : Fin m → A) (t : ℝ) : complexStrang X t = suzuki2 X t := by
  simp only [complexStrang, suzuki2_eq_prod, Pi.smul_apply, clockReal_smul, smul_smul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  congr 1 <;> congr 2 <;> funext i <;> ring_nf

omit [NormedAlgebra ℚ A] in
/-- Entire dependence of the complex Strang product on the physical time. -/
theorem differentiable_complexStrang (X : Fin m → A) : Differentiable ℂ (complexStrang X) := by
  change Differentiable ℂ (fun z ↦ suzuki2 (z • X) 1)
  simp only [suzuki2_eq_prod, Pi.smul_apply, ← List.prod_append, ← List.map_append]
  refine List.differentiable_list_prod _ _ (fun i _ ↦ ?_)
  simp only [clockReal_smul, smul_smul]
  exact (differentiable_exp_smul_const ℂ (X i)).comp
    ((differentiable_const _).mul differentiable_id)

private theorem hasDerivAt_clockSegment (s z t : ℂ) :
    HasDerivAt (fun v : ℂ ↦ complexSweepTime (s + v * z))
      (sweepDensity (s + t * z) * z) t := by
  have hu : HasDerivAt (fun v : ℂ ↦ s + v * z) z t := by
    simpa using (((hasDerivAt_id t).mul_const z).const_add s)
  exact (hasDerivAt_complexSweepTime _).comp t hu

/-- The Strang step over the physical time increment of a complex sweep step. -/
def sweepComplexStrang (X : Fin m → A) (s z : ℂ) : A :=
  complexStrang X (complexSweepTime (s + z) - complexSweepTime s)

omit [NormedAlgebra ℚ A] [CompleteSpace A] in
/-- On real steps the complex sweep Strang step agrees with the real splitting. -/
theorem sweepComplexStrang_real (X : Fin m → A) (s t : ℝ) :
    sweepComplexStrang X s t = suzuki2 X (sweepTime (s + t) - sweepTime s) := by
  simp only [sweepComplexStrang, ← Complex.ofReal_add, complexSweepTime_real,
    ← Complex.ofReal_sub, complexStrang_real]

omit [NormedAlgebra ℚ A] [CompleteSpace A] in
/-- The real restriction of a complex Strang step is independent of the chosen real algebra. -/
theorem sweepComplexStrang_eq_suzuki2 [R : NormedAlgebra ℝ A] (X : Fin m → A) (s t : ℝ) :
    sweepComplexStrang X s t = suzuki2 X (sweepTime (s + t) - sweepTime s) := by
  rw [NormedAlgebra.ext_real R clockRealAlgebra]
  exact sweepComplexStrang_real X s t

/-- On the real axis the complex steps inherit the matching order of the real steps. -/
theorem sweepComplexStrang_sub_sweepComplexCell_isBigO [NormOneClass A]
    (X : Fin m → A) (q : ℕ) (s : ℝ) :
    (fun t : ℝ ↦ sweepComplexStrang X s t - sweepComplexCell (List.ofFn X) q s t) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ (2 * q + 1)) := by
  simp_rw [sweepComplexStrang_real, sweepComplexCell_real]
  exact suzuki2_sub_sweepComparisonCell_isBigO X q s

omit [NormedAlgebra ℚ A] in
/-- The clock speed scales the derivative of the Strang step in the complex sweep coordinate. -/
theorem hasDerivAt_sweepComplexStrang (X : Fin m → A) (s z : ℂ) :
    HasDerivAt (sweepComplexStrang X s)
      (sweepDensity (s + z) • deriv (complexStrang X)
        (complexSweepTime (s + z) - complexSweepTime s)) z := by
  have ht : HasDerivAt (fun v : ℂ ↦ complexSweepTime (s + v) - complexSweepTime s)
      (sweepDensity (s + z)) z := by
    simpa only [mul_one] using (hasDerivAt_clockSegment s 1 z).sub_const (complexSweepTime s)
  exact ((differentiable_complexStrang X _).hasDerivAt).scomp z ht

omit [NormedAlgebra ℚ A] in
/-- The Strang step is entire in the complex sweep displacement. -/
theorem differentiable_sweepComplexStrang (X : Fin m → A) (s : ℂ) :
    Differentiable ℂ (sweepComplexStrang X s) :=
  fun z ↦ (hasDerivAt_sweepComplexStrang X s z).differentiableAt

omit [NormedAlgebra ℚ A] [CompleteSpace A] in
private theorem alpha_two_le (X : Fin m → A) :
    αComm 2 X ≤ m ^ 3 * (4 * pairCommutatorNormSum X * commutatorGrowth X) := by
  unfold αComm
  calc
    _ ≤ ∑ _ : Fin 3 → Fin m, 4 * pairCommutatorNormSum X * commutatorGrowth X := by
      apply sum_le_sum
      intro p _
      let w : CommutatorWord (Fin m) := ⟨p 0, [p 1, p 2]⟩
      have hh := (isCommutatorGrowthBound_commutatorGrowth X).norm_eval_le_of_two_le w
        (show 2 ≤ 3 by decide)
      change ‖w.eval X‖ ≤ _
      have hd : w.degree = 3 := rfl
      rw [hd] at hh
      norm_num [Nat.factorial] at hh
      linarith only [hh]
    _ = _ := by simp

omit [NormedAlgebra ℚ A] in
/-- At normalized physical size at most `L`, the complex Strang defect retains
the cubic commutator factor. -/
theorem norm_complexStrang_sub_exp_le [NormOneClass A] (X : Fin m → A) (z : ℂ) {L : ℝ}
    (hL : ‖z‖ * generatorNormSum X ≤ L) :
    ‖complexStrang X z - exp (z • ∑ i, X i)‖ ≤
      (6 * m ^ 3 * Real.exp (4 * L)) *
        (4 * pairCommutatorNormSum X * commutatorGrowth X) * ‖z‖ ^ 3 := by
  have h := trotter_error_bound_comm_scaling (suzuki2Data m) (suzuki2Data_coeffAbsLeOne m)
    (z • X) 2 (by decide) (isOrderOf_suzuki2Data _) (by decide) 1 zero_le_one
  rw [← suzuki2_eq_eval, one_smul] at h
  have hn : (∑ i, ‖(z • X) i‖) = ‖z‖ * generatorNormSum X := generatorNormSum_smul X z
  have hsum : (∑ i, (z • X) i) = z • ∑ i, X i := by simp [smul_sum]
  rw [hsum, hn] at h
  apply h.trans
  have ha := alpha_two_le (z • X)
  rw [commutatorGrowth_smul, pairCommutatorNormSum_smul] at ha
  norm_num at h ⊢
  calc
    _ ≤ (16 / 3 : ℝ) * (m ^ 3 * (4 * (‖z‖ ^ 2 * pairCommutatorNormSum X) *
        (‖z‖ * commutatorGrowth X))) * Real.exp (4 * L) := by
      gcongr
      positivity [pairCommutatorNormSum_nonneg X, commutatorGrowth_nonneg X]
    _ ≤ _ := by
      have hn' : 0 ≤ (m : ℝ) ^ 3 * Real.exp (4 * L) *
          (4 * pairCommutatorNormSum X * commutatorGrowth X) * ‖z‖ ^ 3 := by
        positivity [pairCommutatorNormSum_nonneg X, commutatorGrowth_nonneg X]
      linarith only [hn']

/-- The physical displacement is bounded by the disk supremum of the clock speed. -/
theorem norm_complexSweepTime_sub_le (s : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    ‖complexSweepTime (s + z) - complexSweepTime s‖ ≤
      ‖z‖ * (4 * Real.exp (1 / 4)) * sweepWeight s := by
  let f (t : ℝ) := complexSweepTime (s + t * z)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := f)
    (fun t _ ↦ (hasDerivAt_clockSegment s z t).comp_ofReal.hasDerivWithinAt)
    (C := ‖z‖ * (4 * Real.exp (1 / 4)) * sweepWeight s) (fun t ht ↦ by
      have ht' := (norm_complexSegment_sub_start_le s z (Ico_subset_Icc_self ht)).trans
        (hz.trans (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4))
      rw [norm_mul]
      simpa only [mul_assoc, mul_comm ‖z‖] using
        mul_le_mul_of_nonneg_right (norm_sweepDensity_le s ht') (norm_nonneg z))
  simpa [f] using hh

/-- The leading clock generator integrates exactly along the complex segment. -/
theorem timeOrderedExp_segment_sweepDensity (X : A) (s z : ℂ) :
    timeOrderedExp (fun t : ℝ ↦ (z * sweepDensity (s + t * z)) • X) 0 1 =
      exp ((complexSweepTime (s + z) - complexSweepTime s) • X) := by
  let G (t : ℝ) := (z * sweepDensity (s + t * z)) • X
  let U (t : ℝ) := exp ((complexSweepTime (s + t * z) - complexSweepTime s) • X)
  have hc : Continuous G := (continuous_const.mul
    (differentiable_sweepDensity.continuous.comp (continuous_complexSegment s z))).smul
      continuous_const
  have hd (t : ℝ) : HasDerivAt U (G t * U t) t := by
    let h (v : ℂ) := complexSweepTime (s + v * z) - complexSweepTime s
    have hh := (hasDerivAt_clockSegment s z t).sub_const (complexSweepTime s)
    have he := (hasDerivAt_exp_smul_const' X (h t)).scomp (t : ℂ) hh
    simpa [G, U, h, Function.comp_def, smul_mul_assoc, mul_comm z] using!
      (he.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
  have hd' := timeOrderedExp_hasDerivAt G hc 0
  rw [NormedAlgebra.ext_real (normedAlgebraReal A) clockRealAlgebra] at hd'
  have hu := ode_solution_unique G hc hd' hd 0 (by simp [U, timeOrderedExp_initial])
  simpa [U, G] using congrFun hu 1

omit [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A] in
/-- Submultiplicativity bounds the pairwise commutator sum by the square of the norm sum. -/
theorem pairCommutatorNormSum_le_two_mul_sq (X : Fin m → A) :
    pairCommutatorNormSum X ≤ 2 * generatorNormSum X ^ 2 := by
  calc
    _ ≤ ∑ i, ∑ j ∈ univ.filter (i < ·), 2 * ‖X j‖ * ‖X i‖ :=
      sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ norm_commutator_le _ _
    _ ≤ ∑ i, ∑ j, 2 * ‖X j‖ * ‖X i‖ := sum_le_sum fun _ _ ↦
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
    _ = _ := by simp [← sum_mul, ← mul_sum, generatorNormSum, sq, mul_assoc]

/-- On a disk where the total physical size is bounded, the complex discrepancy has a
uniform cubic bound with a single clock envelope. Here `C` and `G` depend only on the arity
and the sweep clock respectively. -/
theorem norm_complexStrang_sub_sweepComplexCell_le [NormOneClass A] (X : Fin m → A)
    (q : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1 / 8)
    (hqr : (2 * sweepCoefficientBase m) * (4 * q) * r ≤ 1 / 2)
    (hsizeq : generatorNormSum X ≤ q) (hsize : r * generatorNormSum X ≤ 1)
    (s : ℝ) {z : ℂ} (hz : ‖z‖ ≤ r) :
    let G := 4 * Real.exp (1 / 4)
    let C := 2 * (2 * sweepCoefficientBase m) ^ 3
    ‖complexStrang X (complexSweepTime (s + z) - complexSweepTime s) -
      sweepComplexCell (List.ofFn X) q s z‖ ≤
      (6 * m ^ 3 * Real.exp (4 * G) * G ^ 3 + C * Real.exp (2 * G + 8 * C)) *
        (4 * pairCommutatorNormSum X * commutatorGrowth X) * r ^ 3 * sweepWeight s := by
  let G := 4 * Real.exp (1 / 4)
  let C := 2 * (2 * sweepCoefficientBase m) ^ 3
  let a := 4 * pairCommutatorNormSum X * commutatorGrowth X
  let l := List.ofFn X
  let τ := complexSweepTime (s + z) - complexSweepTime s
  change ‖complexStrang X τ - sweepComplexCell l q s z‖ ≤
    (6 * m ^ 3 * Real.exp (4 * G) * G ^ 3 + C * Real.exp (2 * G + 8 * C)) *
      a * r ^ 3 * sweepWeight s
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity [sweepCoefficientBase_pos m]
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity [pairCommutatorNormSum_nonneg X, commutatorGrowth_nonneg X]
  have hN := generatorNormSum_nonneg X
  have hμ := sweepWeight_nonneg s
  have hμ₁ := sweepWeight_le_one s
  have hτ : ‖τ‖ ≤ r * G * sweepWeight s :=
    (norm_complexSweepTime_sub_le s (hz.trans hr₁)).trans (by gcongr)
  have hτ' : ‖τ‖ ≤ r * G := hτ.trans (mul_le_of_le_one_right (by positivity) hμ₁)
  have hτN : ‖τ‖ * generatorNormSum X ≤ G := by
    calc
      _ ≤ (r * G) * generatorNormSum X := by gcongr
      _ = G * (r * generatorNormSum X) := by ring
      _ ≤ G := mul_le_of_le_one_right hG hsize
  have hτ₃ : ‖τ‖ ^ 3 ≤ r ^ 3 * G ^ 3 * sweepWeight s := by
    calc
      _ = ‖τ‖ ^ 2 * ‖τ‖ := by ring
      _ ≤ (r * G) ^ 2 * (r * G * sweepWeight s) := by gcongr
      _ = _ := by ring
  have hstr := norm_complexStrang_sub_exp_le X τ hτN
  let u (t : ℝ) : ℂ := s + t * z
  let B (t : ℝ) := (z * sweepDensity (u t)) • l.sum
  let F := segmentGenerator (fun h v ↦ sweepComparisonGenerator l q v h) s z
  have hcB : Continuous B := (continuous_const.mul
    (differentiable_sweepDensity.continuous.comp (continuous_complexSegment s z))).smul
      continuous_const
  have hcF : Continuous F :=
    continuous_segmentGenerator (differentiable_sweepComparisonGenerator l q z).continuous s
  have hu t (ht : t ∈ Icc (0 : ℝ) 1) : ‖u t - s‖ ≤ 1 / 8 :=
    (norm_complexSegment_sub_start_le s z ht).trans (hz.trans hr₁)
  have hdiff t (ht : t ∈ Icc (0 : ℝ) 1) : ‖F t - B t‖ ≤ C * a * r ^ 3 * sweepWeight s := by
    change ‖z • sweepComparisonGenerator l q (u t) z - (z * sweepDensity (u t)) • l.sum‖ ≤ _
    rw [mul_smul, ← smul_sub, norm_smul]
    calc
      _ ≤ r * (C * a * r ^ 2 * sweepWeight s) := mul_le_mul hz
        (norm_sweepComparisonGenerator_sub_le X q (.inr hsizeq) hr hqr s (hu t ht) hz)
        (norm_nonneg _) hr
      _ = _ := by ring
  have har : a * r ^ 3 ≤ 8 := by
    have hJ := (commutatorGrowth_le_maxGeneratorNorm X).trans
      (maxGeneratorNorm_le_generatorNormSum X)
    calc
      _ ≤ 4 * (2 * generatorNormSum X ^ 2) * generatorNormSum X * r ^ 3 := by
        dsimp only [a]
        gcongr <;> first
          | exact commutatorGrowth_nonneg X
          | exact pairCommutatorNormSum_le_two_mul_sq X
      _ = 8 * (r * generatorNormSum X) ^ 3 := by ring
      _ ≤ 8 := by nlinarith [pow_le_one₀ (n := 3) (mul_nonneg hr hN) hsize]
  have hbn t (ht : t ∈ Icc (0 : ℝ) 1) : ‖B t‖ ≤ G := by
    have hg : ‖sweepDensity (u t)‖ ≤ G :=
      norm_sweepDensity_le_four_mul_exp s ((hu t ht).trans (by norm_num))
    have hx : ‖l.sum‖ ≤ generatorNormSum X := by
      simpa [l, List.sum_ofFn, generatorNormSum] using norm_sum_le univ X
    calc
      _ = ‖z‖ * ‖sweepDensity (u t)‖ * ‖l.sum‖ := by simp only [B, norm_smul, norm_mul]
      _ ≤ r * G * generatorNormSum X := by gcongr
      _ = G * (r * generatorNormSum X) := by ring
      _ ≤ G := mul_le_of_le_one_right hG hsize
  have hsum t (ht : t ∈ Icc (0 : ℝ) 1) : ‖F t‖ + ‖B t‖ ≤ 2 * G + 8 * C := by
    have hh := (hdiff t ht).trans (mul_le_of_le_one_right (by positivity) hμ₁)
    have hadd := norm_add_le (F t - B t) (B t)
    rw [sub_add_cancel] at hadd
    linarith only [hh, hadd, hbn t ht, mul_le_mul_of_nonneg_left har hC]
  have hdu := timeOrderedExp_dist_le F B hcF hcB 0 1
  rw [NormedAlgebra.ext_real (normedAlgebraReal A) clockRealAlgebra] at hdu
  have hInt {f : ℝ → ℝ} {M : ℝ} (hf : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M) :
      |∫ t in (0 : ℝ)..1, f t| ≤ M := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (f := f) (C := M) (fun t ht ↦ by
        simpa [Real.norm_eq_abs] using hf t (by simpa using uIoc_subset_uIcc ht))
  have he := timeOrderedExp_segment_sweepDensity l.sum (s : ℂ) z
  have hls : l.sum = ∑ i, X i := List.sum_ofFn
  change timeOrderedExp B 0 1 = exp (τ • l.sum) at he
  rw [he, hls] at hdu
  calc
    _ ≤ ‖complexStrang X τ - exp (τ • ∑ i, X i)‖ +
      ‖sweepComplexCell l q s z - exp (τ • ∑ i, X i)‖ := by
        simpa only [norm_sub_rev (exp _) (sweepComplexCell ..)] using
          norm_sub_le_norm_sub_add_norm_sub (complexStrang X τ) (exp (τ • ∑ i, X i))
            (sweepComplexCell l q s z)
    _ ≤ (6 * m ^ 3 * Real.exp (4 * G)) * a * (r ^ 3 * G ^ 3 * sweepWeight s) +
        (C * a * r ^ 3 * sweepWeight s) * Real.exp (2 * G + 8 * C) := by
      apply add_le_add (hstr.trans (mul_le_mul_of_nonneg_left hτ₃ (by positivity)))
      apply hdu.trans
      apply mul_le_mul (hInt (fun t ht ↦ by simpa using hdiff t ht))
        (Real.exp_le_exp.mpr (hInt (fun t ht ↦ by
          simpa only [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using hsum t ht)))
        (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

end TrotterError
