/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Commutator.Scaling
public import FQFP.CQM.Qudit.State.Spectral.EnergyProjection
import FQFP.Analysis.Normed.Algebra.ProductFormula.Estimates

/-!
# Single-step defects on an energy window

The Hermitian defect is the additive kernel multiplied by `-i`. Its Taylor
coefficients keep the ordered commutators and its remainder keeps the integral
conjugations, so the two projected blocks can subsequently be estimated separately.
-/

@[expose] public noncomputable section

open scoped RealScalar
open Finset NormedSpace TrotterError MeasureTheory

namespace TrotterError

variable {Υ Γ : ℕ} (P : ProductFormulaData Υ Γ)
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

private theorem kernel_continuous (A : Fin Γ → B) : Continuous (additiveKernel P A) := by
  cases ‹NormedAlgebra ℝ B› using NormedAlgebra.real_induction
  exact continuous_additiveKernel P A

private theorem kernel_integral (A : Fin Γ → B) (t : ℝ) :
    P.eval A t - exp (t • ∑ j, A j) = ∫ v in 0..t,
      exp ((t - v) • ∑ j, A j) * P.eval A v * additiveKernel P A v := by
  cases ‹NormedAlgebra ℝ B› using NormedAlgebra.real_induction
  exact sub_eq_iff_eq_add.mpr ((errorType_additive P A t).trans (add_comm ..))

private theorem eval_continuous (A : Fin Γ → B) : Continuous (P.eval A) := by
  cases ‹NormedAlgebra ℝ B› using NormedAlgebra.real_induction
  exact continuous_eval P A

private theorem kernel_deriv (A : Fin Γ → B) (t : ℝ) :
    deriv (P.eval A) t = (∑ j, A j) * P.eval A t + P.eval A t * additiveKernel P A t := by
  cases ‹NormedAlgebra ℝ B› using NormedAlgebra.real_induction
  rw [← additiveResidual_eq_eval_mul_kernel]
  exact (eval_hasDerivAt_additive P A t).deriv

omit [CompleteSpace B] in
private theorem star_conjCoeff [StarRing B] [StarModule ℝ B] {s : ℕ} (Z : Fin s → B) (Y : B)
    (hz : ∀ i, star (Z i) = -Z i) (hy : star Y = -Y) (q : ℕ) :
    star (conjCoeff Z Y q) = -conjCoeff Z Y q := by
  have hp (X W : B) (hx : star X = -X) (hw : star W = -W) (n : ℕ) :
      star (adPow X n W) = -(adPow X n W) := by
    induction n with
    | zero => simpa using hw
    | succ n ih => simp only [adPow, ad_pow_succ, Ring.lie_def, star_sub, star_mul, ih, hx,
        neg_mul_neg, neg_sub]
  have ha (u : Fin s → ℕ) : star (adSequence Z u Y) = -adSequence Z u Y := by
    induction s with
    | zero => exact hy
    | succ s ih => exact hp _ _ (hz _) (ih _ (fun j ↦ hz j.castSucc) _) _
  simp only [conjCoeff, star_sum, star_smul_of_skew (ha _), sum_neg_distrib]

omit [CompleteSpace B] in
/-- Every unsigned coefficient in the additive kernel is skew-adjoint for skew generators. -/
theorem star_additiveKernelCoeff [StarRing B] [StarModule ℝ B] (A : Fin Γ → B)
    (ha : ∀ j, star (A j) = -A j) (q : ℕ) :
    star (additiveKernelCoeff P A q) = -additiveKernelCoeff P A q := by
  have hi i := star_conjCoeff (suffixGenerators P A i) (P.generator A i)
    (fun _ ↦ star_generator_of_skew P A ha _) (star_generator_of_skew P A ha i) q
  have hall := star_conjCoeff (orderedGenerators P A) (∑ j, A j)
    (fun _ ↦ star_generator_of_skew P A ha _) (sum_skewAdjoint A ha) q
  simp only [additiveKernelCoeff, star_sub, star_sum, hi, hall, sum_neg_distrib]
  abel

end TrotterError

namespace Qudit

variable {S : Qudit} {Υ Γ : ℕ} (P : ProductFormulaData Υ Γ) (A : Fin Γ → Operator S)

/-- The Hermitian defect of the product-formula step in the Schrödinger convention. -/
def productFormulaDefect (t : ℝ) : Operator S := -Complex.I • additiveKernel P A t

/-- The coefficient of positive powers of real time in the Hermitian defect. -/
def defectCoeff (q : ℕ) : Operator S :=
  -Complex.I • ((-1 : ℝ) ^ q • additiveKernelCoeff P A q)

/-- The integral commutator remainder of the Hermitian defect. -/
def defectRemainder (m : ℕ) (t : ℝ) : Operator S := -Complex.I • additiveKernelRemainder P A m t

/-- The kernel convention gives the physical defect `T†HT - iT†T'`. -/
theorem productFormulaDefect_eq_deriv (ha : ∀ j, star (A j) = -A j)
    (H : Operator S) (hgen : ∑ j, A j = -Complex.I • H) (t : ℝ) :
    productFormulaDefect P A t = star (P.eval A t) * H * P.eval A t -
      Complex.I • (star (P.eval A t) * deriv (P.eval A) t) := by
  let : NormedAlgebra ℚ (Operator S) := .restrictScalars ℚ ℂ _
  have hu := (Unitary.mem_iff.mp (P.eval_mem_unitary_of_skewAdjoint A ha t)).1
  rw [kernel_deriv, hgen, mul_add, ← mul_assoc _ (P.eval A t), hu, one_mul, smul_add,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  simp [productFormulaDefect, ← mul_assoc]

/-- Self-adjointness holds coefficient by coefficient. -/
theorem isSelfAdjoint_defectCoeff (ha : ∀ j, star (A j) = -A j) (q : ℕ) :
    IsSelfAdjoint (defectCoeff P A q) := by
  change star _ = _
  simp [defectCoeff, star_smul, star_additiveKernelCoeff P A ha, smul_neg]

/-- The order conditions cancel the low-degree coefficients for every cutoff. -/
theorem defectCoeff_eq_zero_of_lt {p q : ℕ} (hp : 1 ≤ p) (horder : P.IsOrderOf p A)
    (hq : q < p) : defectCoeff P A q = 0 := by
  rcases subsingleton_or_nontrivial S.state with h | h
  · exact Subsingleton.elim _ _
  simp [defectCoeff, additiveKernelCoeff_eq_zero_of_lt P A hp horder hq]

/-- Exact defect expansion from the order up to the chosen truncation. -/
theorem productFormulaDefect_expansion {p m : ℕ} (hp : 1 ≤ p) (hm : p ≤ m)
    (horder : P.IsOrderOf p A) (t : ℝ) :
    productFormulaDefect P A t =
      (∑ q ∈ Ico p m, t ^ q • defectCoeff P A q) + defectRemainder P A m t := by
  have hz : ∑ q ∈ range p, t ^ q • defectCoeff P A q = 0 := sum_eq_zero fun q hq ↦ by
    rw [defectCoeff_eq_zero_of_lt P A hp horder (mem_range.mp hq), smul_zero]
  rw [← zero_add (∑ q ∈ Ico p m, _), ← hz, sum_range_add_sum_Ico _ hm, productFormulaDefect,
    additiveKernel_expansion P A (hp.trans hm), smul_add, Finset.smul_sum]
  congr 1
  apply sum_congr rfl
  intro q _
  rw [defectCoeff, smul_comm (t ^ q), smul_smul, ← mul_pow, mul_neg_one]

private theorem continuous_defectRemainder {m : ℕ} (hm : 1 ≤ m) :
    Continuous (defectRemainder P A m) := by
  have he (t : ℝ) := additiveKernel_expansion P A hm t
  have h : additiveKernelRemainder P A m = fun t ↦ additiveKernel P A t -
      ∑ q ∈ range m, (-t) ^ q • additiveKernelCoeff P A q := by
    funext t
    rw [he]; abel
  unfold defectRemainder
  rw [h]
  have hc : Continuous (fun t : ℝ ↦ ∑ q ∈ range m, (-t) ^ q • additiveKernelCoeff P A q) := by
    fun_prop
  exact (continuous_const (y := -Complex.I)).smul ((kernel_continuous P A).sub hc)

private theorem norm_integral_le_along_step {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → V) (t : ℝ) :
    ‖∫ x in 0..t, f x‖ ≤ ∫ v in 0..|t|, ‖f (if 0 ≤ t then v else -v)‖ := by
  by_cases ht : 0 ≤ t
  · simpa [ht, abs_of_nonneg ht] using
      (intervalIntegral.norm_integral_le_integral_norm (f := f) ht)
  · have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun x ↦ f (-x))
      (neg_nonneg.mpr (le_of_not_ge ht))
    rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero, intervalIntegral.integral_symm,
      norm_neg] at hn
    simpa [ht, abs_of_neg (lt_of_not_ge ht)] using hn

/-- Duhamel's estimate with the input factor kept on the right, for either sign of time. -/
theorem norm_step_mul_le_integral_defect (ha : ∀ j, star (A j) = -A j) (R : Operator S) (t : ℝ) :
    ‖(P.eval A t - exp (t • ∑ j, A j)) * R‖ ≤
      ∫ v in 0..|t|, ‖productFormulaDefect P A (if 0 ≤ t then v else -v) * R‖ := by
  let : NormedAlgebra ℚ (Operator S) := .restrictScalars ℚ ℂ _
  let f (v : ℝ) := exp ((t - v) • ∑ j, A j) * P.eval A v * additiveKernel P A v
  have hc : Continuous f :=
    (((exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)).mul
      (eval_continuous P A)).mul (kernel_continuous P A))
  have hi := ((ContinuousLinearMap.mul ℝ (Operator S)).flip R).intervalIntegral_comp_comm
    (μ := volume) (hc.intervalIntegrable 0 t)
  change (∫ v in 0..t, f v * R) = (∫ v in 0..t, f v) * R at hi
  rw [kernel_integral]
  change ‖(∫ v in 0..t, f v) * R‖ ≤ _
  rw [← hi]
  apply (norm_integral_le_along_step (fun v ↦ f v * R) t).trans_eq
  apply intervalIntegral.integral_congr
  intro v _
  let x := if 0 ≤ t then v else -v
  let U : unitary (Operator S) := ⟨_, exp_smul_mem_unitary_of_skewAdjoint (sum_skewAdjoint A ha)
    (t - x)⟩
  let V : unitary (Operator S) := ⟨_, P.eval_mem_unitary_of_skewAdjoint A ha x⟩
  change ‖((U : Operator S) * (V : Operator S) * additiveKernel P A x) * R‖ =
    ‖(-Complex.I • additiveKernel P A x) * R‖
  simp only [mul_assoc, CStarRing.norm_coe_unitary_mul, smul_mul_assoc, norm_smul, norm_neg,
    Complex.norm_I, one_mul]

private theorem norm_right_block_le (B L R : Operator S) (hL : L * R = R) (hR : ‖R‖ ≤ 1) :
    ‖B * R‖ ≤ ‖(1 - L) * B * R‖ + ‖L * B * L‖ := by
  have he : B * R = (1 - L) * B * R + (L * B * L) * R := by
    rw [mul_assoc (L * B) L R, hL, sub_mul, sub_mul, one_mul]
    abel
  rw [he]
  apply (norm_add_le ..).trans
  exact add_le_add le_rfl ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) hR))

/-- Single-step error with separate leakage and compressed coefficient norms.
For negative time the remainder is sampled on the reverse ray. -/
theorem norm_step_mul_projection_le (ha : ∀ j, star (A j) = -A j) (R L : Operator S)
    (hR : ‖R‖ ≤ 1) (hL : L * R = R) {p m : ℕ} (hp : 1 ≤ p) (hm : p ≤ m)
    (horder : P.IsOrderOf p A) (t : ℝ) :
    ‖(P.eval A t - exp (t • ∑ j, A j)) * R‖ ≤
      (∫ v in 0..|t|, ‖defectRemainder P A m (if 0 ≤ t then v else -v)‖) +
      (∑ q ∈ Ico p m, |t| ^ (q + 1) / ((q : ℝ) + 1) * ‖(1 - L) * defectCoeff P A q * R‖) +
      ∑ q ∈ Ico p m, |t| ^ (q + 1) / ((q : ℝ) + 1) * ‖L * defectCoeff P A q * L‖ := by
  let C := defectCoeff P A
  let leak (q : ℕ) := ‖(1 - L) * C q * R‖
  let low (q : ℕ) := ‖L * C q * L‖
  let ray (v : ℝ) := if 0 ≤ t then v else -v
  let rem (v : ℝ) := ‖defectRemainder P A m (ray v)‖
  have hray : Continuous ray := by unfold ray; split <;> fun_prop
  have hrem : Continuous rem := ((continuous_defectRemainder P A (hp.trans hm)).comp hray).norm
  have hstep : Continuous (fun v ↦ ‖productFormulaDefect P A (ray v) * R‖) :=
    (((continuous_const (y := -Complex.I)).smul ((kernel_continuous P A).comp hray)).mul
      continuous_const).norm
  have hc : Continuous (fun v : ℝ ↦ rem v + ∑ q ∈ Ico p m, v ^ q * (leak q + low q)) := by
    fun_prop
  apply (norm_step_mul_le_integral_defect P A ha R t).trans
  calc
    _ ≤ ∫ v in 0..|t|, rem v + ∑ q ∈ Ico p m, v ^ q * (leak q + low q) := by
      apply intervalIntegral.integral_mono_on (abs_nonneg t)
        (hstep.intervalIntegrable ..) (hc.intervalIntegrable ..)
      intro v hv
      have hv' : |ray v| = v := by
        dsimp [ray]; split <;> simp [abs_of_nonneg hv.1]
      rw [productFormulaDefect_expansion P A hp hm horder, add_mul, sum_mul, add_comm]
      apply (norm_add_le ..).trans
      apply add_le_add ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) hR))
      apply (norm_sum_le ..).trans
      apply sum_le_sum
      intro q _
      rw [smul_mul_assoc, norm_smul, Real.norm_eq_abs, abs_pow, hv']
      exact mul_le_mul_of_nonneg_left (norm_right_block_le (C q) L R hL hR) (pow_nonneg hv.1 q)
    _ = _ := by
      rw [intervalIntegral.integral_add (hrem.intervalIntegrable ..)
        ((show Continuous (fun v : ℝ ↦ ∑ q ∈ Ico p m, v ^ q * (leak q + low q)) by
          fun_prop).intervalIntegrable ..), intervalIntegral.integral_finsetSum
            (f := fun q (v : ℝ) ↦ v ^ q * (leak q + low q))
            (fun q _ ↦ ((continuous_id.pow q).mul continuous_const).intervalIntegrable ..)]
      simp only [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero _),
        sub_zero]
      simp only [mul_add, sum_add_distrib, add_assoc]
      rfl

/-- Energy-window form of the single-step defect estimate for two nested cutoffs. -/
theorem norm_step_mul_energyProjection_le (ha : ∀ j, star (A j) = -A j) (H : Operator S)
    (hH : H.IsSymmetric) {E F : ℝ} (hEF : E ≤ F) {p m : ℕ} (hp : 1 ≤ p) (hm : p ≤ m)
    (horder : P.IsOrderOf p A) (t : ℝ) :
    let R : Operator S := Operator.energyProjection H hH E
    let L : Operator S := Operator.energyProjection H hH F
    ‖(P.eval A t - exp (t • ∑ j, A j)) * R‖ ≤
      (∫ v in 0..|t|, ‖defectRemainder P A m (if 0 ≤ t then v else -v)‖) +
      (∑ q ∈ Ico p m, |t| ^ (q + 1) / ((q : ℝ) + 1) * ‖(1 - L) * defectCoeff P A q * R‖) +
      ∑ q ∈ Ico p m, |t| ^ (q + 1) / ((q : ℝ) + 1) * ‖L * defectCoeff P A q * L‖ := by
  intro R L
  exact norm_step_mul_projection_le P A ha R L
    (Operator.isStarProjection_energyProjection hH E).norm_le
    ((Operator.energyProjection_mul hH F E).trans (by rw [min_eq_right hEF])) hp hm horder t

end Qudit
