/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.RealStepEstimate
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Growth
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.NormDisk
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.ComparisonBound

/-!
# Uniform comparison under the generator norm condition

On the disk of twice the working radius, Duhamel and the order-two Strang bound
control the actual cell discrepancy. Removing its zero of order `2q+1` and restricting
to half the disk absorbs the reciprocal order required when summing polygon vertices.
-/

@[expose] public noncomputable section

namespace TrotterError

open Filter Set Metric NormedSpace MeasureTheory
open scoped Topology

/-- Arity-dependent numerator of the working comparison radius. -/
def sweepComparisonRadius (m : ℕ) : ℝ := 1 / (32 * (1 + 2 * sweepCoefficientBase m))

/-- The comparison radius is positive, including for the empty family. -/
theorem sweepComparisonRadius_pos (m : ℕ) : 0 < sweepComparisonRadius m := by
  unfold sweepComparisonRadius
  positivity [sweepCoefficientBase_pos m]

/-- Cubic disk prefactor obtained from the two individual cell estimates. -/
def sweepCellNormConstant (m : ℕ) : ℝ :=
  let G := 4 * Real.exp (1 / 4)
  let C := 2 * (2 * sweepCoefficientBase m) ^ 3
  6 * m ^ 3 * Real.exp (4 * G) * G ^ 3 + C * Real.exp (2 * G + 8 * C)

private theorem sweepCellNormConstant_pos (m : ℕ) : 0 < sweepCellNormConstant m := by
  dsimp [sweepCellNormConstant]
  positivity [sweepCoefficientBase_pos m]

/-- Full sweep error prefactor for the norm branch, depending only on the arity. -/
def sweepNormComparisonConstant (m : ℕ) : ℝ :=
  (sweepWeight 0 + ∫ s in Ioi (0 : ℝ), sweepWeight s) * (32 * sweepCellNormConstant m)

/-- Positivity of the arity-dependent error prefactor. -/
theorem sweepNormComparisonConstant_pos (m : ℕ) : 0 < sweepNormComparisonConstant m := by
  exact mul_pos (add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (integral_nonneg (fun _ ↦ (Real.exp_pos _).le)))
    (mul_pos (by norm_num) (sweepCellNormConstant_pos _))

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
variable {m : ℕ}

private theorem norm_cell_le [NormOneClass A] (X : Fin m → A) {q : ℕ} (hq : 2 ≤ q)
    (hN : generatorNormSum X ≤ q) {δ : ℝ} (hδ : 0 < δ)
    (hδρ : δ ≤ sweepComparisonRadius m / q) (s : ℝ) :
    let ρ := sweepComparisonRadius m / q
    ‖@suzuki2 A _ (clockRealAlgebra (A := A)) m X (sweepTime (s + δ) - sweepTime s) -
      sweepComparisonCell (List.ofFn X) q s δ‖ ≤
      (32 * sweepCellNormConstant m * pairCommutatorNormSum X * commutatorGrowth X) *
        ρ ^ 3 / (2 * q + 1) * (δ / ρ) ^ (2 * q + 1) * sweepWeight s := by
  let ρ := sweepComparisonRadius m / q
  let k := 2 * q + 1
  let a := 4 * pairCommutatorNormSum X * commutatorGrowth X
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (by lia : 0 < q)
  have hρ : 0 < ρ := div_pos (sweepComparisonRadius_pos _) hq₀
  have hrad : sweepComparisonRadius m ≤ 1 / 32 := by
    unfold sweepComparisonRadius
    gcongr
    linarith [sweepCoefficientBase_pos m]
  have hρq : ρ * q = sweepComparisonRadius m := div_mul_cancel₀ _ hq₀.ne'
  have hr : 2 * ρ ≤ 1 / 8 := by
    have hh : ρ ≤ sweepComparisonRadius m := div_le_self (sweepComparisonRadius_pos _).le
      (by exact_mod_cast (by lia : 1 ≤ q))
    linarith
  have hqr : (2 * sweepCoefficientBase m) * (4 * q) * (2 * ρ) ≤ 1 / 2 := by
    calc
      _ = 16 * sweepCoefficientBase m * sweepComparisonRadius m := by rw [← hρq]; ring
      _ ≤ _ := by
        unfold sweepComparisonRadius
        have hpos : 0 < 32 * (1 + 2 * sweepCoefficientBase m) := by
          positivity [sweepCoefficientBase_pos m]
        rw [mul_one_div, div_le_iff₀ hpos]
        linarith [sweepCoefficientBase_pos m]
  have hs : 2 * ρ * generatorNormSum X ≤ 1 := by
    calc
      _ ≤ 2 * (ρ * q) := by rw [← mul_assoc]; gcongr
      _ ≤ 1 := by rw [hρq]; linarith
  let f (z : ℂ) := complexStrang X (complexSweepTime (s + z) - complexSweepTime s) -
    sweepComplexCell (List.ofFn X) q s z
  have hf : Differentiable ℂ f := by
    have ht : Differentiable ℂ complexSweepTime :=
      fun z ↦ (hasDerivAt_complexSweepTime z).differentiableAt
    exact ((differentiable_complexStrang X).comp
      ((ht.comp (differentiable_const _ |>.add differentiable_id)).sub_const _)).sub
        (differentiable_sweepComplexCell (List.ofFn X) q s)
  have he (t : ℝ) : f t = @suzuki2 A _ clockRealAlgebra m X (sweepTime (s + t) - sweepTime s) -
      sweepComparisonCell (List.ofFn X) q s t := by
    simp only [f, ← Complex.ofReal_add, complexSweepTime_real, ← Complex.ofReal_sub,
      complexStrang_real, sweepComplexCell_real]
  obtain ⟨g, hg, hfg⟩ := exists_differentiable_factor_of_isBigO_real hf k (by
    simp_rw [he]
    exact suzuki2_sub_sweepComparisonCell_isBigO X q s)
  let M := sweepCellNormConstant m * a * (2 * ρ) ^ 3 * sweepWeight s
  have hbd (z : ℂ) (hz : z ∈ sphere 0 (2 * ρ)) : ‖g z‖ ≤ M / (2 * ρ) ^ k := by
    have hez : ‖z‖ = 2 * ρ := by simpa [mem_sphere] using hz
    have hh : ‖f z‖ ≤ M := norm_complexStrang_sub_sweepComplexCell_le X q
      (by positivity) hr hqr hN hs s hez.le
    rw [hfg, norm_smul, norm_pow, hez] at hh
    exact (le_div_iff₀ (by positivity)).mpr (by linarith only [hh])
  have hgδ : ‖g δ‖ ≤ M / (2 * ρ) ^ k := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg.diffContOnCl
      (fun z hz ↦ hbd z (frontier_ball_subset_sphere hz)) (subset_closure ?_)
    simpa [mem_ball, Real.norm_eq_abs, abs_of_pos hδ] using
      (show δ < 2 * ρ by change δ ≤ ρ at hδρ; linarith)
  have hk : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hk₀ : (0 : ℝ) < k := by dsimp [k]; positivity
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity [pairCommutatorNormSum_nonneg X, commutatorGrowth_nonneg X]
  have hμ : 0 ≤ sweepWeight s := (Real.exp_pos _).le
  rw [← he, hfg, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  apply (mul_le_mul_of_nonneg_left hgδ (pow_nonneg hδ.le _)).trans
  let b := 8 * sweepCellNormConstant m * a * ρ ^ 3 * (δ / ρ) ^ k * sweepWeight s
  calc
    _ = b / 2 ^ k := by dsimp only [M, b]; rw [mul_pow, div_pow]; ring
    _ ≤ b / k := by
      exact div_le_div_of_nonneg_left
        (by dsimp only [b]; positivity [sweepCellNormConstant_pos m]) hk₀ hk
    _ = _ := by dsimp only [a, b, k, ρ]; push_cast; ring

attribute [local instance] sweepCellRealAlgebra

/-- Full-radius infinite-sweep comparison under the norm condition. The stronger
linear threshold suffices for this cell estimate and includes the paper's sublinear threshold. -/
theorem norm_infiniteSweep_sub_sweepFullEvolution_le_of_norm [StarRing A] [CStarRing A]
    [StarModule ℂ A] [StarModule ℝ A] [NormOneClass A] (X : Fin m → A)
    (hX : ∀ i, star (X i) = -X i) {q : ℕ} (hq : 2 ≤ q) (hN : generatorNormSum X ≤ q)
    {δ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ sweepComparisonRadius m / q) :
    let ρ := sweepComparisonRadius m / q
    ‖(infiniteSweep X hX δ hδ : A) - sweepFullEvolution (List.ofFn X) q ((δ : ℂ) ^ 2)‖ ≤
      sweepNormComparisonConstant m * pairCommutatorNormSum X * commutatorGrowth X *
        ρ ^ 2 / (2 * q + 1) * (δ / ρ) ^ (2 * q) := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (by lia : 0 < q)
  have hρ₁ : sweepComparisonRadius m / q ≤ 1 := by
    apply (div_le_iff₀ hq₀).mpr
    unfold sweepComparisonRadius
    rw [one_mul, div_le_iff₀ (by positivity [sweepCoefficientBase_pos m])]
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (by lia : 1 ≤ q)
    nlinarith [sweepCoefficientBase_pos m, mul_nonneg hq₀.le (sweepCoefficientBase_pos m).le]
  apply (norm_infiniteSweep_sub_sweepFullEvolution_le_of_cell_bound X hX q hδ (hδρ.trans hρ₁)
    (div_pos (sweepComparisonRadius_pos _) hq₀)
    (B := 32 * sweepCellNormConstant m * pairCommutatorNormSum X * commutatorGrowth X)
    (by positivity [sweepCellNormConstant_pos m, pairCommutatorNormSum_nonneg X,
      commutatorGrowth_nonneg X])
    (fun i ↦ ?_)).trans_eq
  · simp only [sweepNormComparisonConstant]
    ring
  · have hh := norm_cell_le X hq hN hδ hδρ (i * δ)
    rw [NormedAlgebra.ext_real (clockRealAlgebra (A := A)) sweepCellRealAlgebra] at hh
    simpa only [sweepWidth, add_mul, one_mul] using hh

/-- The Hamiltonian form of the comparison estimate at the paper's norm threshold,
with uniform constants fixed before the choice of operators or order. -/
theorem norm_infiniteSweep_sub_sweepFullEvolution_le_hamiltonian_of_norm
    [StarRing A] [CStarRing A] [StarModule ℂ A] [StarModule ℝ A] [NormOneClass A]
    (H : Fin m → A) (hH : ∀ i, star (H i) = H i) {q : ℕ} (hq : 2 ≤ q)
    (hN : generatorNormSum H ≤ (q : ℝ) ^ (2 / 3 : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ sweepComparisonRadius m / q) :
    let ρ := sweepComparisonRadius m / q
    ‖(infiniteSweep ((-Complex.I) • H) (star_neg_I_smul_of_selfAdjoint hH) δ hδ : A) -
      sweepFullEvolution (List.ofFn ((-Complex.I) • H)) q ((δ : ℂ) ^ 2)‖ ≤
      sweepNormComparisonConstant m * pairCommutatorNormSum H * commutatorGrowth H *
        ρ ^ 2 / (2 * q + 1) * (δ / ρ) ^ (2 * q) := by
  have hh : generatorNormSum ((-Complex.I) • H) ≤ q := by
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (by lia : 1 ≤ q)
    simpa [generatorNormSum, norm_smul] using hN.trans
      (Real.rpow_le_rpow_of_exponent_le hq' (by norm_num : (2 / 3 : ℝ) ≤ 1))
  simpa only [pairCommutatorNormSum_smul, commutatorGrowth_smul, norm_neg, Complex.norm_I,
    one_pow, one_mul] using norm_infiniteSweep_sub_sweepFullEvolution_le_of_norm
      ((-Complex.I) • H) (star_neg_I_smul_of_selfAdjoint hH) hq hh hδ hδρ

end TrotterError
