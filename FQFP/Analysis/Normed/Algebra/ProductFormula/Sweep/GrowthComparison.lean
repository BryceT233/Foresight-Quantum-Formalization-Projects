/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.RelativeStepEstimate
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Strang.GrowthDefect
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.CellLogDeriv
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.NormComparison
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.ZeroGrowth

/-!
# Infinite sweep comparison under the commutator growth condition

Both logarithmic derivatives contain the same leading clock field. The remaining
terms admit a common cubic-commutator bound on the disk of radius inversely
proportional to the order, even when the total operator norm is arbitrarily large.
-/

@[expose] public noncomputable section

namespace TrotterError

open Filter Set Metric NormedSpace MeasureTheory
open scoped Topology

/-- Arity-dependent radius numerator for both comparison regimes. -/
def sweepUniformRadius (m : ℕ) : ℝ :=
  let C := 2 * sweepCoefficientBase m
  let G := 4 * Real.exp (1 / 4)
  1 / (64 * (1 + C + m * G + 24 * C ^ 3))

/-- The uniform radius is positive for every arity. -/
theorem sweepUniformRadius_pos (m : ℕ) : 0 < sweepUniformRadius m := by
  dsimp [sweepUniformRadius]
  positivity [sweepCoefficientBase_pos m]

/-- Disk prefactor for the nonlinear parts of both right logarithmic derivatives. -/
def sweepCellGrowthConstant (m : ℕ) : ℝ :=
  (2 * sweepCoefficientBase m) ^ 3 * (8 + 4 * (2 * Real.exp 1) ^ 3) +
    4 * m ^ 3 * (4 * Real.exp (1 / 4)) ^ 3

private theorem cellGrowthConstant_pos (m : ℕ) : 0 < sweepCellGrowthConstant m := by
  unfold sweepCellGrowthConstant
  positivity [sweepCoefficientBase_pos m]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
variable [NormOneClass A] {m : ℕ}
attribute [local instance] clockRealAlgebra

private theorem inverse_of_pair {R : Type*} [MonoidWithZero R] {a b : R}
    (h : a * b = 1) (h' : b * a = 1) :
    IsUnit a ∧ Ring.inverse a = b := by
  let u : Rˣ := ⟨a, b, h, h'⟩
  exact ⟨u.isUnit, Ring.inverse_unit u⟩

private theorem cell_logDeriv_bound (H : Fin m → A) (q : ℕ) (s : ℝ) {r : ℝ}
    (hJ : 0 < commutatorGrowth H) (hJ₁ : commutatorGrowth H ≤ 1)
    (hc : 2 * Real.exp 1 * commutatorGrowth H ≤ 1) (hr : 0 ≤ r) (hr₁ : r ≤ 1 / 8)
    (hqr : (2 * sweepCoefficientBase m) * (4 * q) * r ≤ 1 / 4)
    (hstr : (m * (r * (4 * Real.exp (1 / 4)))) * (2 * commutatorGrowth H) ≤ 1 / 2)
    (hL : let K := commutatorGrowth H
      r * (m * (4 * Real.exp (1 / 4)) * (2 * Real.exp 1 * K) +
        4 * (2 * sweepCoefficientBase m) ^ 3 * (6 * (2 * Real.exp 1 * K) ^ 3) * r ^ 2) ≤ 1 / 2)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    let l := List.ofFn H
    let U := sweepComplexCell l q s
    let S (v : ℂ) := complexStrang H (complexSweepTime (s + v) - complexSweepTime s)
    ‖deriv U z * Ring.inverse (U z) - deriv S z * Ring.inverse (S z)‖ ≤
      sweepCellGrowthConstant m * pairCommutatorNormSum H * commutatorGrowth H * r ^ 2 *
        sweepWeight s := by
  let l := List.ofFn H
  let G := segmentGenerator (fun h u ↦ sweepComparisonGenerator l q u h) s z
  let τ (v : ℂ) := complexSweepTime (s + v) - complexSweepTime s
  let U := sweepComplexCell l q s
  let S (v : ℂ) := complexStrang H (τ v)
  let g := sweepDensity (s + z)
  let B := 4 * Real.exp (1 / 4)
  have hcG : Continuous G := ((differentiable_sweepComparisonGenerator l q z).continuous.comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).const_smul z
  have hU₁ := timeOrderedExp_mul_inv_self G hcG 0 1
  have hU₂ := timeOrderedExp_inv_mul_self G hcG 0 1
  rw [NormedAlgebra.ext_real (normedAlgebraReal A) clockRealAlgebra] at hU₁ hU₂
  have hu : Ring.inverse (U z) = timeOrderedExp G 1 0 := (inverse_of_pair hU₁ hU₂).2
  have hs : Ring.inverse (S z) = complexStrang H (-τ z) := (inverse_of_pair
    (complexStrang_mul_neg H (τ z)) (by simpa using complexStrang_mul_neg H (-τ z))).2
  have ht : HasDerivAt τ g z := by
    simpa [τ, g, Function.comp_def] using (((hasDerivAt_complexSweepTime (s + z)).comp z
      ((hasDerivAt_id z).const_add (s : ℂ))).sub_const (complexSweepTime s))
  have hd : deriv S z = g • deriv (complexStrang H) (τ z) :=
    (((differentiable_complexStrang H (τ z)).hasDerivAt).scomp z ht).deriv
  have hμ : sweepWeight s ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.exp_pos s])
  have hg : ‖g‖ ≤ B * sweepWeight s := norm_sweepDensity_le s (by
    simp only [add_sub_cancel_left]; linarith [hz.trans hr₁])
  have hτ : ‖τ z‖ ≤ r * B := (norm_complexSweepTime_sub_le s (hz.trans hr₁)).trans
    ((mul_le_of_le_one_right (by positivity) hμ).trans (by gcongr))
  have hstr' := norm_deriv_complexStrang_mul_neg_sub_le H
    (isCommutatorGrowthBound_commutatorGrowth H) (τ z) (le_trans (by
      gcongr) hstr)
  have hS : ‖deriv S z * Ring.inverse (S z) - g • l.sum‖ ≤
      (4 * m ^ 3 * B ^ 3) * pairCommutatorNormSum H * commutatorGrowth H * r ^ 2 *
        sweepWeight s := by
    rw [hd, hs, smul_mul_assoc, ← smul_sub, norm_smul]
    apply (mul_le_mul hg hstr' (norm_nonneg _) (by
      dsimp [B]; positivity [show 0 ≤ sweepWeight s from (Real.exp_pos _).le])).trans
    calc
      _ ≤ (B * sweepWeight s) *
          (4 * m ^ 3 * pairCommutatorNormSum H * commutatorGrowth H * (r * B) ^ 2) := by
        gcongr <;> positivity [show 0 ≤ sweepWeight s from (Real.exp_pos _).le,
          pairCommutatorNormSum_nonneg H, hJ.le, show 0 ≤ B by dsimp [B]; positivity]
      _ = _ := by ring
  have hU := norm_deriv_sweepComplexCell_mul_reverse_sub_le H q hJ hJ₁ hc hr hr₁ hqr hL s hz
  change ‖deriv U z * Ring.inverse (U z) - deriv S z * Ring.inverse (S z)‖ ≤ _
  rw [hu]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (g • l.sum) _).trans
  rw [norm_sub_rev (g • l.sum)]
  exact (add_le_add hU hS).trans_eq (by dsimp only [sweepCellGrowthConstant, B]; ring)

/-- Small positive growth threshold used uniformly at every order and arity. -/
def sweepGrowthThreshold : ℝ := min 1 (1 / (2 * Real.exp 1))

/-- The uniform growth hypothesis admits positive scales. -/
theorem sweepGrowthThreshold_pos : 0 < sweepGrowthThreshold := lt_min (by norm_num) (by positivity)

private theorem radius_conditions (m : ℕ) {q : ℕ} (hq : 2 ≤ q) {K : ℝ} (hK : 0 ≤ K)
    (hsmall : K ≤ sweepGrowthThreshold) :
    let r := sweepUniformRadius m / q
    let C := 2 * sweepCoefficientBase m
    let G := 4 * Real.exp (1 / 4)
    0 < r ∧ r ≤ 1 / 8 ∧ K ≤ 1 ∧ 2 * Real.exp 1 * K ≤ 1 ∧ C * (4 * q) * r ≤ 1 / 4 ∧
      (m * (r * G)) * (2 * K) ≤ 1 / 2 ∧
      r * (m * G * (2 * Real.exp 1 * K) +
        4 * C ^ 3 * (6 * (2 * Real.exp 1 * K) ^ 3) * r ^ 2) ≤ 1 / 2 := by
  let r := sweepUniformRadius m / q
  let C := 2 * sweepCoefficientBase m
  let G := 4 * Real.exp (1 / 4)
  let D := 64 * (1 + C + m * G + 24 * C ^ 3)
  have hC : 0 ≤ C := by dsimp [C]; positivity [sweepCoefficientBase_pos m]
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (by lia : 1 ≤ q)
  have hq₀ : (0 : ℝ) < q := by linarith
  have hr : 0 < r := div_pos (sweepUniformRadius_pos m) hq₀
  have hrD : r ≤ 1 / D := div_le_self (sweepUniformRadius_pos m).le hq'
  have h64 : 1 / D ≤ (1 / 64 : ℝ) := by
    apply one_div_le_one_div_of_le (by norm_num)
    dsimp [D]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hG, pow_nonneg hC 3]
  have hr₁ : r ≤ 1 := by linarith [hrD.trans h64]
  have hc : 2 * Real.exp 1 * K ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hsmall.trans (min_le_right ..))
  have hk₁ : K ≤ 1 := hsmall.trans (min_le_left ..)
  refine ⟨hr, (hrD.trans h64).trans (by norm_num), hk₁, hc, ?_, ?_, ?_⟩
  · have he : C * (4 * q) * r = 4 * C / D := by
      change C * (4 * (q : ℝ)) * ((1 / D) / q) = _
      field_simp
    rw [he, div_le_iff₀ hD]
    dsimp [D]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hG, pow_nonneg hC 3]
  · calc
      _ ≤ (m * ((1 / D) * G)) * (2 * 1) := by gcongr
      _ = 2 * (m * G) / D := by ring
      _ ≤ _ := by
        rw [div_le_iff₀ hD]; dsimp [D]
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hG, pow_nonneg hC 3]
  · have he₃ : (2 * Real.exp 1 * K) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) hc
    have hr₂ : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr₁
    calc
      _ ≤ (1 / D) * (m * G * 1 + 4 * C ^ 3 * (6 * 1) * 1) := by gcongr
      _ = (m * G + 24 * C ^ 3) / D := by ring
      _ ≤ _ := by
        rw [div_le_iff₀ hD]; dsimp [D]
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hG, pow_nonneg hC 3]

section Cell

variable [StarRing A] [CStarRing A] [StarModule ℂ A] [StarModule ℝ A]

private theorem growth_cell_le (H : Fin m → A) (hH : ∀ i, star (H i) = -H i)
    {q : ℕ} (hq : 2 ≤ q) (hJ : 0 < commutatorGrowth H)
    (hsmall : commutatorGrowth H ≤ sweepGrowthThreshold) (s : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ sweepUniformRadius m / q) :
    let r := sweepUniformRadius m / q
    ‖suzuki2 H (sweepTime (s + δ) - sweepTime s) - sweepComparisonCell (List.ofFn H) q s δ‖ ≤
      (sweepCellGrowthConstant m * pairCommutatorNormSum H * commutatorGrowth H) *
        r ^ 3 / (2 * q + 1) * (δ / r) ^ (2 * q + 1) * sweepWeight s := by
  let r := sweepUniformRadius m / q
  let l := List.ofFn H
  let U := sweepComplexCell l q s
  let τ (z : ℂ) := complexSweepTime (s + z) - complexSweepTime s
  let S (z : ℂ) := complexStrang H (τ z)
  have hSr (t : ℝ) : S t = suzuki2 H (sweepTime (s + t) - sweepTime s) := by
    simp only [S, τ, ← Complex.ofReal_add, complexSweepTime_real, ← Complex.ofReal_sub,
      complexStrang_real]
  have hUr (t : ℝ) : U t = sweepComparisonCell l q s t := sweepComplexCell_real l q s t
  have ht : Differentiable ℂ complexSweepTime :=
    fun z ↦ (hasDerivAt_complexSweepTime z).differentiableAt
  have hS : Differentiable ℂ S := (differentiable_complexStrang H).comp
    ((ht.comp ((differentiable_const _).add differentiable_id)).sub_const _)
  have huS (z : ℂ) : IsUnit (S z) := (inverse_of_pair (complexStrang_mul_neg H (τ z))
    (by simpa using complexStrang_mul_neg H (-τ z))).1
  have huU (z : ℂ) : IsUnit (U z) := by
    have hc : Continuous (segmentGenerator (fun h u ↦ sweepComparisonGenerator l q u h) s z) :=
      ((differentiable_sweepComparisonGenerator l q z).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).const_smul _
    have hh := isUnit_timeOrderedExp _ hc 0 1
    rw [NormedAlgebra.ext_real (normedAlgebraReal A) clockRealAlgebra] at hh
    exact hh
  have huSr (t : ℝ) : S t ∈ unitary A := by rw [hSr]; exact (suzuki2Unitary H hH _).property
  have hl : ∀ a ∈ l, star a = -a := by simpa [l, List.mem_ofFn] using hH
  have huUr (t : ℝ) : U t ∈ unitary A := by
    rw [hUr]
    let : @StarModule ℝ A _ _ (sweepCellRealAlgebra (A := A)).toSMul := by
      rw [NormedAlgebra.ext_real (sweepCellRealAlgebra (A := A)) clockRealAlgebra]
      infer_instance
    have hh := sweepComparisonCell_mem_unitary l hl q s t
    exact hh
  obtain ⟨hr, hr₁, hJ₁, hc, hqr, hstr, hL⟩ := radius_conditions m hq hJ.le hsmall
  have hmatch := (suzuki2_sub_sweepComparisonCell_isBigO H q s).neg_left
  have hh := norm_sub_le_of_logDeriv_sub_le (S := S) (U := U) hS
    (differentiable_sweepComplexCell l q s) huS huU huSr huUr (2 * q)
    (by simpa only [hUr, hSr, neg_sub, Pi.neg_apply] using hmatch)
    hr (fun z hz ↦ cell_logDeriv_bound H q s hJ hJ₁ hc hr.le hr₁ hqr hstr hL
      (show ‖z‖ ≤ r by exact le_of_eq (by simpa [mem_sphere] using hz))) ⟨hδ.le, hδr⟩
  rw [hUr, hSr, norm_sub_rev] at hh
  apply hh.trans_eq
  push_cast
  ring

end Cell

attribute [local instance] sweepCellRealAlgebra
variable [StarRing A] [CStarRing A] [StarModule ℂ A] [StarModule ℝ A]

/-- Arity-dependent prefactor, shared by the norm and growth branches. -/
def sweepUniformConstant (m : ℕ) : ℝ := max (sweepNormComparisonConstant m)
  ((sweepWeight 0 + ∫ s in Ioi (0 : ℝ), sweepWeight s) * sweepCellGrowthConstant m)

/-- Positivity of the common comparison prefactor. -/
theorem sweepUniformConstant_pos (m : ℕ) : 0 < sweepUniformConstant m :=
  (sweepNormComparisonConstant_pos m).trans_le (le_max_left ..)

private theorem uniformRadius_le_normRadius (m : ℕ) :
    sweepUniformRadius m ≤ sweepComparisonRadius m := by
  dsimp [sweepUniformRadius, sweepComparisonRadius]
  apply one_div_le_one_div_of_le (by positivity [sweepCoefficientBase_pos m])
  linarith [sweepCoefficientBase_pos m, Nat.cast_nonneg (α := ℝ) m,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (show 0 ≤ 4 * Real.exp (1 / 4) by positivity),
    pow_nonneg (show 0 ≤ 2 * sweepCoefficientBase m by positivity [sweepCoefficientBase_pos m]) 3]

/-- Shrinking the comparison radius weakens the normalized remainder bound at order at least two. -/
theorem sq_mul_div_pow_antitone_radius {r R x : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hx : 0 ≤ x)
    {n : ℕ} (hn : 2 ≤ n) :
    R ^ 2 * (x / R) ^ n ≤ r ^ 2 * (x / r) ^ n := by
  have hR := hr.trans_le hrR
  have he (v : ℝ) (hv : 0 < v) : v ^ 2 * (x / v) ^ n = x ^ 2 * (x / v) ^ (n - 2) := by
    conv_lhs => rw [show n = 2 + (n - 2) by lia, pow_add]
    field_simp
  rw [he R hR, he r hr]
  gcongr

/-- On the full positive step interval, a small commutator growth scale alone controls
the infinite sweep. The radius and the common prefactor are fixed by the arity. -/
theorem norm_infiniteSweep_sub_sweepFullEvolution_le_of_growth (H : Fin m → A)
    (hH : ∀ i, star (H i) = -H i) {q : ℕ} (hq : 2 ≤ q)
    (hsmall : commutatorGrowth H ≤ sweepGrowthThreshold) {δ : ℝ}
    (hδ : 0 < δ) (hδr : δ ≤ sweepUniformRadius m / q) :
    let r := sweepUniformRadius m / q
    ‖(infiniteSweep H hH δ hδ : A) - sweepFullEvolution (List.ofFn H) q ((δ : ℂ) ^ 2)‖ ≤
      sweepUniformConstant m * pairCommutatorNormSum H * commutatorGrowth H *
        r ^ 2 / (2 * q + 1) * (δ / r) ^ (2 * q) := by
  obtain ⟨hr, hr₁, _⟩ := radius_conditions m hq (commutatorGrowth_nonneg H) hsmall
  rcases (commutatorGrowth_nonneg H).eq_or_lt with h | hJ
  · rw [infiniteSweep_eq_sweepFullEvolution_of_growth_zero H hH h.symm q hδ, ← h]
    simp
  let r := sweepUniformRadius m / q
  let b := sweepCellGrowthConstant m * pairCommutatorNormSum H * commutatorGrowth H
  have hb : 0 ≤ b := by
    dsimp [b]; positivity [cellGrowthConstant_pos m, pairCommutatorNormSum_nonneg H]
  have hh := norm_infiniteSweep_sub_sweepFullEvolution_le_of_cell_bound H hH q hδ
    (hδr.trans (hr₁.trans (by norm_num))) hr hb (fun i ↦ by
      let : @StarModule ℝ A _ _ (clockRealAlgebra (A := A)).toSMul := by
        rw [NormedAlgebra.ext_real (clockRealAlgebra (A := A)) sweepCellRealAlgebra]
        infer_instance
      have hh := growth_cell_le H hH hq hJ hsmall (i * δ) hδ hδr
      rw [NormedAlgebra.ext_real (clockRealAlgebra (A := A)) sweepCellRealAlgebra] at hh
      simpa only [sweepWidth, add_mul, one_mul] using hh)
  apply hh.trans
  calc
    _ = ((sweepWeight 0 + ∫ s in Ioi (0 : ℝ), sweepWeight s) * sweepCellGrowthConstant m) *
        pairCommutatorNormSum H * commutatorGrowth H * r ^ 2 / (2 * q + 1) *
        (δ / r) ^ (2 * q) := by dsimp only [b, r]; ring
    _ ≤ _ := by
      gcongr <;> first | exact le_max_right .. | exact pairCommutatorNormSum_nonneg H

omit [NormOneClass A] in
/-- The infinite circuit and the common squared-parameter evolution obey the same
bound under either smallness hypothesis, with the same radius and constant. -/
theorem norm_infiniteSweep_sub_sweepFullEvolution_le (H : Fin m → A)
    (hH : ∀ i, star (H i) = -H i) {q : ℕ} (hq : 2 ≤ q)
    (hsmall : generatorNormSum H ≤ q ∨ commutatorGrowth H ≤ sweepGrowthThreshold)
    {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ sweepUniformRadius m / q) :
    let r := sweepUniformRadius m / q
    ‖(infiniteSweep H hH δ hδ : A) - sweepFullEvolution (List.ofFn H) q ((δ : ℂ) ^ 2)‖ ≤
      sweepUniformConstant m * pairCommutatorNormSum H * commutatorGrowth H *
        r ^ 2 / (2 * q + 1) * (δ / r) ^ (2 * q) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim (infiniteSweep H hH δ hδ : A) (sweepFullEvolution _ _ _), sub_self,
      norm_zero]
    positivity [sweepUniformConstant_pos m, pairCommutatorNormSum_nonneg H,
      commutatorGrowth_nonneg H, sweepUniformRadius_pos m]
  rcases hsmall with hN | hJ
  · let r := sweepUniformRadius m / q
    let R := sweepComparisonRadius m / q
    have hq₀ : (0 : ℝ) < q := by exact_mod_cast (by lia : 0 < q)
    have hr : 0 < r := div_pos (sweepUniformRadius_pos m) hq₀
    have hrR : r ≤ R := div_le_div_of_nonneg_right (uniformRadius_le_normRadius _) hq₀.le
    have hh := norm_infiniteSweep_sub_sweepFullEvolution_le_of_norm H hH hq hN hδ (hδr.trans hrR)
    apply hh.trans
    have he (C v : ℝ) :
        C * pairCommutatorNormSum H * commutatorGrowth H * v ^ 2 / (2 * q + 1) *
          (δ / v) ^ (2 * q) =
        (C * pairCommutatorNormSum H * commutatorGrowth H / (2 * q + 1)) *
          (v ^ 2 * (δ / v) ^ (2 * q)) := by ring
    rw [he, he]
    apply mul_le_mul _ (sq_mul_div_pow_antitone_radius hr hrR hδ.le (by lia))
      (by positivity [hr.trans_le hrR])
    · positivity [sweepUniformConstant_pos m, pairCommutatorNormSum_nonneg H,
        commutatorGrowth_nonneg H]
    · gcongr <;> first | exact le_max_left .. | exact pairCommutatorNormSum_nonneg H
                       | exact commutatorGrowth_nonneg H
  · exact norm_infiniteSweep_sub_sweepFullEvolution_le_of_growth H hH hq hJ hδ hδr

omit [NormOneClass A] in
/-- Hamiltonian form of M5 with the paper's norm threshold and its alternative
intrinsic growth threshold. The error concerns this same infinite Strang circuit in both cases. -/
theorem norm_infiniteSweep_sub_sweepFullEvolution_le_hamiltonian (H : Fin m → A)
    (hH : ∀ i, star (H i) = H i) {q : ℕ} (hq : 2 ≤ q)
    (hsmall : generatorNormSum H ≤ (q : ℝ) ^ (2 / 3 : ℝ) ∨
      commutatorGrowth H ≤ sweepGrowthThreshold)
    {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ sweepUniformRadius m / q) :
    let r := sweepUniformRadius m / q
    ‖(infiniteSweep ((-Complex.I) • H) (star_neg_I_smul_of_selfAdjoint hH) δ hδ : A) -
      sweepFullEvolution (List.ofFn ((-Complex.I) • H)) q ((δ : ℂ) ^ 2)‖ ≤
      sweepUniformConstant m * pairCommutatorNormSum H * commutatorGrowth H *
        r ^ 2 / (2 * q + 1) * (δ / r) ^ (2 * q) := by
  have hh : generatorNormSum ((-Complex.I) • H) ≤ q ∨
      commutatorGrowth ((-Complex.I) • H) ≤ sweepGrowthThreshold := by
    rcases hsmall with h | h
    · left
      have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (by lia : 1 ≤ q)
      simpa [generatorNormSum, norm_smul] using h.trans
        (Real.rpow_le_rpow_of_exponent_le hq' (by norm_num : (2 / 3 : ℝ) ≤ 1))
    · right
      simpa only [commutatorGrowth_smul, norm_neg, Complex.norm_I, one_mul] using h
  simpa only [pairCommutatorNormSum_smul, commutatorGrowth_smul, norm_neg, Complex.norm_I,
    one_pow, one_mul] using norm_infiniteSweep_sub_sweepFullEvolution_le
      ((-Complex.I) • H) (star_neg_I_smul_of_selfAdjoint hH) hq hh hδ hδr

end TrotterError
