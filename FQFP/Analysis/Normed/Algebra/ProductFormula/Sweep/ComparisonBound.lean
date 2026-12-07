/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.FullEvolution
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Finite
public import Mathlib.Analysis.SumIntegralComparisons

/-!
# Summing comparison errors along the sweep grid

Later cells multiply on the left in both finite products. A left Riemann sum for the
decreasing clock envelope costs at most one sample plus the full positive-time integral.
-/

@[expose] public noncomputable section

namespace TrotterError

open Filter MeasureTheory Set Finset
open scoped Topology

/-- The first grid sample plus the rescaled integral bounds the clock envelope sum
on any positive mesh. -/
theorem sum_sweepWeight_grid_le_add_integral_div {δ : ℝ} (hδ : 0 < δ) (r : ℕ) :
    (∑ i ∈ range r, sweepWeight (i * δ)) ≤
      sweepWeight 0 + (∫ s in Ioi (0 : ℝ), sweepWeight s) / δ := by
  cases r with
  | zero =>
    have hI : 0 ≤ ∫ s in Ioi (0 : ℝ), sweepWeight s := integral_nonneg sweepWeight_nonneg
    simpa using add_nonneg (sweepWeight_nonneg 0) (div_nonneg hI hδ.le)
  | succ r =>
    have ha := antitone_sweepWeight.comp_monotone (monotone_mul_right_of_nonneg hδ.le)
    have hs := (ha.antitoneOn (s := Icc 0 (0 + (r : ℝ)))).sum_le_integral
      (x₀ := 0) (a := r)
    simp only [Function.comp_apply, zero_add, intervalIntegral.integral_comp_mul_right _ hδ.ne',
      zero_mul, smul_eq_mul] at hs
    have hR : 0 ≤ (r : ℝ) * δ := by positivity
    rw [intervalIntegral.integral_of_le hR] at hs
    have hb := setIntegral_mono_set integrableOn_sweepWeight (ae_of_all _ sweepWeight_nonneg)
      (show Ioc (0 : ℝ) ((r : ℝ) * δ) ⊆ Ioi 0 from Ioc_subset_Ioi_self).eventuallySubset
    rw [sum_range_succ', Nat.cast_zero, zero_mul, add_comm (sweepWeight 0), div_eq_inv_mul]
    exact add_le_add (hs.trans (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hδ.le))) le_rfl

/-- Uniform left Riemann sum bound for the clock envelope on meshes of width at most one. -/
theorem sum_sweepWeight_grid_le {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (r : ℕ) :
    (∑ i ∈ range r, sweepWeight (i * δ)) ≤
      (sweepWeight 0 + ∫ s in Ioi (0 : ℝ), sweepWeight s) / δ := by
  refine (sum_sweepWeight_grid_le_add_integral_div hδ r).trans ?_
  rw [add_div]
  exact add_le_add ((le_div_iff₀ hδ).mpr
    (mul_le_of_le_one_right (sweepWeight_nonneg 0) hδ₁)) le_rfl

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
attribute [local instance] sweepCellRealAlgebra
variable [StarRing A] [CStarRing A] [StarModule ℂ A] [StarModule ℝ A] {m : ℕ}

/-- A uniform one-cell estimate with the integrable clock envelope gives a full-sweep
estimate. The reciprocal order survives passage to the two infinite products. -/
theorem norm_infiniteSweep_sub_sweepFullEvolution_le_of_cell_bound (X : Fin m → A)
    (hX : ∀ i, star (X i) = -X i) (q : ℕ) {δ ρ B : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hcell : ∀ i : ℕ, ‖suzuki2 X (sweepWidth δ i) -
      sweepComparisonCell (List.ofFn X) q (i * δ) δ‖ ≤
      B * ρ ^ 3 / (2 * q + 1) * (δ / ρ) ^ (2 * q + 1) * sweepWeight (i * δ)) :
    ‖(infiniteSweep X hX δ hδ : A) - sweepFullEvolution (List.ofFn X) q ((δ : ℂ) ^ 2)‖ ≤
      (sweepWeight 0 + ∫ s in Ioi (0 : ℝ), sweepWeight s) *
        B * ρ ^ 2 / (2 * q + 1) * (δ / ρ) ^ (2 * q) := by
  let H := List.ofFn X
  have hk : ∀ x ∈ H, star x = -x := by simpa [H, List.mem_ofFn] using hX
  let G (t : ℝ) := sweepComparisonGenerator H q t δ
  have hc : Continuous G :=
    (differentiable_sweepComparisonGenerator H q δ).continuous.comp Complex.continuous_ofReal
  let U (s t : ℝ) : unitary A := ⟨timeOrderedExp G s t,
    timeOrderedExp_mem_unitary_of_skewAdjoint G hc
      (fun t ↦ star_sweepComparisonGenerator_real H hk q t δ) s t⟩
  let b := B * ρ ^ 3 / (2 * q + 1) * (δ / ρ) ^ (2 * q + 1)
  have he (r : ℕ) : ‖(sweepPrefix X hX δ r : A) - (U 0 (r * δ) : A)‖ ≤
      b * ∑ i ∈ range r, sweepWeight (i * δ) := by
    induction r with
    | zero => simp [sweepPrefix, U, timeOrderedExp_initial]
    | succ r ih =>
      have ht : ((r + 1 : ℕ) : ℝ) * δ = r * δ + δ := by push_cast; ring
      have hmul : U 0 (r * δ + δ) = U (r * δ) (r * δ + δ) * U 0 (r * δ) :=
        Subtype.ext (timeOrderedExp_mul G hc ..)
      rw [sweepPrefix, ht, hmul, sum_range_succ, mul_add]
      exact (unitary_mul_error ..).trans ((add_le_add (hcell r) ih).trans_eq (add_comm ..))
  have hlim := (tendsto_sweepFullEvolution H q (δ : ℂ)).comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  apply le_of_tendsto ((tendsto_sweepPrefix X hX hδ).sub hlim).norm
  apply Eventually.of_forall
  intro r
  apply (he r).trans
  apply (mul_le_mul_of_nonneg_left (sum_sweepWeight_grid_le hδ hδ₁ r)
    (show 0 ≤ b by dsimp [b]; positivity)).trans_eq
  dsimp only [b]
  rw [pow_succ (δ / ρ) (2 * q)]
  generalize (δ / ρ) ^ (2 * q) = D
  field_simp

end TrotterError
