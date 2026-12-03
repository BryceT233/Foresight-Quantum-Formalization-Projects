/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Polygon.Analytic
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.ComplexCell
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.AbsMax

/-!
# A uniform disk estimate for the alternating polygon

Reflecting the adjoint across the real axis extends the inverse of each real
unitary factor holomorphically to complex steps. A zero of order `2*q` absorbs
the cost of multiplying all factors when the step disk is shrunk by three.
-/

@[expose] public noncomputable section

namespace FQFP

open Asymptotics Filter Metric
open scoped Topology ComplexConjugate

variable {A : Type*} [NormedRing A]

/-- Along real steps the squared-argument polygon error vanishes to order at least `2*q`. -/
theorem isBigO_polygonMap_sq_sub_one [NormedAlgebra ℂ A] [CompleteSpace A] {F : ℂ → A}
    (hF : AnalyticAt ℂ F 0) (h₀ : F 0 = 1) {q : ℕ} (hq : 2 ≤ q) :
    (fun t : ℝ ↦ polygonMap q F ((t : ℂ) ^ 2) - 1) =O[𝓝 0] (fun t : ℝ ↦ t ^ (2 * q)) := by
  obtain ⟨r, C, hr, _, _, _, _, hnear⟩ :=
    analyticOnNhd_polygonMap_norm_sub_one_le hq hF h₀ (ρ := 1) zero_lt_one
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).pow 2)
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [ht.eventually (Metric.closedBall_mem_nhds _ (half_pos hr))] with t ht'
  simpa only [norm_pow, Complex.norm_real, pow_mul] using hnear _ ht'

private theorem norm_prod_sub_one_le [NormOneClass A] (l : List A) {b : ℝ} (hb : 0 ≤ b)
    (hb₁ : b ≤ 1) (h : ∀ a ∈ l, ‖a - 1‖ ≤ b) : ‖l.prod - 1‖ ≤ 3 ^ l.length * b := by
  induction l with
  | nil => simpa using hb
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have ha' : ‖a‖ ≤ 2 := by
      have hh := norm_add_le (a - 1) 1
      rw [sub_add_cancel, norm_one] at hh
      linarith
    have ht := ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
    simp only [List.prod_cons, List.length_cons]
    calc
      _ ≤ ‖a * l.prod - a‖ + ‖a - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ a _
      _ ≤ 2 * (3 ^ l.length * b) + b := by
        rw [← mul_sub_one]
        exact add_le_add ((norm_mul_le ..).trans
          (mul_le_mul ha' ht (norm_nonneg _) (by norm_num))) ha
      _ ≤ _ := by
        rw [pow_succ]
        linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := l.length)
          (by norm_num : (1 : ℝ) ≤ 3)) hb]

variable [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A] [CStarRing A] [StarModule ℂ A]

/-- A bound for the relative factor on the disk of radius `R` gives a bound for the
whole polygon on the disk of radius `R/3`, uniform in the number of vertices. -/
theorem norm_polygonMap_sq_sub_one_le [NormOneClass A] {F : ℂ → A} (hF : Differentiable ℂ F)
    (h₀ : F 0 = 1) (hu : ∀ t : ℝ, F ((t : ℂ) ^ 2) ∈ unitary A) {q : ℕ} (hq : 2 ≤ q)
    {R b : ℝ} (hR : 0 < R) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hbd : ∀ z : ℂ, ‖z‖ ≤ R → ‖F (z ^ 2) - 1‖ ≤ b) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδR : δ ≤ R / 3) :
    ‖polygonMap q F ((δ : ℂ) ^ 2) - 1‖ ≤ b * (δ / (R / 3)) ^ (2 * q) := by
  let c (j : ℕ) := Real.sin (Real.pi * (j + 1 : ℕ) / (2 * q))
  let v (j : ℕ) (z : ℂ) := F (((c j : ℂ) * z) ^ 2)
  let a (j : ℕ) := if (j + 1) % 2 = 0 then star ∘ v j ∘ conj else v j
  let l := List.range (2 * q - 1)
  let P (z : ℂ) := (l.map fun j ↦ a j z).prod - 1
  have hd j : Differentiable ℂ (v j) :=
    hF.comp (((differentiable_const _).mul differentiable_id).pow 2)
  have ha j : Differentiable ℂ (a j) := by
    dsimp only [a]
    split
    · exact fun z ↦ differentiableAt_star_conj_iff.mpr (hd j (conj z))
    · exact hd j
  have hP : Differentiable ℂ P := by
    change Differentiable ℂ (fun z ↦ (l.map fun j ↦ a j z).prod - 1)
    apply Differentiable.sub_const
    induction l with
    | nil => exact differentiable_const _
    | cons j l ih => exact (ha j).mul ih
  have he (t : ℝ) : P t = polygonMap q F ((t : ℂ) ^ 2) - 1 := by
    apply congrArg (· - 1)
    apply congrArg List.prod
    apply List.map_congr_left
    intro j _
    have hv : v j t ∈ unitary A := by simpa [v, Complex.ofReal_mul] using hu (c j * t)
    have hnode : ((polygonNode q (j + 1) : ℝ) : ℂ) * (t : ℂ) ^ 2 =
        ((c j : ℂ) * t) ^ 2 := by simp [c, polygonNode, mul_pow]
    simp only [hnode, a, apply_ite, v]
    split
    · simp only [Function.comp_apply, Complex.conj_ofReal]
      exact (Ring.inverse_unit (Unitary.toUnits (⟨_, hv⟩ : unitary A))).symm
    · rfl
  have hO : (fun t : ℝ ↦ P t) =O[𝓝 0] (fun t : ℝ ↦ t ^ (2 * q)) := by
    simp_rw [he]
    exact isBigO_polygonMap_sq_sub_one (hF.analyticAt _) h₀ hq
  obtain ⟨g, hg, hPg⟩ := TrotterError.exists_differentiable_factor_of_isBigO_real hP _ hO
  have hvertex j (z : ℂ) (hz : ‖z‖ = R) : ‖a j z - 1‖ ≤ b := by
    have hv (w : ℂ) (hw : ‖w‖ = R) : ‖v j w - 1‖ ≤ b := by
      apply hbd
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hw]
      exact mul_le_of_le_one_left hR.le (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
    dsimp only [a]
    split
    · change ‖star (v j (conj z)) - 1‖ ≤ b
      rw [← star_one (R := A), ← star_sub, norm_star]
      exact hv _ (by simpa using hz)
    · exact hv _ hz
  have hs z (hz : z ∈ sphere (0 : ℂ) R) : ‖g z‖ ≤ 3 ^ (2 * q) * b / R ^ (2 * q) := by
    have hz' : ‖z‖ = R := by simpa [mem_sphere] using hz
    have hp : ‖P z‖ ≤ 3 ^ (2 * q) * b := by
      apply (norm_prod_sub_one_le (l.map fun j ↦ a j z) hb hb₁ ?_).trans
      · simp only [List.length_map, l, List.length_range]
        gcongr <;> norm_num
      · intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        exact hvertex j z hz'
    rw [hPg, norm_smul, norm_pow, hz'] at hp
    exact (le_div_iff₀ (by positivity)).mpr (by linarith only [hp])
  have hgδ : ‖g δ‖ ≤ 3 ^ (2 * q) * b / R ^ (2 * q) := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg.diffContOnCl
      (fun z hz ↦ hs z (frontier_ball_subset_sphere hz)) (subset_closure ?_)
    simpa [mem_ball, Real.norm_of_nonneg hδ] using (show δ < R by linarith)
  rw [← he, hPg, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ]
  apply (mul_le_mul_of_nonneg_left hgδ (pow_nonneg hδ _)).trans_eq
  rw [div_div_eq_mul_div, div_pow, mul_pow]
  ring

end FQFP
