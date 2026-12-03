/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Commutator.CountableEvolution
public import FQFP.Analysis.ODE.TimeOrderedParameter

/-!
# Logarithmic derivative of an evolution with cubic insertions

Uniform word-weight densities for the generator and its parameter derivative give
a bound linear in the pair commutator sum for the logarithmic derivative.
-/

@[expose] public noncomputable section

namespace TrotterError

open Finset MeasureTheory Set NormedSpace
attribute [local instance] parameterRealAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A]
  [CompleteSpace A] [NormOneClass A]

/-- On an interval of length `b`, a total generator budget of at most one half
controls every conjugated insertion in the parameter derivative. -/
theorem norm_smul_deriv_timeOrderedExp_mul_reverse_le {m : ℕ} (H : Fin m → A)
    {K : ℝ} (hK : IsCommutatorGrowthBound H K) (hK₀ : 0 < K)
    (G D : ℂ → ℝ → A) (hcG : Continuous G.uncurry) (hcD : Continuous D.uncurry)
    (hd : ∀ z t, HasDerivAt (fun v ↦ G v t) (D z t) z)
    (z : ℂ) {b L : ℝ} (hb : 0 ≤ b) (hL : 0 ≤ L) (hbL : b * L ≤ 1 / 2)
    {ι : Type*} [Countable ι] (w : ι → CommutatorWord (Fin m)) (hw : ∀ i, 3 ≤ (w i).degree)
    (γ x : ι → ℝ → ℂ) (hcγ : ∀ i, Continuous (γ i))
    (hγ : ∀ t, HasSum (fun i ↦ γ i t • (w i).eval H) (G z t))
    (hx : ∀ t, HasSum (fun i ↦ x i t • (w i).eval H) (z • D z t))
    (hW : ∀ t ∈ Icc 0 b, ∀ I : Finset ι, ∑ i ∈ I, ‖γ i t‖ * (w i).growthWeight K 1 ≤ L)
    (hV : ∀ t ∈ Icc 0 b, ∀ I : Finset ι, ∑ i ∈ I, ‖x i t‖ * (w i).growthWeight K 1 ≤ L) :
    ‖z • (deriv (fun v ↦ timeOrderedExp (G v) 0 b) z * timeOrderedExp (G z) b 0)‖ ≤
      pairCommutatorNormSum H / (6 * K ^ 2) * L * b := by
  let U := timeOrderedExp (G z)
  have hc : Continuous (G z) := hcG.comp (continuous_const.prodMk continuous_id)
  have hd' : Continuous (D z) := hcD.comp (continuous_const.prodMk continuous_id)
  have he := deriv_timeOrderedExp_mul_reverse G D hcG hcD hd 0 b z (fun _ ↦ 0) (D z) hd'
    (fun t ↦ by simpa using (hasDerivAt_const t (0 : A))) rfl (by simp)
  rw [he, zero_add, ← intervalIntegral.integral_smul]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ z • (U t b * D z t * U b t)) (a := 0) (b := b)
    (C := pairCommutatorNormSum H / (6 * K ^ 2) * L) (fun t ht ↦ by
      have ht' : t ∈ Icc 0 b := Ioc_subset_Icc_self (by simpa [uIoc_of_le hb] using ht)
      have hi : (∫ _ : ℝ in t..b, L) ≤ 1 / 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (sub_le_self _ ht'.1) hL).trans hbL
      have hh := norm_timeOrderedExp_conj_cubic_le_of_hasSum H hK hK₀ w hw γ hcγ (G z) hc hγ
        ht'.2 (fun _ ↦ L) intervalIntegrable_const
        (fun s hs ↦ hW s ⟨ht'.1.trans hs.1, hs.2⟩) (hi.trans_lt (by norm_num)) w hw
        (fun i ↦ x i t) (hx t) (hV t ht')
      rw [NormedAlgebra.ext_real (NormedAlgebra.complexToReal (A := A)) parameterRealAlgebra] at hh
      rw [← smul_mul_assoc, ← mul_smul_comm]
      apply hh.trans
      apply mul_le_mul_of_nonneg_right _ hL
      apply div_le_div_of_nonneg_left (pairCommutatorNormSum_nonneg H) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg K)])
  simpa only [U, sub_zero, abs_of_nonneg hb, mul_comm b] using hi

end TrotterError
