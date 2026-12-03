/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.ODE.TimeOrderedExp
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Holomorphic families of time-ordered evolutions on a half-line

For a finite sum of integrable time profiles with entire scalar parameters,
each Dyson term separates into finitely many parameter and time factors.
The integrated norm majorant gives normal convergence of their limiting series.
-/

@[expose] public noncomputable section

namespace TrotterError

open Filter MeasureTheory Set
open scoped Topology

universe u

variable {ι : Type u} [Fintype ι] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [CompleteSpace A]

/-- Real scalars for integrating the complex generator along the auxiliary clock. -/
local instance evolutionRealAlgebra : NormedAlgebra ℝ A := .restrictScalars ℝ ℂ A

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private theorem abs_integral_norm_le_total {f : ℝ → A} (hf : IntegrableOn f (Ioi 0))
    {t : ℝ} (ht : 0 ≤ t) :
    |∫ s in (0 : ℝ)..t, ‖f s‖| ≤ ∫ s in Ioi (0 : ℝ), ‖f s‖ := by
  rw [intervalIntegral.integral_of_le ht, abs_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
  exact setIntegral_mono_set hf.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    Ioc_subset_Ioi_self.eventuallySubset

private theorem dyson_separated (p : ι → ℂ → ℂ) (B : ι → ℝ → A)
    (hp : ∀ i, Differentiable ℂ (p i)) (hc : ∀ i, Continuous (B i))
    (hi : ∀ i, IntegrableOn (B i) (Ioi 0)) (n : ℕ) :
    ∃ (κ : Type u) (_ : Fintype κ) (a : κ → ℂ → ℂ) (b : κ → ℝ → A) (l : κ → A),
      (∀ j, Differentiable ℂ (a j)) ∧ (∀ j, Continuous (b j)) ∧
      (∀ j, ∃ M : ℝ, ∀ t ≥ 0, ‖b j t‖ ≤ M) ∧ (∀ j, Tendsto (b j) atTop (𝓝 (l j))) ∧
      ∀ z t, dysonTerm (fun s ↦ ∑ i, p i z • B i s) 0 n t = ∑ j, a j z • b j t := by
  classical
  induction n with
  | zero =>
    exact ⟨PUnit, inferInstance, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ 1,
      fun _ ↦ differentiable_const _, fun _ ↦ continuous_const, fun _ ↦ ⟨_, fun _ _ ↦ le_rfl⟩,
      fun _ ↦ tendsto_const_nhds, by simp [dysonTerm]⟩
  | succ n ih =>
    obtain ⟨κ, _, a, b, l, ha, hb, hM, _, he⟩ := ih
    let V (j : ι × κ) (s : ℝ) := B j.1 s * b j.2 s
    have hV j : Continuous (V j) := (hc _).mul (hb _)
    have hI (j : ι × κ) : IntegrableOn (V j) (Ioi 0) := by
      obtain ⟨M, hM⟩ := hM j.2
      apply ((hi j.1).norm.mul_const M).mono' (hV j).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hM s hs.le) (norm_nonneg _))
    refine ⟨ι × κ, inferInstance, fun j z ↦ p j.1 z * a j.2 z,
      fun j t ↦ ∫ s in (0 : ℝ)..t, V j s, fun j ↦ ∫ s in Ioi (0 : ℝ), V j s,
      fun j ↦ (hp _).mul (ha _),
      fun j ↦ (intervalIntegral.differentiable_integral_of_continuous (hV j)).continuous,
      fun j ↦ ⟨_, fun t ht ↦ (intervalIntegral.norm_integral_le_abs_integral_norm).trans
        (abs_integral_norm_le_total (hI j) ht)⟩,
      fun j ↦ intervalIntegral_tendsto_integral_Ioi 0 (hI j) tendsto_id, ?_⟩
    intro z t
    rw [dysonTerm]
    simp_rw [he, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [Fintype.sum_prod_type]
    have hcont (i : ι) (j : κ) : Continuous (fun t ↦ (p i z * a j z) • (B i t * b j t)) :=
      (hV (i, j)).const_smul _
    rw [intervalIntegral.integral_finsetSum (fun i _ ↦
      (continuous_finsetSum _ (fun j _ ↦ hcont i j)).intervalIntegrable _ _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finsetSum (fun j _ ↦ (hcont i j).intervalIntegrable _ _)]
    simp [V, intervalIntegral.integral_smul]

/-- At each complex parameter the finite-time evolutions converge. Their common
limit is entire in the parameter for any finite family of integrable profiles. -/
theorem exists_differentiable_tendsto_timeOrderedExp (p : ι → ℂ → ℂ) (B : ι → ℝ → A)
    (hp : ∀ i, Differentiable ℂ (p i)) (hc : ∀ i, Continuous (B i))
    (hi : ∀ i, IntegrableOn (B i) (Ioi 0)) :
    ∃ F : ℂ → A, Differentiable ℂ F ∧ ∀ z,
      Tendsto (timeOrderedExp (fun s ↦ ∑ i, p i z • B i s) 0) atTop (𝓝 (F z)) := by
  classical
  let G (z : ℂ) (s : ℝ) := ∑ i, p i z • B i s
  have hG z : Continuous (G z) := continuous_finsetSum _ fun i _ ↦ (hc i).const_smul _
  have hterm (n : ℕ) : ∃ f : ℂ → A, Differentiable ℂ f ∧ ∀ z,
      Tendsto (dysonTerm (G z) 0 n) atTop (𝓝 (f z)) := by
    obtain ⟨κ, _, a, b, l, ha, _, _, hl, he⟩ := dyson_separated p B hp hc hi n
    refine ⟨fun z ↦ ∑ j, a j z • l j, Differentiable.fun_sum (fun j _ ↦ (ha j).smul_const _), ?_⟩
    intro z
    change Tendsto (fun t ↦ dysonTerm _ _ _ t) _ _
    simpa only [G, he] using
      (tendsto_finsetSum Finset.univ fun j _ ↦ (hl j).const_smul (a j z))
  choose f hf ht using hterm
  let total (z : ℂ) := ∑ i, ‖p i z‖ * ∫ s in Ioi (0 : ℝ), ‖B i s‖
  have htotal : Continuous total := by
    exact continuous_finsetSum _ fun i _ ↦ (hp i).continuous.norm.mul continuous_const
  have hbound (z : ℂ) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
      ‖dysonTerm (G z) 0 n t‖ ≤ ‖(1 : A)‖ * total z ^ n / n.factorial := by
    apply (norm_dysonTerm_le_abs _ (hG z) ..).trans
    gcongr
    rw [intervalIntegral.integral_of_le ht, abs_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
    calc
      _ ≤ ∫ s in Ioc (0 : ℝ) t, ∑ i, ‖p i z‖ * ‖B i s‖ := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc ?_
        · exact (hG z).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        · exact ((continuous_finsetSum _ (fun i _ ↦ (hc i).norm.const_mul _)).integrableOn_Icc
            ).mono_set Ioc_subset_Icc_self
        · intro s _
          simpa only [norm_smul] using norm_sum_le (Finset.univ) (fun i ↦ p i z • B i s)
      _ ≤ total z := by
        rw [integral_finsetSum _ (fun i _ ↦ ((hi i).mono_set Ioc_subset_Ioi_self).norm.const_mul _)]
        apply Finset.sum_le_sum
        intro i _
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (hi i).norm
          (ae_of_all _ fun _ ↦ norm_nonneg _) Ioc_subset_Ioi_self.eventuallySubset) (norm_nonneg _)
  have hs (M : ℝ) : Summable (fun n : ℕ ↦ ‖(1 : A)‖ * M ^ n / n.factorial) := by
    simpa [mul_div_assoc'] using (Real.summable_pow_div_factorial M).mul_left ‖(1 : A)‖
  refine ⟨fun z ↦ ∑' n, f n z, ?_, fun z ↦ tendsto_tsum_of_dominated_convergence
    (hs (total z)) (fun n ↦ ht n z) ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hbound z t ht)⟩
  intro z
  let U := {w | total w < total z + 1}
  have hU : IsOpen U := isOpen_lt htotal continuous_const
  apply (Complex.differentiableOn_tsum_of_summable_norm (hs (total z + 1))
    (fun n ↦ (hf n).differentiableOn) hU ?_).differentiableAt (hU.mem_nhds (by simp [U]))
  intro n w hw
  apply (le_of_tendsto (ht n w).norm ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
    hbound w t ht n)).trans
  have hnonneg : 0 ≤ total w := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)
  gcongr
  exact le_of_lt hw

end TrotterError
