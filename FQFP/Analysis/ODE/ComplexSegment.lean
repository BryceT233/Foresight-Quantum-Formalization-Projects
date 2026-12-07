/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.ODE.TimeOrderedExp
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Time-ordered evolution along a variable complex segment

An entire clock field is pulled back along the straight segment from a fixed clock
to a moving endpoint. For a finite separated family the Dyson terms have entire
clock primitives. This also accounts for the dependence on the moving endpoint.
-/

@[expose] public noncomputable section

namespace TrotterError

open Set Metric Finset
open scoped Topology

universe u

/-- The straight segment from `s` to `s + z` is continuous in its real parameter. -/
theorem continuous_complexSegment (s z : ℂ) : Continuous (fun t : ℝ ↦ s + t * z) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-- Every point on the straight segment stays within the displacement norm of its start. -/
theorem norm_complexSegment_sub_start_le (s z : ℂ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖s + t * z - s‖ ≤ ‖z‖ := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- Restriction to real scalars along a parametrized complex segment. -/
local instance segmentRealAlgebra : NormedAlgebra ℝ A := .restrictScalars ℝ ℂ A

/-- Pull a clock generator back to the unit interval along a complex displacement. -/
def segmentGenerator (G : ℂ → ℂ → A) (s z : ℂ) (t : ℝ) : A := z • G z (s + t * z)

/-- Pulling a continuous clock generator back along a fixed complex segment is continuous. -/
theorem continuous_segmentGenerator {G : ℂ → ℂ → A} {z : ℂ}
    (hG : Continuous (G z)) (s : ℂ) : Continuous (segmentGenerator G s z) :=
  (hG.comp (continuous_complexSegment s z)).const_smul z

variable {ι : Type u} [Fintype ι] [CompleteSpace A]

private theorem dyson_segment_separated (p : ι → ℂ → ℂ) (B : ι → ℂ → A)
    (hp : ∀ i, Differentiable ℂ (p i)) (hB : ∀ i, Differentiable ℂ (B i)) (s : ℂ) (n : ℕ) :
    ∃ (κ : Type u) (_ : Fintype κ) (a : κ → ℂ → ℂ) (b : κ → ℂ → A),
      (∀ j, Differentiable ℂ (a j)) ∧ (∀ j, Differentiable ℂ (b j)) ∧
      ∀ z t, dysonTerm (segmentGenerator (fun z u ↦ ∑ i, p i z • B i u) s z) 0 n t =
        ∑ j, a j z • b j (s + t * z) := by
  classical
  induction n with
  | zero =>
    exact ⟨PUnit, inferInstance, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ differentiable_const _,
      fun _ ↦ differentiable_const _, by simp [dysonTerm]⟩
  | succ n ih =>
    obtain ⟨κ, _, a, b, ha, hb, he⟩ := ih
    let V (j : ι × κ) (u : ℂ) := B j.1 u * b j.2 u
    have hV j : Differentiable ℂ (V j) := (hB _).mul (hb _)
    choose L h₀ hL using fun j ↦ (hV j).isExactOn_univ.with_val_at s 0
    refine ⟨ι × κ, inferInstance, fun j z ↦ p j.1 z * a j.2 z, L,
      fun j ↦ (hp _).mul (ha _), fun j z ↦ (hL j z trivial).differentiableAt, ?_⟩
    intro z t
    let u (t : ℝ) : ℂ := s + t * z
    have hc : Continuous u := continuous_complexSegment s z
    have hprim (j : ι × κ) :
        (∫ v in (0 : ℝ)..t, z • V j (u v)) = L j (u t) := by
      have hd (x : ℝ) : HasDerivAt (fun v ↦ L j (u v)) (z • V j (u x)) x := by
        have hu : HasDerivAt (fun v : ℂ ↦ s + v * z) z (x : ℂ) := by
          simpa using (((hasDerivAt_id (x : ℂ)).mul_const z).const_add s)
        have hh : HasDerivAt (fun v : ℂ ↦ L j (s + v * z)) (z • V j (u x)) (x : ℂ) :=
          (hL j (u x) trivial).scomp (x : ℂ) hu
        simpa [u, Function.comp_def] using!
          (hh.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        (((hV j).continuous.comp hc).const_smul z |>.intervalIntegrable _ _)]
      simp [u, h₀]
    let c (i : ι) (j : κ) := p i z * a j z
    have hc' i j : Continuous (fun v ↦ c i j • (z • V (i, j) (u v))) :=
      (((hV _).continuous.comp hc).const_smul _).const_smul _
    rw [dysonTerm]
    simp_rw [he, segmentGenerator, smul_sum, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm]
    rw [Fintype.sum_prod_type]
    have hsc (i : ι) (j : κ) (v : ℝ) :
        z • p i z • a j z • V (i, j) (u v) = c i j • z • V (i, j) (u v) := by
      rw [smul_comm z, smul_comm z, smul_smul (p i z)]
    change (∫ v in (0 : ℝ)..t, ∑ i, ∑ j, z • p i z • a j z • V (i,j) (u v)) = _
    simp_rw [hsc]
    rw [intervalIntegral.integral_finsetSum (fun i _ ↦
      (continuous_finsetSum _ (fun j _ ↦ hc' i j)).intervalIntegrable _ _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finsetSum (fun j _ ↦ (hc' i j).intervalIntegrable _ _)]
    apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_smul, hprim]

/-- Holomorphic dependence on the step of a time-ordered exponential along a moving
complex segment, with entire separated scalar and clock factors. -/
theorem differentiable_timeOrderedExp_segment (p : ι → ℂ → ℂ) (B : ι → ℂ → A)
    (hp : ∀ i, Differentiable ℂ (p i)) (hB : ∀ i, Differentiable ℂ (B i)) (s : ℂ) :
    Differentiable ℂ (fun z ↦ timeOrderedExp
      (segmentGenerator (fun z u ↦ ∑ i, p i z • B i u) s z) 0 1) := by
  let G := segmentGenerator (fun z u ↦ ∑ i, p i z • B i u) s
  have hc : Continuous (Function.uncurry G) := by
    change Continuous (fun x : ℂ × ℝ ↦ x.1 • ∑ i, p i x.1 • B i (s + x.2 * x.1))
    exact continuous_fst.smul (continuous_finsetSum _ fun i _ ↦
      ((hp i).continuous.comp continuous_fst).smul ((hB i).continuous.comp
        (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul
          continuous_fst))))
  have hD (n : ℕ) : Differentiable ℂ (fun z ↦ dysonTerm (G z) 0 n 1) := by
    obtain ⟨κ, _, a, b, ha, hb, he⟩ := dyson_segment_separated p B hp hB s n
    unfold G
    simp_rw [he]
    exact Differentiable.fun_sum fun j _ ↦ (ha j).smul ((hb j).comp (by fun_prop))
  intro z
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z 1).prod isCompact_Icc).bddAbove_image
    hc.norm.continuousOn
  have hs : Summable (fun n : ℕ ↦ ‖(1 : A)‖ * M ^ n / n.factorial) := by
    simpa [mul_div_assoc'] using (Real.summable_pow_div_factorial M).mul_left ‖(1 : A)‖
  apply (Complex.differentiableOn_tsum_of_summable_norm hs (fun n ↦ (hD n).differentiableOn)
    (isOpen_ball (x := z) (ε := 1)) ?_).differentiableAt (ball_mem_nhds z one_pos)
  intro n w hw
  have hgc : Continuous (G w) := hc.comp (continuous_const.prodMk continuous_id)
  apply (norm_dysonTerm_le_abs _ hgc ..).trans
  gcongr
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ ‖G w t‖) (C := M) (a := 0) (b := 1) (fun t ht ↦ by
      rw [norm_norm]
      apply hM
      exact ⟨(w, t), ⟨ball_subset_closedBall hw, by simpa using uIoc_subset_uIcc ht⟩, rfl⟩)
  simpa [Real.norm_eq_abs] using hh

end TrotterError
