/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch9/Theorem9_3.lean: State.traceDistance_mix_le and
State.traceDistance_mix_jointly_convex become Density.traceDistance_mixture_le
and Density.traceDistance_mixture_le_sum. We split each summand separately so
that traceDistance_mixture_le_sum_min_mul charges only the common mass at each label.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.TraceDistance

/-!
# Strong convexity of trace distance

For two finite mixtures, the unmatched probability contributes at most the total variation
of the weights. At each label only the smaller weight multiplies the component distance.
This refines Nielsen and Chuang, Theorem 9.3, Eq. (9.46), and allows zero weights.
-/

public section

namespace Qudit.Density

variable {H : Qudit} {ι : Type*} [Fintype ι]

private lemma traceNorm_smul_sub_smul_le {p : ℝ} (hp : 0 ≤ p) (q : ℝ) (ρ σ : Density H) :
    LinearMap.traceNorm ((p : ℂ) • ρ.op - (q : ℂ) • σ.op) ≤
      |p - q| + p * LinearMap.traceNorm (ρ.op - σ.op) := by
  refine (LinearMap.traceNorm_sub_triangle _ ((p : ℂ) • σ.op) _).trans_eq ?_
  rw [← smul_sub, ← sub_smul, ← Complex.ofReal_sub, LinearMap.traceNorm_smul,
    LinearMap.traceNorm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp,
    Real.norm_eq_abs, traceNorm_op, mul_one, add_comm]

/-- Strong convexity with the common mass of each pair of labels. -/
theorem traceDistance_mixture_le_sum_min_mul (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1) (ρ σ : ι → Density H) :
    (mixture p hp hps ρ).traceDistance (mixture q hq hqs σ) ≤
      (∑ i, |p i - q i|) / 2 + ∑ i, min (p i) (q i) * (ρ i).traceDistance (σ i) := by
  simp only [traceDistance, op_mixture, ← Finset.sum_sub_distrib, ← mul_div_assoc,
    ← Finset.sum_div, ← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine (LinearMap.traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rcases le_total (p i) (q i) with h | h
  · rw [min_eq_left h]
    exact traceNorm_smul_sub_smul_le (hp i) _ _ _
  · rw [min_eq_right h, abs_sub_comm, ← LinearMap.traceNorm_neg, neg_sub,
      ← LinearMap.traceNorm_neg ((ρ i).op - (σ i).op), neg_sub]
    exact traceNorm_smul_sub_smul_le (hq i) _ _ _

/-- Nielsen and Chuang, Eq. (9.46), with the first mixture's weights. -/
theorem traceDistance_mixture_le (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1) (ρ σ : ι → Density H) :
    (mixture p hp hps ρ).traceDistance (mixture q hq hqs σ) ≤
      (∑ i, |p i - q i|) / 2 + ∑ i, p i * (ρ i).traceDistance (σ i) :=
  (traceDistance_mixture_le_sum_min_mul p q hp hq hps hqs ρ σ).trans <|
    add_le_add le_rfl <| Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (min_le_left _ _) (traceDistance_nonneg (ρ i) (σ i))

/-- Joint convexity for any finite mixture, Nielsen and Chuang, Eq. (9.50). -/
theorem traceDistance_mixture_le_sum (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hps : ∑ i, p i = 1) (ρ σ : ι → Density H) :
    (mixture p hp hps ρ).traceDistance (mixture p hp hps σ) ≤
      ∑ i, p i * (ρ i).traceDistance (σ i) := by
  simpa only [sub_self, abs_zero, Finset.sum_const_zero, zero_div, zero_add] using
    traceDistance_mixture_le p p hp hp hps hps ρ σ

end Qudit.Density
