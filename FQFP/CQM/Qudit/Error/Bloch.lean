/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch9/Exercise9_6.lean: blochState_traceDistance becomes BlochBall.traceDistance_density
and Density.traceDistance_eq_bloch. Instead of the Pauli calculation in
AxQM/Concrete/BlochTraceDistance.lean (blochMatrix_sub, traceNorm_toEuclideanCLM_pauliDot),
we use opposite eigenvalues and FQFP's trace overlap formula.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.TraceDistance
public import FQFP.CQM.Qudit.State.BlochCoordinates
import FQFP.Analysis.InnerProductSpace.TraceNormBounds

/-! # Trace distance in the Bloch ball (Nielsen and Chuang, Eq. 9.20) -/

public section

namespace Qudit

private lemma traceNorm_sub_sq (ρ σ : Density Qubit) :
    LinearMap.traceNorm (ρ.op - σ.op) ^ 2 =
      2 * (LinearMap.trace ℂ Qubit.state ((ρ.op - σ.op) * (ρ.op - σ.op))).re := by
  have h := ρ.positive.isSymmetric.sub σ.positive.isSymmetric
  have ht : LinearMap.trace ℂ Qubit.state (ρ.op - σ.op) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (ρ.trace_one.trans σ.trace_one.symm)
  have pair (n : ℕ) (hn : n = 2) (f : Fin n → ℝ) (hf : ∑ i, f i = 0) :
      (∑ i, |f i|) ^ 2 = 2 * ∑ i, f i ^ 2 := by
    subst n
    simp only [Fin.sum_univ_two] at hf ⊢
    rw [eq_neg_of_add_eq_zero_left hf, abs_neg, ← two_mul, mul_pow, sq_abs]
    ring
  rw [h.traceNorm_eq_sum_abs_eigenvalues, h.re_trace_mul_self_eq_sum_sq]
  apply pair _ (finrank_std 2)
  simpa [ht] using (h.re_trace_eq_sum_eigenvalues rfl).symm

/-- Trace distance is half the Euclidean separation, including interior points. -/
theorem BlochBall.traceDistance_density (r s : BlochBall) :
    r.density.traceDistance s.density = ‖r.val - s.val‖ / 2 := by
  rw [Density.traceDistance]
  apply congrArg (· / 2)
  apply (sq_eq_sq₀ (LinearMap.traceNorm_nonneg _) (norm_nonneg _)).mp
  rw [traceNorm_sub_sq, LinearMap.trace_sub_mul_self, two_mul (LinearMap.trace _ _ _),
    Complex.sub_re, Complex.add_re, Complex.add_re]
  change 2 * (r.density.expectation r.density.op + s.density.expectation s.density.op -
    (s.density.expectation r.density.op + s.density.expectation r.density.op)) = _
  simp only [BlochBall.expectation_density, EuclideanSpace.real_norm_sq_eq, dotProduct,
    Fin.sum_univ_three, PiLp.sub_apply]
  ring

/-- Compute the trace distance between arbitrary qubit densities from their coordinates. -/
theorem Density.traceDistance_eq_bloch (ρ σ : Density Qubit) :
    ρ.traceDistance σ = ‖ρ.blochVector.val - σ.blochVector.val‖ / 2 := by
  simpa only [Density.density_blochVector] using
    BlochBall.traceDistance_density ρ.blochVector σ.blochVector

end Qudit
