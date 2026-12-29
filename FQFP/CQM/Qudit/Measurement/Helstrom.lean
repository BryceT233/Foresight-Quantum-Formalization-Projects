/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/TraceDistancePOVM.lean: classicalTraceDist_toPMF_eigenbasis_eq
is adapted to weighted states in Density.exists_basis_sum_abs_probability_eq_traceNorm.
AxQM/NC/Ch9/Theorem9_1.lean: State.exists_measurement_classicalTraceDist_bornProb_eq
and State.isGreatest_classicalTraceDist_bornProb yield the witness and maximum in
Density.isGreatest_measuredTraceDistance. The binary decision rule and the weighted
Helstrom bound are local extensions.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.MeasurementComparison
public import FQFP.CQM.Qudit.Classical.Encoding

/-! # Optimal measurements for two states

Nielsen and Chuang, Theorem 9.1, identifies trace distance with the greatest total variation
distance visible to a measurement. We diagonalize the weighted difference and merge outcomes
by the sign of the eigenvalue. The resulting two projections attain the Helstrom bound.
Outcome zero guesses the first state. We keep the weights unnormalized so that setting both
to one gives the trace distance formula directly.
-/

@[expose] public noncomputable section

namespace Qudit

variable {H : Qudit}

/-- In an eigenbasis of the weighted difference, the weighted differences of the outcome
probabilities are the eigenvalues, including multiplicity. -/
theorem Density.exists_basis_sum_abs_probability_eq_traceNorm (ρ σ : Density H) (p q : ℝ) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ H.state)) ℂ H.state,
      (∑ i, |p * (POVM.ofBasis b).probability ρ i - q * (POVM.ofBasis b).probability σ i|) =
        LinearMap.traceNorm ((p : ℂ) • ρ.op - (q : ℂ) • σ.op) := by
  let A := (p : ℂ) • ρ.op - (q : ℂ) • σ.op
  have hA : A.IsSymmetric :=
    (ρ.positive.isSymmetric.smul (by simp)).sub (σ.positive.isSymmetric.smul (by simp))
  let b := hA.eigenvectorBasis rfl
  refine ⟨b, ?_⟩
  rw [hA.traceNorm_eq_sum_abs_eigenvalues]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : A (b i) = (hA.eigenvalues rfl i : ℂ) • b i := hA.apply_eigenvectorBasis rfl i
  have hi := congrArg (fun x => (inner ℂ (b i) x).re) he
  simp only [A, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right, inner_smul_right,
    b.inner_eq_one, mul_one, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul] at hi
  rw [POVM.probability_ofBasis, POVM.probability_ofBasis, hi]

/-- Trace distance is the largest total variation distance of finite measurement statistics. -/
theorem Density.isGreatest_measuredTraceDistance (ρ σ : Density H) :
    IsGreatest {d : ℝ | ∃ (n : ℕ) (M : POVM H (Fin n)),
      (∑ i, |M.probability ρ i - M.probability σ i|) / 2 = d} (ρ.traceDistance σ) := by
  obtain ⟨b, hb⟩ := ρ.exists_basis_sum_abs_probability_eq_traceNorm σ 1 1
  refine ⟨⟨_, POVM.ofBasis b, ?_⟩, ?_⟩
  · unfold traceDistance
    congr 1
    simpa using hb
  · rintro _ ⟨_, M, rfl⟩
    exact M.sum_abs_probability_sub_div_two_le_traceDistance ρ σ

namespace POVM

/-- Decide in favor of the larger weighted likelihood, breaking ties in favor of the first
state. This rule only uses classical postprocessing of the given measurement. -/
def likelihoodDecision {ι : Type*} [Fintype ι] (M : POVM H ι) (ρ σ : Density H) (p q : ℝ) :
    POVM H (Fin 2) :=
  M.coarseGrain fun i => if q * M.probability σ i ≤ p * M.probability ρ i then 0 else 1

/-- The weighted success of the likelihood decision in terms of all outcome probabilities. -/
theorem likelihoodDecision_success {ι : Type*} [Fintype ι] (M : POVM H ι) (ρ σ : Density H)
    (p q : ℝ) :
    p * (M.likelihoodDecision ρ σ p q).probability ρ 0 +
      q * (M.likelihoodDecision ρ σ p q).probability σ 1 =
      (p + q + ∑ i, |p * M.probability ρ i - q * M.probability σ i|) / 2 := by
  have ht : (∑ i, (p * M.probability ρ i + q * M.probability σ i)) = p + q := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, M.sum_probability,
      M.sum_probability, mul_one, mul_one]
  unfold likelihoodDecision
  rw [probability_coarseGrain, probability_coarseGrain, Finset.sum_filter, Finset.sum_filter,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), Finset.sum_mul, ← ht, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : q * M.probability σ i ≤ p * M.probability ρ i
  · simp [h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · simp [h, abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
    ring

/-- The Helstrom bound on the weighted success of any binary measurement. -/
theorem weightedSuccess_le (M : POVM H (Fin 2)) (ρ σ : Density H) (p q : ℝ) :
    p * M.probability ρ 0 + q * M.probability σ 1 ≤
      (p + q + LinearMap.traceNorm ((p : ℂ) • ρ.op - (q : ℂ) • σ.op)) / 2 := by
  let A := (p : ℂ) • ρ.op - (q : ℂ) • σ.op
  have hn := LinearMap.opNorm_add_self_sub_one_le (M.positive 0) (M.op_le_one 0)
  have hb : (Operator.trace ((M.op 0 + M.op 0 - 1) * A)).re ≤ LinearMap.traceNorm A :=
    (Complex.re_le_norm _).trans ((LinearMap.norm_trace_mul_le A _).trans
      (mul_le_of_le_one_left (LinearMap.traceNorm_nonneg A) hn))
  simp only [sub_mul, add_mul, one_mul, A, mul_sub, mul_smul_comm, map_sub, map_add,
    map_smul, smul_eq_mul, ← M.probability_eq_trace, ρ.trace_one, σ.trace_one, mul_one,
    Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hb
  have hs := M.sum_probability σ
  rw [Fin.sum_univ_two] at hs
  linarith only [hb, congrArg (q * ·) hs]

/-- A measurement cannot increase the trace norm of a weighted difference of states. -/
theorem sum_abs_weighted_probability_sub_le_traceNorm {ι : Type*} [Fintype ι] (M : POVM H ι)
    (ρ σ : Density H) (p q : ℝ) :
    (∑ i, |p * M.probability ρ i - q * M.probability σ i|) ≤
      LinearMap.traceNorm ((p : ℂ) • ρ.op - (q : ℂ) • σ.op) := by
  have h := (M.likelihoodDecision ρ σ p q).weightedSuccess_le ρ σ p q
  rw [likelihoodDecision_success] at h
  linarith

end POVM

/-- Two projections attain the Helstrom bound, even for zero weights or a singular difference. -/
theorem Density.exists_projective_weightedSuccess_eq (ρ σ : Density H) (p q : ℝ) :
    ∃ M : POVM H (Fin 2), (∀ i, IsStarProjection (M.op i)) ∧
      p * M.probability ρ 0 + q * M.probability σ 1 =
        (p + q + LinearMap.traceNorm ((p : ℂ) • ρ.op - (q : ℂ) • σ.op)) / 2 := by
  obtain ⟨b, hb⟩ := ρ.exists_basis_sum_abs_probability_eq_traceNorm σ p q
  refine ⟨(POVM.ofBasis b).likelihoodDecision ρ σ p q,
    POVM.isStarProjection_coarseGrain_ofBasis b _, ?_⟩
  rw [POVM.likelihoodDecision_success, hb]

/-- A single projection realizes the trace distance as a signed probability gap. -/
theorem Density.exists_projective_probability_sub_eq_traceDistance (ρ σ : Density H) :
    ∃ M : POVM H (Fin 2), (∀ i, IsStarProjection (M.op i)) ∧
      M.probability ρ 0 - M.probability σ 0 = ρ.traceDistance σ := by
  obtain ⟨M, hM, he⟩ := ρ.exists_projective_weightedSuccess_eq σ 1 1
  refine ⟨M, hM, ?_⟩
  have hs := M.sum_probability σ
  rw [Fin.sum_univ_two] at hs
  simp only [Complex.ofReal_one, one_smul, one_mul] at he
  unfold traceDistance
  linarith

end Qudit
