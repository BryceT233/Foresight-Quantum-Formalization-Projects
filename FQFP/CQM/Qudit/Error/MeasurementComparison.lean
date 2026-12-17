/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.TraceDistance
public import FQFP.CQM.Qudit.Measurement.Process

/-!
# Comparing measurements on different systems

Two channels transport states to a common finite-dimensional system. Pulling a POVM back
along each channel lets us compare measurements on the original systems. An event has
three sources of error, one operator discrepancy at each end and the trace distance in
the common system. The latter occurs only once, even for the full outcome distribution.

The common system, its measurement and both channels may vary with the pair of levels.
A uniform bound tending to zero gives a limiting probability distribution with the same
error bound. Estimating the three terms for a particular model is a separate hypothesis.

This independent proof uses FQFP channels, POVMs and trace distance. The mathematical
idea of comparing through a common space comes from Yu Tong's
`LatticeDiscretizationLGT`, `KSRefinement/ReplayBalance.lean`, `Model.compare_blocked`
(revision `4b9528e816bb13bd60a038fb49b3656dbb369901`). No source code was ported.
-/

@[expose] public section

open Filter Topology

namespace Qudit

variable {H K S : Qudit}

/-- For a fixed density state, the real expectation is 1-Lipschitz in the operator. -/
lemma Density.abs_expectation_sub_le_opNorm (ρ : Density H) (A B : Operator H) :
    |ρ.expectation A - ρ.expectation B| ≤ ‖A - B‖ := by
  rw [← Density.expectation_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa only [Density.expectationComplex, Operator.trace, ρ.traceNorm_op, mul_one,
    Operator.norm_toContinuousLinearMap] using LinearMap.norm_trace_mul_le ρ.op (A - B)

namespace POVM

variable {ι : Type*} [Fintype ι]

/-- Varying a single effect changes its probability by at most the operator error. -/
lemma abs_probability_sub_le_opNorm (M N : POVM H ι) (ρ : Density H) (i : ι) :
    |M.probability ρ i - N.probability ρ i| ≤ ‖M.op i - N.op i‖ :=
  ρ.abs_expectation_sub_le_opNorm _ _

/-- The operator norm of the event discrepancy takes cancellations into account. -/
lemma abs_sum_probability_sub_le_opNorm (M N : POVM H ι) (ρ : Density H) (s : Finset ι) :
    |(∑ i ∈ s, M.probability ρ i) - ∑ i ∈ s, N.probability ρ i| ≤
      ‖(∑ i ∈ s, M.op i) - ∑ i ∈ s, N.op i‖ := by
  simp only [probability, ← Density.expectation_sum]
  exact ρ.abs_expectation_sub_le_opNorm _ _

/-- Exact pullbacks of the same POVM incur only the trace distance of the mapped states. -/
lemma abs_sum_probability_pullback_sub_le_traceDistance (P : POVM S ι)
    (ρ : Density H) (σ : Density K) (Φ : QuantumChannel H S) (Ψ : QuantumChannel K S)
    (s : Finset ι) :
    |(∑ i ∈ s, (P.pullback Φ).probability ρ i) - ∑ i ∈ s, (P.pullback Ψ).probability σ i| ≤
      (Φ.map ρ).traceDistance (Ψ.map σ) := by
  simp only [probability_pullback]
  exact P.abs_sum_probability_sub_le_traceDistance _ _ s

private lemma abs_sub_le_of_approx {a b c d x y z : ℝ} (ha : |a - b| ≤ x)
    (hbc : |b - c| ≤ y) (hd : |d - c| ≤ z) : |a - d| ≤ x + y + z :=
  (abs_sub_le a c d).trans (add_le_add ((abs_sub_le a b c).trans (add_le_add ha hbc))
    ((abs_sub_comm c d).trans_le hd))

/-- Compare any event through a common system. The two norms are taken in the respective
input systems and the trace distance is taken in the output system. -/
theorem abs_sum_probability_sub_le_of_pullback (M : POVM H ι) (N : POVM K ι) (P : POVM S ι)
    (ρ : Density H) (σ : Density K) (Φ : QuantumChannel H S) (Ψ : QuantumChannel K S)
    (s : Finset ι) :
    |(∑ i ∈ s, M.probability ρ i) - ∑ i ∈ s, N.probability σ i| ≤
      ‖(∑ i ∈ s, M.op i) - ∑ i ∈ s, (P.pullback Φ).op i‖ +
      (Φ.map ρ).traceDistance (Ψ.map σ) +
      ‖(∑ i ∈ s, N.op i) - ∑ i ∈ s, (P.pullback Ψ).op i‖ :=
  abs_sub_le_of_approx (M.abs_sum_probability_sub_le_opNorm _ ρ s)
    (P.abs_sum_probability_pullback_sub_le_traceDistance ρ σ Φ Ψ s)
    (N.abs_sum_probability_sub_le_opNorm _ σ s)

/-- Compare one outcome in two systems of possibly different dimensions. -/
theorem abs_probability_sub_le_of_pullback (M : POVM H ι) (N : POVM K ι) (P : POVM S ι)
    (ρ : Density H) (σ : Density K) (Φ : QuantumChannel H S) (Ψ : QuantumChannel K S)
    (i : ι) :
    |M.probability ρ i - N.probability σ i| ≤
      ‖M.op i - (P.pullback Φ).op i‖ + (Φ.map ρ).traceDistance (Ψ.map σ) +
      ‖N.op i - (P.pullback Ψ).op i‖ := by
  simpa only [Finset.sum_singleton] using
    M.abs_sum_probability_sub_le_of_pullback N P ρ σ Φ Ψ {i}

/-- The total variation distance of the outcome distributions is bounded by the trace
distance. The event where the first probability is larger attains total variation. -/
lemma sum_abs_probability_sub_div_two_le_traceDistance (M : POVM H ι) (ρ σ : Density H) :
    (∑ i, |M.probability ρ i - M.probability σ i|) / 2 ≤ ρ.traceDistance σ := by
  let d := fun i => M.probability ρ i - M.probability σ i
  let s := Finset.univ.filter fun i => 0 ≤ d i
  have hzero : ∑ i, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib, sum_probability, sub_self]
  have hs : ∑ i, |d i| = 2 * ∑ i ∈ s, d i := by
    rw [← add_zero (∑ i, |d i|), ← hzero, ← Finset.sum_add_distrib, Finset.sum_filter,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 0 ≤ d i
    · rw [ite_eq_left hi, abs_of_nonneg hi, two_mul]
    · rw [ite_eq_right hi, abs_of_neg (not_le.mp hi), neg_add_cancel, mul_zero]
  change (∑ i, |d i|) / 2 ≤ _
  rw [hs, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  refine (le_abs_self _).trans ?_
  simpa only [d, Finset.sum_sub_distrib] using M.abs_sum_probability_sub_le_traceDistance ρ σ s

/-- For total variation, summing the effect discrepancies costs no factor depending on
the number of outcomes in front of the trace distance. -/
theorem sum_abs_probability_sub_div_two_le_of_pullback
    (M : POVM H ι) (N : POVM K ι) (P : POVM S ι)
    (ρ : Density H) (σ : Density K) (Φ : QuantumChannel H S) (Ψ : QuantumChannel K S) :
    (∑ i, |M.probability ρ i - N.probability σ i|) / 2 ≤
      (∑ i, ‖M.op i - (P.pullback Φ).op i‖) / 2 + (Φ.map ρ).traceDistance (Ψ.map σ) +
      (∑ i, ‖N.op i - (P.pullback Ψ).op i‖) / 2 := by
  have h (i : ι) := abs_sub_le_of_approx (M.abs_probability_sub_le_opNorm (P.pullback Φ) ρ i)
    (le_refl _) (N.abs_probability_sub_le_opNorm (P.pullback Ψ) σ i)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  refine (div_le_div_of_nonneg_right hs zero_le_two).trans ?_
  rw [add_div, add_div]
  simp only [probability_pullback]
  exact add_le_add (add_le_add le_rfl (P.sum_abs_probability_sub_div_two_le_traceDistance _ _))
    le_rfl

variable {Λ : Type*} [SemilatticeSup Λ] [Nonempty Λ] {X : Λ → Qudit}

/-- A vanishing uniform bound on comparisons with all finer levels gives a normalized
limiting distribution. Passing to the limit preserves the bound without any monotonicity
assumption on the error. -/
theorem exists_probability_limit_of_pairwise (M : ∀ n, POVM (X n) ι) (ρ : ∀ n, Density (X n))
    {ε : Λ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ m ≥ n, ∀ i,
      |(M n).probability (ρ n) i - (M m).probability (ρ m) i| ≤ ε n) :
    ∃ p : Convexity.StdSimplex ℝ ι,
      (∀ i, Tendsto (fun n => (M n).probability (ρ n) i) atTop (𝓝 (p.weights i))) ∧
      ∀ᶠ n in atTop, ∀ i, |(M n).probability (ρ n) i - p.weights i| ≤ ε n := by
  let f (i : ι) (n : Λ) := (M n).probability (ρ n) i
  have hc (i : ι) : CauchySeq (f i) := by
    refine Metric.cauchySeq_iff'.2 fun δ hδ => ?_
    obtain ⟨n, hn, hsmall⟩ := (h.and (hε.eventually (gt_mem_nhds hδ))).exists
    refine ⟨n, fun m hnm => ?_⟩
    rw [dist_comm, Real.dist_eq]
    exact (hn m hnm i).trans_lt hsmall
  let p (i : ι) := limUnder atTop (f i)
  have hp (i : ι) : Tendsto (f i) atTop (𝓝 (p i)) := (hc i).tendsto_limUnder
  have hnonneg (i : ι) : 0 ≤ p i :=
    ge_of_tendsto (hp i) (.of_forall fun n => (M n).probability_nonneg (ρ n) i)
  have hsum : ∑ i, p i = 1 := by
    have hs : Tendsto (fun n => ∑ i, f i n) atTop (𝓝 (∑ i, p i)) :=
      tendsto_finsetSum _ fun i _ => hp i
    simp only [f, sum_probability] at hs
    exact tendsto_nhds_unique hs tendsto_const_nhds
  refine ⟨.ofWeights p hnonneg hsum, hp, h.mono fun n hn i => ?_⟩
  exact le_of_tendsto (tendsto_const_nhds.sub (hp i)).abs
    ((eventually_ge_atTop n).mono fun m hnm => hn m hnm i)

/-- A comparison through a common system implies convergence with the same error bound.
The system and channels may depend on both levels. Only the outcome type is fixed. -/
theorem exists_probability_limit_of_pullback (M : ∀ n, POVM (X n) ι) (ρ : ∀ n, Density (X n))
    {ε : Λ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ m ≥ n, ∃ (S : Qudit) (Φ : QuantumChannel (X n) S)
        (Ψ : QuantumChannel (X m) S) (P : POVM S ι), ∀ i,
      ‖(M n).op i - (P.pullback Φ).op i‖ + (Φ.map (ρ n)).traceDistance (Ψ.map (ρ m)) +
        ‖(M m).op i - (P.pullback Ψ).op i‖ ≤ ε n) :
    ∃ p : Convexity.StdSimplex ℝ ι,
      (∀ i, Tendsto (fun n => (M n).probability (ρ n) i) atTop (𝓝 (p.weights i))) ∧
      ∀ᶠ n in atTop, ∀ i, |(M n).probability (ρ n) i - p.weights i| ≤ ε n := by
  refine exists_probability_limit_of_pairwise M ρ hε (h.mono fun n hn m hnm i => ?_)
  obtain ⟨S, Φ, Ψ, P, hb⟩ := hn m hnm
  exact ((M n).abs_probability_sub_le_of_pullback (M m) P (ρ n) (ρ m) Φ Ψ i).trans (hb i)

end POVM

end Qudit
