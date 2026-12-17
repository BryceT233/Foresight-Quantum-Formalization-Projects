/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Error.MeasurementComparison

/-! # Check the normalization and quantifiers in cross-system measurement bounds -/

open Qudit Filter Topology

namespace FQFP.Audit

variable {H K S : Qudit} {ι : Type*} [Fintype ι]

/-- Even after summing all outcomes, the common system contributes half the trace norm
of the state discrepancy, independently of the size of the outcome space. -/
theorem measurementTotalVariation (M : POVM H ι) (N : POVM K ι) (P : POVM S ι)
    (ρ : Density H) (σ : Density K) (Φ : QuantumChannel H S) (Ψ : QuantumChannel K S) :
    (∑ i, |M.probability ρ i - N.probability σ i|) / 2 ≤
      (∑ i, ‖M.op i - (P.pullback Φ).op i‖) / 2 +
      LinearMap.traceNorm ((Φ.map ρ).op - (Ψ.map σ).op) / 2 +
      (∑ i, ‖N.op i - (P.pullback Ψ).op i‖) / 2 :=
  M.sum_abs_probability_sub_div_two_le_of_pullback N P ρ σ Φ Ψ

/-- Each pair of levels may have its own common system. The same eventual budget
applies simultaneously to every outcome of the normalized limit. -/
theorem measurementLimit {X : ℕ → Qudit} (M : ∀ n, POVM (X n) ι) (ρ : ∀ n, Density (X n))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ m ≥ n, ∃ (S : Qudit) (Φ : QuantumChannel (X n) S)
        (Ψ : QuantumChannel (X m) S) (P : POVM S ι), ∀ i,
      ‖(M n).op i - (P.pullback Φ).op i‖ +
        LinearMap.traceNorm ((Φ.map (ρ n)).op - (Ψ.map (ρ m)).op) / 2 +
        ‖(M m).op i - (P.pullback Ψ).op i‖ ≤ ε n) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i, Tendsto (fun n => (M n).probability (ρ n) i) atTop (𝓝 (p i))) ∧
      ∀ᶠ n in atTop, ∀ i, |(M n).probability (ρ n) i - p i| ≤ ε n := by
  obtain ⟨p, hp, hb⟩ := POVM.exists_probability_limit_of_pullback M ρ hε h
  exact ⟨p.weights, p.weights_nonneg, p.total_of_fintype, hp, hb⟩

end FQFP.Audit
