/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.NormalState.Finite
import FQFP.CQM.NormalState.Oscillator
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

/-- The same finite-dimensional state approximates every finite measurement.
The outcome type and POVM are chosen after the approximating state. -/
theorem finiteStateMeasurementApproximation {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (ρ : NormalState E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Qudit) (J : K.state →ₗᵢ[ℂ] E) (σ : Density K),
      ∀ (α : Type) [Fintype α] (M : NormalState.POVM E α),
        (∑ i, |M.probability ρ i - M.probability (σ.toNormalState.map J) i|) / 2 < ε := by
  obtain ⟨K, J, σ, h⟩ := ρ.exists_qudit_approximation hε
  exact ⟨K, J, σ, fun _ _ M =>
    (M.sum_abs_probability_sub_div_two_le_traceDistance _ _).trans_lt h⟩

/-- Only commuting cutoffs are claimed to have distance exactly equal to lost mass.
The formula explicitly compares against the renormalized block in the original space. -/
theorem commutingCutoffDistance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (ρ : NormalState E)
    (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    (hp : 0 < (U.starProjection ∘L ρ.op).trace.re) (hc : Commute U.starProjection ρ.op) :
    (ρ.op - ((U.starProjection ∘L ρ.op).trace.re : ℂ)⁻¹ •
      (U.starProjection ∘L ρ.op ∘L U.starProjection)).nuclearENorm.toReal / 2 =
        1 - (U.starProjection ∘L ρ.op).trace.re :=
  ρ.traceDistance_truncate_eq U hp hc

/-- A single finite-dimensional simulation works for all real times and all finite
measurements. The input need not commute with the Hamiltonian. -/
theorem uniformSpectralSimulation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {κ : Type*} (D : EnergyBasis E κ)
    (ρ : NormalState E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Submodule ℂ E) (_ : FiniteDimensional ℂ S) (σ : NormalState S)
      (V : ℝ → S →ₗᵢ[ℂ] S), ∀ (t : ℝ) (α : Type) [Fintype α] (M : NormalState.POVM E α),
        (∑ i, |M.probability (ρ.map (D.selfAdjoint.evolve t)) i -
          M.probability ((σ.map (V t)).map S.subtypeₗᵢ) i|) / 2 < ε := by
  obtain ⟨s, hp, ht⟩ := (D.eventually_evolve_lt ρ
    (tendsto_id (α := Finset κ) (x := atTop)) hε).exists
  exact ⟨D.modes s, inferInstance, ρ.compress (D.modes s) hp, D.evolveModes s,
    fun t _ _ M => (M.sum_abs_probability_sub_div_two_le_traceDistance _ _).trans_lt (ht t)⟩

open HarmonicOscillator

/-- On ℓ² the first N number states omit exactly the geometric tail. Compare directly
with the stationary density, allowing the finite system to evolve for arbitrary time. -/
theorem oscillatorThermalTail {Δ β : ℝ} (hd : 0 < Δ) (hb : 0 < β)
    {N : ℕ} (hn : 0 < N) (t : ℝ) :
    ((thermal numberBasis hd hb).op -
      (simulated numberBasis hd hb hn t).op).nuclearENorm.toReal / 2 =
        Real.exp (-β * Δ * N) := by
  have h := traceDistance_simulated numberBasis hd hb hn t
  unfold thermal at h
  rw [EnergyBasis.gibbs_stationary] at h
  exact h

end FQFP.Audit
