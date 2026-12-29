/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.NormalState.Finite
import FQFP.CQM.NormalState.FiniteMeasurement
import FQFP.CQM.NormalState.Oscillator
import FQFP.CQM.NormalState.OscillatorMeasurement
import FQFP.CQM.Qudit.Error.MeasurementComparison
import FQFP.CQM.Qudit.Measurement.Observable
import FQFP.QuantumProgram.Circuit.PauliString.Readout

/-! # Check measurement comparisons, isometric evolution and local Pauli tomography -/

open Qudit Filter Topology

namespace FQFP.Audit

variable {H K S : Qudit} {ι : Type*} [Fintype ι]

open QuantumProgram.PauliString in
/-- Nine settings with four joint outcomes each distinguish any two-qubit output channels
when the input ranges over all pure states. -/
theorem twoQubitOutputTomography {Φ Ψ : QuantumChannel H (QuantumProgram.qubitMemory 2)}
    (h : ∀ (v : UnitState H) (s : Fin 2 → Fin 3) (x : Fin 2 → Fin 2),
      (readout s).probability (Φ.map (Density.pure v)) x =
        (readout s).probability (Ψ.map (Density.pure v)) x) :
    Φ = Ψ :=
  tomographyComplete_univ.channel_ext_readout fun v s _ => h v s

/-- Evolve a qudit, then read the compressed effects. This gives the entire ambient
distribution under the composite isometry, without assuming that either map is onto. -/
theorem embeddedQuditReadout {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (ρ : Density H) (V : H.state →ₗᵢ[ℂ] K.state) (J : K.state →ₗᵢ[ℂ] E)
    (M : NormalState.POVM E ι) (i : ι) :
    (M.comapQudit J).probability (ρ.map (ofLinearIsometry V)) i =
      M.probability (ρ.toNormalState.map (J.comp V)) i := by
  rw [M.probability_comapQudit, ρ.toNormalState_map, NormalState.map_comp]
  rfl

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

/-- A qudit measurement extends to an arbitrary ambient Hilbert space. On every
embedded state all old probabilities are preserved and the extra outcome is impossible. -/
theorem extendedQuditReadout {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (M : POVM H ι) (V : H.state →ₗᵢ[ℂ] E) (ρ : Density H) :
    let N := M.toNormalPOVM.extend V
    N.probability (ρ.toNormalState.map V) none = 0 ∧
      ∀ i, N.probability (ρ.toNormalState.map V) (some i) = M.probability ρ i :=
  ⟨M.probability_toNormalPOVM_extend_map V ρ none,
    fun i => M.probability_toNormalPOVM_extend_map V ρ (some i)⟩

/-- For arbitrary inputs, the trace of the retained block gives the success probability.
Conditional probabilities divide by the sum of all successful outcome probabilities.
At zero retention every successful outcome has probability zero. -/
theorem cutoffReadout {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (ρ : NormalState E) (U : Submodule ℂ E)
    [U.HasOrthogonalProjection] [CompleteSpace U] (M : NormalState.POVM U ι) :
    let p := (U.starProjection ∘L ρ.op).trace.re
    let q := (M.extend U.subtypeₗᵢ).probability ρ
    q none = 1 - p ∧ (∑ i, q (some i)) = p ∧
      (p = 0 → ∀ i, q (some i) = 0) ∧
      ∀ (hp : 0 < p) (i : ι), q (some i) / (∑ j, q (some j)) =
        M.probability (ρ.compress U hp) i := by
  have hs := M.sum_probability_extend_subtype_some ρ
  refine ⟨M.probability_extend_subtype_none ρ, hs,
    M.probability_extend_subtype_some_of_retained_eq_zero ρ, fun hp i => ?_⟩
  rw [hs]
  exact M.probability_extend_subtype_some_div_retained ρ hp i

/-- Any measurement on the first N number states detects the omitted thermal mass via
the extra outcome. The total variation of all outcomes equals this mass at every time. -/
theorem oscillatorMeasuredThermalTail {Δ β : ℝ} (hd : 0 < Δ) (hb : 0 < β)
    {N : ℕ} (hn : 0 < N) (t : ℝ)
    (M : NormalState.POVM ((spectrum numberBasis hd).modes (Finset.range N)) ι) :
    let R := M.extend ((spectrum numberBasis hd).modes (Finset.range N)).subtypeₗᵢ
    R.probability (thermal numberBasis hd hb) none = Real.exp (-β * Δ * N) ∧
      (∑ i, |R.probability (thermal numberBasis hd hb) i -
        R.probability (simulated numberBasis hd hb hn t) i|) / 2 = Real.exp (-β * Δ * N) :=
  ⟨probability_extend_none_thermal numberBasis hd hb N M,
    totalVariation_extend_simulated numberBasis hd hb hn t M⟩

open QuantumProgram QuantumProgram.PauliString in
/-- Choose the input family before the channels. Equality of exact joint outcome
distributions for all local settings is equivalent to equality of the channels. -/
theorem finiteProcessTomography (m n : ℕ) :
    ∃ v : Fin (4 ^ m) → UnitState (qubitMemory m),
      ∀ Φ Ψ : QuantumChannel (qubitMemory m) (qubitMemory n), Φ = Ψ ↔
        ∀ (i : Fin (4 ^ m)) (s : Fin n → Fin 3) (x : Fin n → Fin 2),
          (readout s).probability (Φ.map (Density.pure (v i))) x =
            (readout s).probability (Ψ.map (Density.pure (v i))) x := by
  obtain ⟨v, h⟩ := exists_process_tomography m n
  exact ⟨v, fun Φ Ψ => ⟨by rintro rfl; exact fun _ _ _ => rfl, h Φ Ψ⟩⟩

/-- The spectral measurement is deterministic in mean square exactly when
the entire range of the density lies in the eigenspace of the mean. -/
theorem zeroOutcomeVariance (ρ : Density H) (A : Observable H) :
    (∑ a : A.spectralValues, (a.val - A.expectation ρ) ^ 2 *
      A.spectralMeasurement.probability ρ a) = 0 ↔
      A.val * ρ.op = (A.expectation ρ : ℂ) • ρ.op := by
  rw [← A.variance_eq_sum, A.variance_eq_zero_iff]
  refine ⟨fun h => LinearMap.ext fun x => h _ ⟨x, rfl⟩, ?_⟩
  rintro h _ ⟨x, rfl⟩
  exact LinearMap.congr_fun h x

end FQFP.Audit
