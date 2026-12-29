/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Channel.Capacity.Continuity
import FQFP.CQM.Qudit.Classical.Entropy
import FQFP.CQM.Qudit.Entropy.VonNeumann.ConditionalContinuity
import FQFP.CQM.Qudit.Measurement.DistinguishableMixture

/-! # Check entropy and product-state capacity changes in nats -/

open Qudit Real Convexity CategoryTheory MonoidalCategory
open scoped InnerProductSpace

namespace FQFP.Audit

variable {H K : Qudit}

/-- Check both textbook bounds using the full norm and the sharp bound using half of it. -/
theorem entropyContinuity (ρ σ : Density H) :
    let T := LinearMap.traceNorm (ρ.op - σ.op)
    let d : ℝ := Module.finrank ℂ H.state
    let Δ := |ρ.vonNeumannEntropy - σ.vonNeumannEntropy|
    Δ ≤ T / 2 * log (d - 1) + binEntropy (T / 2) ∧
      (T ≤ exp (-1) → Δ ≤ T * log d + negMulLog T) ∧
      Δ ≤ T * log d + exp (-1) := by
  dsimp only
  rw [← ρ.two_mul_traceDistance σ, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  refine ⟨?_, fun h => ρ.abs_vonNeumannEntropy_sub_le_fannes σ ?_,
    ρ.abs_vonNeumannEntropy_sub_le_fannes_weak σ⟩
  · rw [← qaryEntropy_eq_mul_log_add_binEntropy]
    exact ρ.abs_sub_vonNeumannEntropy_le_qaryEntropy σ
  · linarith [ρ.traceDistance_nonneg σ]

/-- Compare the extended Fannes range with a bound given only an error tolerance. -/
theorem entropyTolerance (ρ σ : Density H) {ε : ℝ} (h : ρ.traceDistance σ ≤ ε) :
    let d : ℝ := Module.finrank ℂ H.state
    let t := min ε (1 - 1 / d)
    let D := ρ.traceDistance σ
    let Δ := |ρ.vonNeumannEntropy - σ.vonNeumannEntropy|
    Δ ≤ t * log (d - 1) + binEntropy t ∧
      (D ≤ exp (-1) → Δ ≤ 2 * D * log d + negMulLog (2 * D)) := by
  have he := ρ.abs_sub_vonNeumannEntropy_le_of_traceDistance_le σ h
  rw [qaryEntropy_eq_mul_log_add_binEntropy] at he
  exact ⟨he, ρ.abs_vonNeumannEntropy_sub_le_fannes σ⟩

/-- The largest entropy gap at every exact qubit distance, including both endpoints. -/
theorem qubitEntropyGap (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {x : ℝ | ∃ ρ σ : Density Qubit, ρ.traceDistance σ = t ∧
      |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| = x} (binEntropy t) := by
  constructor
  · let p := StdSimplex.coin ⟨t, ht⟩
    let q := StdSimplex.coin ⟨0, le_rfl, zero_le_one⟩
    let b := ZBasis 2
    let ρ i := Density.pure (UnitState.ofBasis b i)
    have h (i) : (POVM.ofBasis b).probability (ρ i) i = 1 := by
      simp [ρ, POVM.probability_ofBasis_ofBasis]
    refine ⟨(Ensemble.ofPure p (UnitState.ofBasis b)).mix,
      (Ensemble.ofPure q (UnitState.ofBasis b)).mix, ?_, ?_⟩
    · refine ((POVM.ofBasis b).traceDistance_mixture_of_perfect h p.weights q.weights
        p.weights_nonneg q.weights_nonneg p.total_of_fintype q.total_of_fintype).trans ?_
      simp [p, q, Fin.sum_univ_two, abs_of_nonneg ht.1, abs_of_nonpos (neg_nonpos.mpr ht.1)]
    · rw [Density.vonNeumannEntropy_mix_ofBasis_fin_two,
        Density.vonNeumannEntropy_mix_ofBasis_fin_two]
      simp [p, q, abs_of_nonneg (binEntropy_nonneg ht.1 ht.2)]
  · rintro _ ⟨ρ, σ, rfl, rfl⟩
    simpa only [Qubit, finrank_std, qaryEntropy_two] using
      ρ.abs_sub_vonNeumannEntropy_le_qaryEntropy σ

/-- An average output error controls the entropy difference defining the Holevo quantity. -/
theorem ensembleInformationStability {ι : Type*} [Fintype ι] (e : Ensemble H ι)
    (Φ Ψ : QuantumChannel H K) {ε : ℝ}
    (h : ∑ i, e.weight i * (Φ.map (e.state i)).traceDistance (Ψ.map (e.state i)) ≤ ε) :
    let d : ℝ := Module.finrank ℂ K.state
    let t := min ε (1 - 1 / d)
    let χ := fun Γ : QuantumChannel H K => (Γ.map e.mix).vonNeumannEntropy -
      ∑ i, e.weight i * (Γ.map (e.state i)).vonNeumannEntropy
    |χ Φ - χ Ψ| ≤ min (log d) (2 * (t * log (d - 1) + binEntropy t)) := by
  have he := e.abs_sub_holevoChi_map_le Φ Ψ h
  rw [Ensemble.holevoChi, Ensemble.holevoChi, Ensemble.mix_map, Ensemble.mix_map,
    holevoContinuityBound, qaryEntropy_eq_mul_log_add_binEntropy] at he
  exact he

/-- Pure inputs suffice to compare the two operational suprema in nats per use. -/
theorem productCapacityStability [Nontrivial H.state] (Φ Ψ : QuantumChannel H K)
    {ε : ℝ} (h : ∀ v : UnitState H,
      (Φ.map (Density.pure v)).traceDistance (Ψ.map (Density.pure v)) ≤ ε) :
    let d : ℝ := Module.finrank ℂ K.state
    let t := min ε (1 - 1 / d)
    |sSup {R | Φ.AchievesProductStateRate R} - sSup {R | Ψ.AchievesProductStateRate R}| ≤
      min (log d) (2 * (t * log (d - 1) + binEntropy t)) := by
  have he := Φ.abs_sub_productStateCapacity_le_of_forall_pure Ψ h
  rw [holevoContinuityBound, qaryEntropy_eq_mul_log_add_binEntropy] at he
  exact he

/-- The two orthogonal parts each have half the full trace norm of the difference. -/
theorem stateDifferenceParts (ρ σ : Density H) :
    ∃ Q R : Operator H, 0 ≤ Q ∧ 0 ≤ R ∧ ρ.op - σ.op = Q - R ∧ Q * R = 0 ∧
      LinearMap.range Q ⟂ LinearMap.range R ∧
      Q.trace.re = LinearMap.traceNorm (ρ.op - σ.op) / 2 ∧ R.trace = Q.trace := by
  obtain ⟨Q, R, hp, hn, hd, hz, ho, hq, hr⟩ := ρ.exists_orthogonal_sub σ
  refine ⟨Q, R, LinearMap.nonneg_iff_isPositive.mpr hp, LinearMap.nonneg_iff_isPositive.mpr hn,
    hd, hz, ho, ?_, hr.trans hq.symm⟩
  rw [hq, Complex.ofReal_re]
  rfl

/-- Check the entropy gap and saturation assuming correct decoding only on the support. -/
theorem entropyOfMixing {ι : Type*} [Fintype ι] (e : Ensemble H ι) :
    let gap := e.mix.vonNeumannEntropy - ∑ i, e.weight i * (e.state i).vonNeumannEntropy
    gap ∈ Set.Icc 0 e.distribution.shannonEntropy ∧
      (∀ M : POVM H ι, (∀ i, 0 < e.weight i → M.probability (e.state i) i = 1) →
        gap = e.distribution.shannonEntropy) := by
  refine ⟨⟨e.holevoChi_nonneg, sub_le_iff_le_add'.mpr e.vonNeumannEntropy_mix_le⟩, ?_⟩
  intro M h
  exact e.holevoChi_eq_shannonEntropy_of_perfect M fun i hi =>
    h i (lt_of_le_of_ne (e.weight_nonneg i) (Ne.symm hi))

/-- Expand conditional entropy and the continuity modulus. The right dimension is absent. -/
theorem conditionalEntropyContinuity (ρ σ : Density (H ⊗ K)) {ε : ℝ}
    (h : LinearMap.traceNorm (ρ.op - σ.op) ≤ 2 * ε) :
    let d : ℝ := Module.finrank ℂ H.state
    let w := 2 * ε * log d + (1 + ε) * binEntropy (ε / (1 + ε))
    let t := min ε (1 - 1 / d)
    let S := fun τ : Density (H ⊗ K) =>
      τ.vonNeumannEntropy - τ.partialTraceLeft.vonNeumannEntropy
    |S ρ - S σ| ≤ w ∧
      |ρ.mutualInfo - σ.mutualInfo| ≤ t * log (d - 1) + binEntropy t + w := by
  have hd : ρ.traceDistance σ ≤ ε := by
    rw [← ρ.two_mul_traceDistance σ] at h
    linarith
  have hm := ρ.abs_sub_mutualInfo_le_of_traceDistance_le σ hd
  dsimp only at hm
  rw [qaryEntropy_eq_mul_log_add_binEntropy] at hm
  exact ⟨ρ.abs_sub_conditionalEntropy_le_of_traceDistance_le σ hd, hm⟩

end FQFP.Audit
