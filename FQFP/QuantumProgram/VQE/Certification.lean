/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.VQE
public import FQFP.QuantumProgram.Circuit.PauliString.Importance
public import FQFP.CQM.Qudit.Measurement.EnergyCertificate

/-! # Finite-sample energy and ground-space certificates for a fixed preparation

Each shot starts with a fresh input. The guarantee for an ideal circuit includes
the compilation bias. No simultaneous claim over adaptive parameter searches is made.
-/

@[expose] public noncomputable section

open MeasureTheory Qudit MedianOfMeans

namespace QuantumProgram.VQE

open PauliString PauliString.Sampling Parametric

variable {n m k : ℕ} (g : Fin m → Fin n → Fin 4) (c : Fin m → ℝ)
  (ρ : Density (RegisterSpace n)) (xs : List (Instruction n))
  {ε δ Δ : ℝ} {a : (energy g c).spectralValues}

/-- One observation here contains a separate readout for each term. -/
theorem median_failure_le (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let ψ := output xs ρ
    let N := MedianOfMeans.shots (∑ i, c i ^ 2) ε
    (productLaw (law g ψ 1) N (blocks 1 δ)).real {ω |
      ε ≤ |median (blocks_pos 1 Nat.one_pos hδ hδ1)
        (fun b => blockMean (estimate g c 1) (ω b)) - (energy g c).expectation ψ|} ≤ δ := by
  intro ψ N
  exact single_confidence _ _ (measurable_of_finite _) (squareIntegrable _ _)
    (mean_estimate g c ψ Nat.one_pos) (by simpa using variance_estimate_le g c ψ Nat.one_pos)
    hε hδ hδ1

private theorem error_of_failed_bound {H : Qudit} {A : Observable H} {b : A.spectralValues}
    (gap : A.GroundGap b Δ) (σ : Density H) (x r : ℝ)
    (bad : A.spectralMeasurement.probability σ b < 1 - (x + r - b.val) / Δ) :
    r ≤ |x - A.expectation σ| := by
  by_contra! h
  exact (not_lt_of_ge (gap.population_lower σ (u := x + r)
    (by linarith only [(abs_lt.mp h).1]))) bad

/-- The measured energy plus the sampling margin certifies the actual output state. -/
theorem population_failure_le (gap : (energy g c).GroundGap a Δ)
    (hε : 0 < ε) (hδ : 0 < δ) :
    let N := Sampling.shots c ε δ
    let ψ := output xs ρ
    law g ψ N {ω | (energy g c).spectralMeasurement.probability ψ a <
      1 - (estimate g c N ω + ε - a.val) / Δ} ≤ ENNReal.ofReal δ := by
  intro N ψ
  refine le_trans (measure_mono ?_) (Sampling.failure_le g c ψ hε hδ)
  exact fun ω => error_of_failed_bound gap ψ (estimate g c N ω) ε

variable {xs} {U : unitary (Operator (RegisterSpace n))} {η : ℝ}

/-- The same data certify the ideal output with an additional compilation margin. -/
theorem ideal_population_failure_le (gap : (energy g c).GroundGap a Δ)
    (ha : StraightLine.Accuracy Instruction.program xs U η)
    (hε : 0 < ε) (hδ : 0 < δ) :
    let N := Sampling.shots c ε δ
    let ψ := (QuantumChannel.ofUnitary U).map ρ
    law g (output xs ρ) N {ω | (energy g c).spectralMeasurement.probability ψ a <
      1 - (estimate g c N ω + (ε + Importance.mass c * (2 * η)) - a.val) / Δ} ≤
        ENNReal.ofReal δ := by
  intro N ψ
  refine le_trans (measure_mono ?_) (failure_le_of_accuracy g c ρ ha hε hδ)
  exact fun ω => error_of_failed_bound gap ψ (estimate g c N ω)
    (ε + Importance.mass c * (2 * η))

/-- A single set of importance samples certifies both the prepared and ideal states.
The probability that either lower bound fails is at most δ. -/
theorem importance_certificates (gap : (energy g c).GroundGap a Δ)
    (ha : StraightLine.Accuracy Instruction.program xs U η)
    (hm : 0 < Importance.mass c) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let ψ := output xs ρ
    let σ := (QuantumChannel.ofUnitary U).map ρ
    let N := MedianOfMeans.shots (Importance.mass c ^ 2) ε
    let K := blocks 1 δ
    let μ := productLaw (Importance.law g ψ hm) N K
    let upper := fun ω : Fin K → Fin N → Fin m × (Fin n → Fin 2) =>
      median (blocks_pos 1 Nat.one_pos hδ hδ1)
        (fun b => blockMean (Importance.value g c) (ω b)) + ε
    μ.real {ω | (energy g c).spectralMeasurement.probability ψ a <
        1 - (upper ω - a.val) / Δ ∨
      (energy g c).spectralMeasurement.probability σ a <
        1 - (upper ω + Importance.mass c * (2 * η) - a.val) / Δ} ≤ δ := by
  intro ψ σ N K μ upper
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _))
    (Importance.failure_le g ψ hm hε hδ hδ1)
  intro ω hω
  let x := median (blocks_pos 1 Nat.one_pos hδ hδ1)
    (fun b => blockMean (Importance.value g c) (ω b))
  change ε ≤ |x - (energy g c).expectation ψ|
  rcases hω with h | h
  · exact error_of_failed_bound gap ψ x ε h
  · have hu : ε + Importance.mass c * (2 * η) ≤ |x - (energy g c).expectation σ| := by
      apply error_of_failed_bound gap
      rw [← add_assoc]
      exact h
    have ht := abs_sub_le x ((energy g c).expectation ψ) ((energy g c).expectation σ)
    exact le_of_add_le_add_right ((hu.trans ht).trans (add_le_add le_rfl (bias_le g c ρ ha)))

open PauliString.LocalExpansion

/-- One Pauli term per preparation. The gate count excludes the measurement apparatus. -/
theorem local_importance (T : Fin m → LocalHamiltonianTerm (fun _ : Fin n => Qubit) k)
    (hm : 0 < Importance.mass (coeff T)) (circuit : List (Instruction n))
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let N := MedianOfMeans.shots (Importance.mass (coeff T) ^ 2) ε
    let K := blocks 1 δ
    let ψ := output circuit ρ
    let μ := productLaw (Importance.law (word T) ψ hm) N K
    let E := (hamiltonian T).expectation ψ
    μ.real {ω | ε ≤ |median (blocks_pos 1 Nat.one_pos hδ hδ1)
      (fun b => blockMean (Importance.value (word T) (coeff T)) (ω b)) - E|} ≤ δ ∧
    N ≤ MedianOfMeans.shots (((m : ℝ) * 2 ^ k) ^ 2) ε ∧
    (∑ _ : Fin K × Fin N, GateResources.count selected circuit) =
      (K * N) • GateResources.count selected circuit := by
  intro N K ψ μ E
  refine ⟨?_, ?_, by simp⟩
  · have hf := Importance.failure_le (word T) ψ hm hε hδ hδ1
    have he : energy (word T) (coeff T) = hamiltonian T := sum_terms T
    rw [he] at hf
    exact hf
  · unfold N MedianOfMeans.shots Importance.mass
    have := sum_abs_le_uniform T
    gcongr

end QuantumProgram.VQE
