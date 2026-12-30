/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Entropy.VonNeumann.ExchangeEquality
import FQFP.CQM.Qudit.Entropy.VonNeumann.UnitalEquality
import FQFP.CQM.Qudit.Error.Fidelity

/-! # Equality conditions for state mixtures, unread measurements and channel mixtures -/

open CategoryTheory MonoidalCategory DaggerCategory Qudit
open Qudit.QuantumChannel

namespace FQFP.Audit

variable {H K R : Qudit} {ι : Type*} [Fintype ι]

/-- The gap is strictly positive exactly when two different preparations have
positive probability. In particular, zero-weight labels are unrestricted. -/
theorem strictEntropyConcavity (e : Ensemble H ι) :
    (∑ i, e.weight i * (e.state i).vonNeumannEntropy) < e.mix.vonNeumannEntropy ↔
      ∃ i j, 0 < e.weight i ∧ 0 < e.weight j ∧ e.state i ≠ e.state j := by
  rw [← sub_pos, ← Ensemble.holevoChi, Ensemble.holevoChi_pos_iff]
  simp only [lt_iff_le_and_ne, e.weight_nonneg, true_and, ne_comm (a := (0 : ℝ))]

/-- The unitary witness may depend on the input. -/
theorem unitalEntropyEquality (Φ : QuantumChannel H H) (h : Φ.IsUnital) (ρ : Density H) :
    ρ.vonNeumannEntropy = (Φ.map ρ).vonNeumannEntropy ↔
      ∃ (U : H ⟶ H) (_ : IsUnitary U), ρ.map U = Φ.map ρ := by
  rw [eq_comm, h.vonNeumannEntropy_eq_iff]
  simp only [eq_comm]

/-- Any disturbance by an unread projective measurement strictly increases entropy. -/
theorem projectiveEntropyGain (P : OrthogonalResolution H ι) (ρ : Density H) :
    let σ := (POVM.ofOrthogonalResolution P).luders.toChannel.map ρ
    ρ.vonNeumannEntropy < σ.vonNeumannEntropy ↔ σ ≠ ρ := by
  dsimp only
  rw [lt_iff_le_and_ne, and_iff_right (POVM.vonNeumannEntropy_le_luders_toChannel_map P ρ),
    ne_comm]
  exact not_congr (POVM.vonNeumannEntropy_luders_eq_iff P ρ)

/-- Test the exchange equality on an arbitrary pure probe using its actual marginal. -/
theorem exchangeEquality (w : Convexity.StdSimplex ℝ ι) (Φ : ι → QuantumChannel H K)
    (ψ : UnitState (H ⊗ R)) :
    let τ := Density.pure ψ
    let ρ := τ.partialTraceRight
    (mixtureOfDistribution w Φ).entropyExchange ρ = ∑ i, w.weights i * (Φ i).entropyExchange ρ ↔
      ∀ i j, 0 < w.weights i → 0 < w.weights j →
        ((Φ i).tensor (.id R)).map τ = ((Φ j).tensor (.id R)).map τ := by
  dsimp only
  rw [entropyExchange_mixture_eq_iff w Φ _ ψ rfl]
  simp only [lt_iff_le_and_ne, w.weights_nonneg, true_and, ne_comm (a := (0 : ℝ))]

/-- For a probe with full support, agreement on that one joint input determines the
channels. Distinct channels then give a strict entropy gain at any interior weight. -/
theorem fullSupportExchange (ψ : UnitState (H ⊗ R))
    (h : (Density.pure ψ).partialTraceRight.support = ⊤)
    (Φ Ψ : QuantumChannel H K) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    let τ := Density.pure ψ
    let ρ := τ.partialTraceRight
    ((Φ.tensor (.id R)).map τ = (Ψ.tensor (.id R)).map τ ↔ Φ = Ψ) ∧
    (Φ ≠ Ψ → p * Φ.entropyExchange ρ + (1 - p) * Ψ.entropyExchange ρ <
      (mix p hp.le hp'.le Φ Ψ).entropyExchange ρ) := by
  have hr := (Density.isStrictlyPositive_iff_support_eq_top _).mpr h
  exact ⟨⟨ext_map_purification ψ hr, by rintro rfl; rfl⟩,
    lt_entropyExchange_mix _ hr p hp hp'⟩

/-- Identity and reset are distinct on a qubit, yet every mixture has zero entropy
exchange on the reset state. -/
theorem pureResetExchange (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let ρ := Density.pure (UnitState.ofBasis (ZBasis 2) 0)
    let Φ := replacement Qubit ρ
    QuantumChannel.id Qubit ≠ Φ ∧ (QuantumChannel.id Qubit).entropyExchange ρ = 0 ∧
      Φ.entropyExchange ρ = 0 ∧
      (mix p hp hp' (QuantumChannel.id Qubit) Φ).entropyExchange ρ = 0 := by
  intro ρ Φ
  refine ⟨?_, entropyExchange_id ρ, ?_, ?_⟩
  · intro he
    have hh := congrArg (fun Ξ : QuantumChannel Qubit Qubit =>
      (POVM.ofBasis (ZBasis 2)).probability
        (Ξ.map (Density.pure (UnitState.ofBasis (ZBasis 2) 1))) 0) he
    simp [Φ, ρ, QuantumChannel.map_id, map_replacement, POVM.probability_ofBasis_ofBasis] at hh
  · rw [entropyExchange_pure, map_replacement, Density.vonNeumannEntropy_pure]
  · have hm : Density.mix p hp hp' ρ ρ = ρ := by
      apply Density.ext
      rw [Density.op_mix, ← add_smul, ← Complex.ofReal_add, add_sub_cancel,
        Complex.ofReal_one, one_smul]
    rw [entropyExchange_pure, mix_map, map_id, map_replacement, hm, Density.vonNeumannEntropy_pure]

/-- Compare the upper endpoint independently with pairwise fidelity and with
the conditional probabilities of the canonical decoder. -/
theorem mixingUpperEndpoint (e : Ensemble H ι) :
    let gain := e.mix.vonNeumannEntropy - ∑ i, e.weight i * (e.state i).vonNeumannEntropy
    (gain = e.distribution.shannonEntropy ↔
      ∀ i j, i ≠ j → 0 < e.weight i → 0 < e.weight j →
        (e.state i).fidelity (e.state j) = 0) ∧
    (gain = e.distribution.shannonEntropy ↔
      ∀ i, 0 < e.weight i → e.prettyGood.probability (e.state i) (some i) = 1) := by
  dsimp only
  simp only [lt_iff_le_and_ne, e.weight_nonneg, true_and, ne_comm (a := (0 : ℝ))]
  refine ⟨?_, e.holevoChi_eq_shannonEntropy_iff_prettyGood⟩
  rw [sub_eq_iff_eq_add, add_comm, e.vonNeumannEntropy_mix_eq_iff_orthogonal]
  simp only [Density.fidelity_eq_zero_iff]

/-- The exchange gain exhausts the classical entropy exactly when the probe and
reference together carry a perfectly readable record of the chosen channel. -/
theorem exchangeUpperEndpoint (w : Convexity.StdSimplex ℝ ι) (Φ : ι → QuantumChannel H K)
    (ψ : UnitState (H ⊗ R)) :
    let τ := Density.pure ψ
    let ρ := τ.partialTraceRight
    (mixtureOfDistribution w Φ).entropyExchange ρ - ∑ i, w.weights i * (Φ i).entropyExchange ρ =
      w.shannonEntropy ↔
      ∃ M : POVM (K ⊗ R) ι, ∀ i, 0 < w.weights i →
        M.probability (((Φ i).tensor (.id R)).map τ) i = 1 := by
  dsimp only
  rw [sub_eq_iff_eq_add, add_comm, entropyExchange_mixture_eq_add_iff_perfect w Φ _ ψ rfl]
  simp only [lt_iff_le_and_ne, w.weights_nonneg, true_and, ne_comm (a := (0 : ℝ))]

end FQFP.Audit
