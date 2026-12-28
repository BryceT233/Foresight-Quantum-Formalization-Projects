/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/InnerProductSpace/VonNeumannEntropyFano.lean
  IsDensityOp.vonNeumannEntropy_le_entropy_diag and
  IsDensityOp.vonNeumannEntropy_le_binEntropy_add become
  vonNeumannEntropy_le_shannonEntropy_ofBasis and vonNeumannEntropy_le_binEntropy_add.
  FQFP's unread basis measurement and classical grouping bound supply the two steps.
ToMathlib/Analysis/InnerProductSpace/QuantumFanoInequality.lean
  entropyExchange_le_binEntropy_entanglementFidelity_add becomes
  entropyExchange_le_binEntropy_add. Applying the same argument to any purification
  also gives entropyExchange_le_binEntropy_add_of_rank using a minimal reference.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.SpecialFunctions.Fano
public import FQFP.CQM.Qudit.Channel.Compression
public import FQFP.CQM.Qudit.Entropy.Holevo.Measurement
public import FQFP.CQM.Qudit.Entropy.VonNeumann.Exchange
public import FQFP.CQM.Qudit.Entropy.VonNeumann.Unital
import FQFP.CQM.Qudit.State.Purification.Minimal

/-!
# Quantum Fano inequality

Nielsen and Chuang, Theorem 12.9, equations (12.112)–(12.115). Entropies are in nats
and entanglement fidelity is squared. The dimension in the Fano bound counts the joint
system and reference. A minimal purification replaces the usual `d²` by `d * rank ρ`.
In dimension one the error probability vanishes and Lean's `Real.log 0 = 0` applies.
-/

public section

open CategoryTheory MonoidalCategory

namespace Qudit

variable {H K R : Qudit}

namespace Density

/-- Measuring in any orthonormal basis gives a distribution with Shannon entropy
at least the input entropy (Nielsen and Chuang, Theorem 11.9). -/
theorem vonNeumannEntropy_le_shannonEntropy_ofBasis {ι : Type*} [Fintype ι]
    (ρ : Density H) (b : OrthonormalBasis ι ℂ H.state) :
    ρ.vonNeumannEntropy ≤ ((POVM.ofBasis b).outcomeDistribution ρ).shannonEntropy := by
  have h := POVM.vonNeumannEntropy_le_luders_toChannel_map (POVM.basisResolution b) ρ
  rw [POVM.ofOrthogonalResolution_basisResolution, ← QuantumChannel.dephase_eq_luders] at h
  exact h.trans_eq (vonNeumannEntropy_eq_sum_of_eigenbasis _ b ((POVM.ofBasis b).probability ρ)
    (QuantumChannel.map_dephase_apply_basis b ρ))

/-- Entropy given the probability of passing a pure-state test. The remaining
probability is distributed over at most `dim H - 1` orthogonal directions. -/
theorem vonNeumannEntropy_le_binEntropy_add (ρ : Density H) (ψ : UnitState H) :
    let p := ρ.fidelity (pure ψ) ^ 2
    ρ.vonNeumannEntropy ≤ Real.binEntropy p +
      (1 - p) * Real.log ((Module.finrank ℂ H.state : ℝ) - 1) := by
  classical
  have ho : Orthonormal ℂ ((↑) : ({ψ.val} : Set H.state) → H.state) :=
    orthonormal_subsingleton_iff.mpr fun x => by
      rw [Set.mem_singleton_iff.mp x.property, ψ.norm_eq_one]
  obtain ⟨s, b, hs, hb⟩ := ho.exists_orthonormalBasis_extension
  let i : s := ⟨ψ.val, hs (Set.mem_singleton _)⟩
  have hi : b i = ψ.val := congrFun hb i
  have hp : (POVM.ofBasis b).probability ρ i = ρ.fidelity (pure ψ) ^ 2 := by
    rw [fidelity_pure_sq]
    change ρ.expectation (Operator.outer (b i) (b i)) = _
    rw [hi]
    rfl
  have h := Real.sum_negMulLog_le_binEntropy_add_mul_log
    ((POVM.ofBasis b).probability_nonneg ρ) i
  have hc : 1 ≤ Fintype.card s := Fintype.card_pos_iff.mpr ⟨i⟩
  dsimp only at h ⊢
  rw [POVM.sum_probability, Real.negMulLog_one, zero_add, div_one, one_mul, hp,
    Nat.cast_sub hc, Nat.cast_one, ← Module.finrank_eq_card_basis b.toBasis] at h
  exact (ρ.vonNeumannEntropy_le_shannonEntropy_ofBasis b).trans h

end Density

namespace QuantumChannel

/-- Quantum Fano with an arbitrary purifying reference. -/
theorem entropyExchange_le_binEntropy_add_of_purification (Φ : QuantumChannel H H)
    (ρ : Density H) (ψ : UnitState (H ⊗ R)) (hψ : (Density.pure ψ).partialTraceRight = ρ) :
    let F := ρ.entanglementFidelity Φ
    Φ.entropyExchange ρ ≤ Real.binEntropy F +
      (1 - F) * Real.log ((Module.finrank ℂ H.state : ℝ) * Module.finrank ℂ R.state - 1) := by
  have hd : Module.finrank ℂ (H ⊗ R).state =
      Module.finrank ℂ H.state * Module.finrank ℂ R.state := Module.finrank_tensorProduct
  rw [Φ.entropyExchange_eq_of_purification ρ ψ hψ,
    ρ.entanglementFidelity_eq_of_purification Φ ψ hψ, ← Nat.cast_mul, ← hd]
  exact Density.vonNeumannEntropy_le_binEntropy_add _ ψ

/-- Quantum Fano inequality for a channel on a `d`-dimensional system. -/
theorem entropyExchange_le_binEntropy_add (Φ : QuantumChannel H H) (ρ : Density H) :
    let F := ρ.entanglementFidelity Φ
    Φ.entropyExchange ρ ≤ Real.binEntropy F +
      (1 - F) * Real.log ((Module.finrank ℂ H.state : ℝ) ^ 2 - 1) := by
  rw [sq (Module.finrank ℂ H.state : ℝ)]
  exact Φ.entropyExchange_le_binEntropy_add_of_purification ρ ρ.purify
    ρ.partialTraceRight_pure_purify

/-- The minimal reference reduces the joint dimension to `dim H * rank ρ`. -/
theorem entropyExchange_le_binEntropy_add_of_rank (Φ : QuantumChannel H H) (ρ : Density H) :
    let F := ρ.entanglementFidelity Φ
    Φ.entropyExchange ρ ≤ Real.binEntropy F + (1 - F) *
      Real.log ((Module.finrank ℂ H.state : ℝ) * Module.finrank ℂ (LinearMap.range ρ.op) - 1) := by
  obtain ⟨R, ψ, hψ, hd⟩ := ρ.exists_purification_finrank_eq
  rw [← hd]
  exact Φ.entropyExchange_le_binEntropy_add_of_purification ρ ψ hψ

end QuantumChannel

end Qudit
