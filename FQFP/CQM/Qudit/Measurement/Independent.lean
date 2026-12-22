/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.ClassicalRegister
public import FQFP.CQM.Qudit.Measurement.Ensemble

/-!
# Instruments with an independent classical outcome

Each branch acts by a fixed scalar multiple of the same channel. This operator identity
also determines the output on entangled inputs, even for outcomes of probability zero.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Convexity

namespace Qudit.Instrument

variable {H K R S C : Qudit} {ι : Type*} [Fintype ι]

/-- The instrument implements `Φ` and independently draws a classical label from `p`. -/
def ImplementsWithWeights (I : Instrument H K ι) (Φ : QuantumChannel H K)
    (p : StdSimplex ℝ ι) : Prop :=
  ∀ i A, I.branch i A = (p.weights i : ℂ) • Φ.toSuperoperator A

namespace ImplementsWithWeights

variable {I : Instrument H K ι} {Φ : QuantumChannel H K} {p : StdSimplex ℝ ι}

/-- The probability of a label does not depend on the input. -/
theorem probability (h : I.ImplementsWithWeights Φ p) (ρ : Density H) (i : ι) :
    I.probability ρ i = p.weights i := by
  rw [Instrument.probability, h i, Operator.trace, map_smul]
  change ((p.weights i : ℂ) • (Φ.toSuperoperator ρ.op).trace).re = _
  rw [Φ.tracePreserving, ρ.trace_one, smul_eq_mul, mul_one, Complex.ofReal_re]

/-- Every possible label gives the specified conditional output. -/
theorem conditional (h : I.ImplementsWithWeights Φ p) (ρ : Density H) (i : ι)
    (hi : 0 < I.probability ρ i) : I.conditional ρ i hi = Φ.map ρ :=
  I.conditional_eq_of_branch_eq_smul ρ i hi (a := p.weights i) (h i ρ.op)

/-- Forgetting the label recovers the target channel. -/
theorem toChannel (h : I.ImplementsWithWeights Φ p) : I.toChannel = Φ := by
  apply QuantumChannel.ext
  apply LinearMap.ext
  intro A
  change (∑ i, I.branch i) A = _
  unfold ImplementsWithWeights at h
  simp only [LinearMap.sum_apply, h, ← Finset.sum_smul, ← Complex.ofReal_sum,
    p.total_of_fintype, Complex.ofReal_one, one_smul]

/-- The recorded output factors into the quantum output and the fixed classical mixture. -/
theorem record_map (h : I.ImplementsWithWeights Φ p) (b : OrthonormalBasis ι ℂ C.state)
    (ρ : Density H) :
    (I.record b).map ρ = (Φ.map ρ).tensor (Density.mixture p.weights p.weights_nonneg
      p.total_of_fintype fun i => Density.pure (UnitState.ofBasis b i)) := by
  apply Density.ext
  unfold ImplementsWithWeights at h
  simp only [QuantumChannel.op_map, record_apply, h, Density.op_tensor, Density.op_mixture,
    Density.op_pure, UnitState.coe_ofBasis, Operator.tensor_sum_right,
    Operator.tensor_smul_left, Operator.tensor_smul_right]

/-- The branch law survives parallel composition, including an untouched reference system. -/
theorem tensorRight (h : I.ImplementsWithWeights Φ p) (Ψ : QuantumChannel R S) :
    (I.tensorRight Ψ).ImplementsWithWeights (Φ.tensor Ψ) p := by
  intro i
  suffices (I.tensorRight Ψ).branch i =
      (p.weights i : ℂ) • (Φ.tensor Ψ).toSuperoperator from
    fun A => LinearMap.congr_fun this A
  apply Operator.tensor_ext
  intro A B
  change Superoperator.tensor (I.branch i) Ψ.toSuperoperator (Operator.tensor A B) =
    (p.weights i : ℂ) •
      Superoperator.tensor Φ.toSuperoperator Ψ.toSuperoperator (Operator.tensor A B)
  rw [Superoperator.tensor_apply, Superoperator.tensor_apply, h, Operator.tensor_smul_left]

end ImplementsWithWeights

end Qudit.Instrument
