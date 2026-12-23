/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/PhaseEstimationSuperposition.lean: joint phase and eigenstate readout.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.PhaseEstimation.Readout
public import FQFP.CQM.Qudit.Measurement.Joint

/-! # Joint readout of an inverse Fourier register and its eigenstate label -/

@[expose] public noncomputable section

open scoped TauCeti.DaggerCategory

open CategoryTheory MonoidalCategory DaggerCategory Qudit
open scoped TensorProduct

namespace QuantumProgram.PhaseEstimation

open FourierIteration

variable {H : Qudit} {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m]

/-- Joint probability for an eigenstate label and a phase word after the inverse QFT. -/
theorem joint_readout (b : OrthonormalBasis ι ℂ H.state) (a : ι → ℂ) (φ : ι → ℝ)
    (ψ : UnitState (Memory m ⊗ H))
    (hψ : ψ.val = ∑ j, a j •
      ((UnitState.map (qftGate m)† (eigenRegister m (φ j))).val ⊗ₜ[ℂ] b j))
    (y : Fin m → Fin 2) (k : ι) :
    ((POVM.ofBasis (registerBasis (ZBasis 2) m)).tensor (POVM.ofBasis b)).probability
      (Density.pure ψ) (y, k) = ‖a k‖ ^ 2 * readout (2 ^ m) (φ k) (binaryValue y) := by
  rw [POVM.probability_tensor_ofBasis _ b a
    (fun j => UnitState.map (qftGate m)† (eigenRegister m (φ j))) ψ hψ, inverseGate_probability]

end QuantumProgram.PhaseEstimation
