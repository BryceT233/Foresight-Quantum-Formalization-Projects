/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for Fourier state amplitudes and the basis-input circuit triple.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Register/Fourier.lean
Qhl/Examples/QFTTriple.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Circuit.Fourier.Amplitude
public import FQFP.QuantumProgram.Examples.Fourier.Circuit

/-!
# Computational basis amplitudes of the Fourier circuit

The output factors of the counted Fourier circuit give the normalized, positive-exponent
discrete Fourier transform in big-endian order. The integer prefix discarded by each
suffix angle contributes only whole turns to its phase.
-/

@[expose] public section

open Qudit Complex

namespace QuantumProgram.FourierIteration

noncomputable section

variable {n : ℕ} [NeZero n] (x : Fin n → Fin 2)

/-- Source total correctness with the normalized DFT state as the postcondition. -/
theorem sourceDeriv_fourierState :
    SourceDerivTot (.ofEffect (Assertion.pure (product fun i => UnitState.ofBasis (ZBasis 2)
      (x i))) fun _ => True) (circuit n) (.ofEffect (Assertion.pure (fourierState x))
        fun _ => True) :=
  .conseq (fun _ h => ⟨h, le_rfl⟩) (sourceDeriv_circuit x) (fun _ _ => ⟨trivial, le_rfl⟩)

/-- The counted circuit derives the Fourier triple on every computational basis input. -/
theorem derivTot_fourierState :
    DerivTot (Assertion.pure (product fun i => UnitState.ofBasis (ZBasis 2) (x i))) (circuit n)
      (Assertion.pure (fourierState x)) := by
  simpa only [CQAssertion.toAssn_ofEffect_true] using (sourceDeriv_fourierState x).toDerivTot

/-- The Fourier triple holds for every initial classical store. -/
theorem validTot_fourierState :
    validTot (Assertion.pure (product fun i => UnitState.ofBasis (ZBasis 2) (x i))) (circuit n)
      (Assertion.pure (fourierState x)) :=
  (derivTot_fourierState x).sound

end

end QuantumProgram.FourierIteration
