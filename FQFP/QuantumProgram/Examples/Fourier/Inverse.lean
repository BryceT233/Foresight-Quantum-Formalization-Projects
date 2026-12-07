/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for the inverse circuit operator and phase readout.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Examples/InverseQFTTriple.lean
Qhl/Register/Fourier.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Circuit.Fourier.Inverse
public import FQFP.QuantumProgram.Examples.Fourier.Arbitrary

/-!
# The inverse Fourier circuit

The mirror network runs first. Stage `k` of the inverse visits forward stage
`n - 1 - k`, undoing its rungs from last to first with negative angles before
applying Hadamard. Both counters increase, as in the forward program.
-/

@[expose] public section

open CategoryTheory DaggerCategory Qudit

namespace QuantumProgram

noncomputable section

namespace InverseFourier

open FourierIteration

/-- The inverse DFT applied as one gate on the complete register. -/
def wholeGate (n : ℕ) : Command Unit (Fin n) (Memory n) :=
  .checkedGlobalUnitary (fun _ => id) (fun _ _ => .gateHom .whole (qftGate n)†)

/-- The whole-register inverse gate recovers any unit vector from its DFT, even at width zero. -/
theorem sourceDeriv_wholeGate {n : ℕ} (v : UnitState (Memory n)) :
    SourceDerivTot (.ofEffect (Assertion.pure (UnitState.map (qftGate n) v)) fun _ => True)
      (wholeGate n) (.ofEffect (Assertion.pure v) fun _ => True) :=
  SourceDerivTot.unitary_pure _ _ (fun _ => UnitState.map (qftGate n) v) (fun _ => v)
    (fun _ _ => Function.injective_id) (fun _ _ => hom_adjoint_apply_of_isIsometry (qftGate n) v)

/-- Total correctness of the single-gate inverse on an arbitrary transformed unit vector. -/
theorem validTot_wholeGate {n : ℕ} (v : UnitState (Memory n)) :
    validTot (Assertion.pure (UnitState.map (qftGate n) v)) (wholeGate n) (Assertion.pure v) := by
  simpa only [CQAssertion.toAssn_ofEffect_true] using (sourceDeriv_wholeGate v).sound

variable (n : ℕ) [NeZero n]

/-- Run one negative-angle rung on the two counter-selected wires. -/
def inverseRung : Command Store (Fin n) (Memory n) :=
  .checkedGlobalUnitary (fun σ => ![control n (n - 1 - σ.1), control n (n - 1 - σ.2)])
    (fun σ _ => inverseRungGate n σ.1 σ.2)

/-- Undo the current stage's ladder using the stage counter as the inner bound. -/
def inverseLadder : Command Store (Fin n) (Memory n) :=
  .counted rungCounter Prod.fst (inverseRung n)

/-- Hadamard on the stage head counted from the right. -/
def inverseHadamard : Command Store (Fin n) (Memory n) :=
  .checkedGlobalUnitary (fun σ (_ : Fin 1) => control n (n - 1 - σ.1))
    (fun σ _ => hadamardGate n (n - 1 - σ.1))

/-- Undo all stages, starting on the rightmost wire. -/
def inverseIteration : Command Store (Fin n) (Memory n) :=
  .counted stageCounter (fun _ => n) ((inverseLadder n).seq (inverseHadamard n))

/-- The counted inverse circuit reuses the forward mirror network before undoing the stages. -/
def inverseCircuit : Command Store (Fin n) (Memory n) := (reversal n).seq (inverseIteration n)

end InverseFourier

end

end QuantumProgram
