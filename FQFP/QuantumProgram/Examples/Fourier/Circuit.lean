/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl sources for the reversal loop, its composition with the Fourier stages,
the Fourier operator and the basis-input circuit triple.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Register/Fourier.lean
Qhl/Examples/QFTTriple.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Circuit.Fourier.Amplitude
public import FQFP.QuantumProgram.Examples.Fourier.Iteration

/-!
# The Fourier circuit with final wire reversal

After the Fourier stages, a counted loop swaps pairs from the outside in.
The reversal rule works for any product of qubit states. Composing the two loops
places the phase of the suffix beginning at wire `i.rev` on output wire `i`.

The output factors of the counted Fourier circuit give the normalized, positive-exponent
discrete Fourier transform in big-endian order. The integer prefix discarded by each
suffix angle contributes only whole turns to its phase.
-/

@[expose] public section

open Qudit Complex

namespace QuantumProgram.FourierIteration

noncomputable section

section

variable (n : ℕ) [NeZero n]

/-- Exchange the wire selected by the stage counter with its mirror image. -/
def mirrorSwap : Command Store (Fin n) (Memory n) :=
  .checkedGlobalUnitary (fun σ => ![control n σ.1, (control n σ.1).rev])
    (fun σ _ => mirrorGate n σ.1)

/-- Reverse wire order by counting from zero to half the register width. -/
def reversal : Command Store (Fin n) (Memory n) :=
  .counted stageCounter (fun _ => n / 2) (mirrorSwap n)

/-- The Fourier stages followed by the counted SWAP network. -/
def circuit : Command Store (Fin n) (Memory n) := (iteration n).seq (reversal n)

end

variable {n : ℕ} [NeZero n]

/-- The mirror wires are distinct at every iteration of the reversal loop. -/
theorem swap_injective {σ : Store} (hk : σ.1 < n / 2) :
    Function.Injective ![control n σ.1, (control n σ.1).rev] := by
  have hc : (control n σ.1).val = σ.1 := Nat.mod_eq_of_lt (by lia)
  have hne : control n σ.1 ≠ (control n σ.1).rev := by
    intro h
    have he := congrArg Fin.val h
    rw [Fin.val_rev, hc] at he
    lia
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

/-- The counted reversal reverses every product input and records its exact exit counter. -/
theorem sourceDeriv_reversal (v : Fin n → UnitState Qubit) :
    SourceDerivTot (Store := Store) (H := Memory n)
      (.ofEffect (Assertion.pure (product v)) fun _ => True) (reversal n)
      (.ofEffect (Assertion.pure (product (v ∘ Fin.rev))) fun σ => σ.1 = n / 2) := by
  let J := fun k => Assertion.pure (Store := Store) (product (reversalFactors v k))
  have d : SourceDerivTot (.ofEffect (J 0) fun _ => True) (reversal n)
      (.ofEffect (J (n / 2)) fun σ => True ∧ σ.1 = n / 2) := by
    apply SourceDerivTot.countedFamily stageCounter (fun _ => n / 2) (fun _ => True)
      (fun _ _ => Iff.rfl) (fun _ _ => rfl) J (fun _ _ _ => rfl) (mirrorSwap n)
    · apply SourceDerivTot.unitary_pure (Store := Store) (k := 2) _ _
        (fun σ => product (reversalFactors v σ.1)) (fun σ => product (reversalFactors v (σ.1 + 1)))
        (fun _ h => swap_injective h.2)
      intro σ h
      exact mirrorGate_product v h.2
    · exact fun _ => SourceDerivTot.unitary_identity _ _ _ (fun _ h => swap_injective h.2.1)
  simp only [J, reversalFactors_zero, reversalFactors_full] at d
  exact .conseq (fun _ h => ⟨h, le_rfl⟩) d (fun _ h => ⟨h.2, le_rfl⟩)

variable (x : Fin n → Fin 2)

/-- On a basis input the full circuit leaves the suffix phases in reverse wire order. -/
theorem sourceDeriv_circuit :
    SourceDerivTot (.ofEffect (Assertion.pure (product fun i => UnitState.ofBasis (ZBasis 2)
      (x i))) fun _ => True) (circuit n)
      (.ofEffect (Assertion.pure (product fun i => Qubit.phaseState (suffixAngle x i.rev)))
        fun σ => σ.1 = n / 2) := by
  have d := sourceDeriv_iteration x
  rw [stageState_zero, stageState_full] at d
  apply SourceDerivTot.seq d
  refine .conseq ?_ (sourceDeriv_reversal fun i => Qubit.phaseState (suffixAngle x i)) ?_
  · exact fun _ _ => ⟨trivial, le_rfl⟩
  · exact fun _ h => ⟨h, le_rfl⟩

/-- Semantic total correctness of the Fourier circuit in product form. -/
theorem validTot_circuit :
    validTot (Assertion.pure (product fun i => UnitState.ofBasis (ZBasis 2) (x i))) (circuit n)
      ((Assertion.pure (product fun i => Qubit.phaseState (suffixAngle x i.rev))).mask
        fun σ => σ.1 = n / 2) := by
  have d := (sourceDeriv_circuit x).sound
  rw [CQAssertion.toAssn_ofEffect_true] at d
  exact d

/-! ## Computational basis amplitudes -/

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
