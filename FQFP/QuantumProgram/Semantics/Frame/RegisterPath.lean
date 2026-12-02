/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Program/LocalConjugation.lean (liftSO_conj_liftF, conj_regLift_conj, mapSO_initLift_conj)
Qhl/Program/KrausFrame.lean (frame obligations for local program primitives)

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Register.Locality
public import FQFP.QuantumProgram.Semantics.Frame.Kraus

/-!
# Kraus frames for tensor register paths

Disjoint register paths give frame properties for local commands.
-/

@[expose] public section

open CategoryTheory Qudit

namespace QuantumProgram.Command.KrausFrame

variable {S Cell : Type*} {H : Qudit} {A B : S → Qudit}
    {q : (σ : S) → Register H (B σ)} (K : (σ : S) → Operator (B σ))

/-- Disjointness at each store gives the channel frame, including for local replacement. -/
theorem liftChannel {p : (σ : S) → Register H (A σ)} (Φ : (σ : S) → QuantumChannel (A σ) (A σ))
    (h : ∀ σ, (p σ).Disjoint (q σ)) :
    (channel (Cell := Cell) (fun σ => (p σ).liftChannel (Φ σ))).KrausFrame
      (fun σ => (q σ).liftOperator (K σ)) := by
  intro σ
  rw [Register.liftChannel_toSuperoperator]
  exact (h σ).commute_conjugate _ _

/-- A local unitary supplies its frame from disjointness on each executable store. -/
theorem gateHom {k : ℕ} (r : S → Fin k → Cell)
    (p : ∀ σ, Function.Injective (r σ) → Register H (A σ))
    (U : ∀ σ, Function.Injective (r σ) → (A σ ⟶ A σ)) [∀ σ hi, DaggerCategory.IsUnitary (U σ hi)]
    (h : ∀ σ hi, (p σ hi).Disjoint (q σ)) :
    (checkedGlobalUnitary r (fun σ hi => .gateHom (p σ hi) (U σ hi))).KrausFrame
      (fun σ => (q σ).liftOperator (K σ)) := by
  intro σ hi
  change Function.Commute (Superoperator.conjugate ((p σ hi).liftHom (U σ hi)).hom) _
  rw [← Register.liftOperator_hom, Register.conjugate_liftOperator]
  exact (h σ hi).commute_conjugate _ _

/-- Every outcome of a disjoint local instrument preserves the frame if its write-back does. -/
theorem liftInstrument {k m : ℕ} (r : S → Fin k → Cell)
    (p : ∀ σ, Function.Injective (r σ) → Register H (A σ))
    (I : ∀ σ, Function.Injective (r σ) → Instrument (A σ) (A σ) (Fin m)) (upd : Fin m → S → S)
    (h : ∀ σ hi, (p σ hi).Disjoint (q σ))
    (hw : ∀ i σ, (q (upd i σ)).liftOperator (K (upd i σ)) = (q σ).liftOperator (K σ)) :
    (checkedGlobalMeasure r (fun σ hi => (p σ hi).liftInstrument (I σ hi)) upd).KrausFrame
      (fun σ => (q σ).liftOperator (K σ)) := by
  refine ⟨?_, hw⟩
  intro σ hi i
  rw [Register.liftInstrument_branch]
  exact (h σ hi).commute_conjugate _ _

end QuantumProgram.Command.KrausFrame
