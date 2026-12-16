/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for validity of the primitive command rules.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Logic/Assertion.lean
Qhl/Logic/Soundness.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Semantics.Precondition.Weakest

/-! # Total correctness rules for primitive commands -/

@[expose] public section

open Qudit

namespace QuantumProgram

variable {Store Cell : Type*} {H : Qudit}

/-- Skipping a step preserves every assertion. -/
theorem validTot_skip (A : Assertion Store H) : validTot A (.skip : Command Store Cell H) A :=
  validTot_iff_le_wp.mpr (wp_skip A).ge

/-- Assignment acts on the store argument of the postcondition. -/
theorem validTot_assign (f : Store → Store) (A : Assertion Store H) :
    validTot (A ∘ f) (.assign f : Command Store Cell H) A :=
  validTot_iff_le_wp.mpr (wp_assign f A).ge

/-- The channel dual computes the post-expectation of the single output. -/
theorem validTot_channel (f : Store → QuantumChannel H H) (A : Assertion Store H) :
    validTot (A.channelPre f) (.channel f : Command Store Cell H) A :=
  validTot_iff_le_wp.mpr (wp_channel f A).ge

/-- The unitary backward assertion is totally valid, including at repeated register cells. -/
theorem validTot_unitary {k : ℕ} (r : Store → Fin k → Cell)
    (U : ∀ σ, Function.Injective (r σ) → UnitaryProgram H) (A : Assertion Store H) :
    validTot (A.unitaryPre r U) (.checkedGlobalUnitary r U) A :=
  validTot_iff_le_wp.mpr (wp_unitary r U A).ge

/-- Each instrument branch pairs with the effect at that branch's updated store. -/
theorem validTot_measure {k m : ℕ} (r : Store → Fin k → Cell)
    (I : ∀ σ, Function.Injective (r σ) → Instrument H H (Fin m)) (upd : Fin m → Store → Store)
    (A : Assertion Store H) :
    validTot (A.measurePre r I upd) (.checkedGlobalMeasure r I upd) A :=
  validTot_iff_le_wp.mpr (wp_measure r I upd A).ge

end QuantumProgram
