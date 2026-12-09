/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Semantics.Precondition.Weakest

/-!
# Dynamic replacements with restricted inputs and observations

Input operators test the trace pairing, including off-diagonal coherences. The observation
predicate describes which final classical and quantum effects a continuation can distinguish.
-/

@[expose] public section

open Qudit

namespace QuantumProgram

variable {Store Cell : Type*} {H : Qudit}

/-- Two effects have identical trace pairings on the specified store-indexed input operators. -/
def Assertion.AgreeOn (inputs : Store → Operator H → Prop) (A B : Assertion Store H) : Prop :=
  ∀ σ ρ, inputs σ ρ → ((A σ).val * ρ).trace = ((B σ).val * ρ).trace

/-- Agreement on generating operators extends to every operator in their linear span. -/
theorem Assertion.AgreeOn.span {inputs : Store → Operator H → Prop} {A B : Assertion Store H}
    (h : Assertion.AgreeOn inputs A B) :
    Assertion.AgreeOn (fun σ ρ => ρ ∈ Submodule.span ℂ {X | inputs σ X}) A B := by
  intro σ ρ hρ
  let pair (E : Operator H) := (LinearMap.trace ℂ H.state).comp (LinearMap.mulLeft ℂ E)
  exact LinearMap.eqOn_span (f := pair (A σ)) (g := pair (B σ)) (fun _ hx => h σ _ hx) hρ

/-- A source-level replacement whose compiled semantics agree on admissible inputs
for every visible postcondition. -/
structure ConditionalReplacement {Circuit : Type*} (compile : Circuit → Command Store Cell H)
    (inputs : Store → Operator H → Prop) (visible : Assertion Store H → Prop) (source : Circuit)
    where
  /-- Circuit emitted at this site. -/
  circuit : Circuit
  /-- Observable equivalence after compilation. -/
  sound : ∀ A, visible A → Assertion.AgreeOn inputs (wp (compile circuit) A) (wp (compile source) A)

/-- Insert a certified replacement between a prefix establishing its input condition and
a suffix whose pulled-back observation satisfies its visibility condition. -/
theorem ConditionalReplacement.inContext {Circuit : Type*}
    {compile : Circuit → Command Store Cell H}
    {inputs entry : Store → Operator H → Prop} {visible : Assertion Store H → Prop} {source}
    (r : ConditionalReplacement compile inputs visible source)
    (pre post : Command Store Cell H) (B : Assertion Store H)
    (establishes : ∀ A A', Assertion.AgreeOn inputs A A' →
      Assertion.AgreeOn entry (wp pre A) (wp pre A')) (observes : visible (wp post B)) :
    Assertion.AgreeOn entry (wp (pre.seq ((compile r.circuit).seq post)) B)
      (wp (pre.seq ((compile source).seq post)) B) := by
  simp only [wp_seq]
  exact establishes _ _ (r.sound _ observes)

end QuantumProgram
