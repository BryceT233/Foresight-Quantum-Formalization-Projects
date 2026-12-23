/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Register.Ordered
public import FQFP.QuantumProgram.Circuit.Unitary
public import FQFP.QuantumProgram.Circuit.Structured.Error

/-!
# Straight-line programs on ordered registers

List semantics uses ordered operands and retains global phase.
-/

@[expose] public section

open CategoryTheory Qudit

namespace QuantumProgram.StraightLine

/-- Executing the expanded instruction list agrees with interpreting each block as a program. -/
theorem denote_expand {Gate Target : Type*} {H : Qudit} (act : Target → UnitaryProgram H)
    (emit : Gate → List Target) (c : StructuredCircuit Gate) :
    denote act (c.expand emit) = c.denote (fun g => denote act (emit g)) := by
  simp only [denote, program, UnitaryProgram.toOperator_sequence_map,
    StructuredCircuit.denote_expand]

/-- Local synthesis errors bound the error of the emitted list against the ideal circuit.
The source and target alphabets may differ, and a block may emit any number of gates. -/
theorem denote_expand_error_le {Gate Target : Type*} {H : Qudit} (act : Target → UnitaryProgram H)
    (emit : Gate → List Target) (ideal : Gate → UnitaryProgram H) (δ : Gate → ℝ)
    (h : ∀ g, ‖denote act (emit g) - (ideal g).toOperator‖ ≤ δ g) (c : StructuredCircuit Gate) :
    ‖denote act (c.expand emit) - c.denote (fun g => (ideal g).toOperator)‖ ≤
      c.weightedCost δ := by
  let V := fun g => (program act (emit g)).unitaryOperator
  let U := fun g => (ideal g).unitaryOperator
  rw [denote_expand]
  have he := c.denote_error_le V U δ h
  change ‖(unitary (Operator H)).subtype (c.denote V) -
    (unitary (Operator H)).subtype (c.denote U)‖ ≤ _ at he
  rw [StructuredCircuit.map_denote, StructuredCircuit.map_denote] at he
  exact he

variable {n k : ℕ} {Gate : Type*} {D : Fin n → Qudit}

/-- Execute a local program on an ordered, injective selection of sites. -/
noncomputable def onRegister (D : Fin n → Qudit) (r : Fin k ↪ Fin n)
    (p : UnitaryProgram (tensorMemory (D ∘ r))) : UnitaryProgram (tensorMemory D) :=
  .liftGate (orderedLift D r) p.denoteEnd

/-- Whole-memory embedding of an endomorphism on the sole site of a one-wire instruction. -/
noncomputable def singleSiteLift (D : Fin n → Qudit) (r : Fin 1 ↪ Fin n) :
    End (D (r 0)) →* Operator (tensorMemory D) :=
  (orderedLift D r).toMonoidHom.comp ((endAlgEquiv (tensorMemory (D ∘ r))).toMonoidHom.comp
    (Register.left Register.whole).liftEnd)

/-- Disjoint instructions commute regardless of their gate alphabet. -/
theorem commute_onRegister {l : ℕ} (r : Fin k ↪ Fin n) (s : Fin l ↪ Fin n)
    (hd : ∀ i j, r i ≠ s j) (p : UnitaryProgram (tensorMemory (D ∘ r)))
    (q : UnitaryProgram (tensorMemory (D ∘ s))) :
    Commute (onRegister D r p).toOperator (onRegister D s q).toOperator :=
  commute_orderedLift D r s hd _ _

/-- Replace a segment on an ordered subregister inside a larger instruction list.
The placement of each instruction must implement the same register embedding. -/
theorem denote_replace_onRegister {Local : Type*} (r : Fin k ↪ Fin n)
    (localAct : Local → UnitaryProgram (tensorMemory (D ∘ r)))
    (act : Gate → UnitaryProgram (tensorMemory D)) (place : Local → Gate)
    (hp : ∀ g, (act (place g)).toOperator = orderedLift D r (localAct g).toOperator)
    {xs ys : List Local} (h : denote localAct xs = denote localAct ys) (pre post : List Gate) :
    denote act (pre ++ xs.map place ++ post) = denote act (pre ++ ys.map place ++ post) := by
  apply denote_replace
  have lift := denote_map localAct act place (orderedLift D r).toMonoidHom hp
  exact (lift xs).trans ((congrArg (orderedLift D r) h).trans (lift ys).symm)

variable {operands : Gate → (k : ℕ) × (Fin k ↪ Fin n)}
  (localGate : (g : Gate) → UnitaryProgram (tensorMemory (D ∘ (operands g).2)))

/-- Whole-memory interpretation of a named instruction with its declared operands. -/
noncomputable abbrev instruction (g : Gate) := onRegister D (operands g).2 (localGate g)

end QuantumProgram.StraightLine
