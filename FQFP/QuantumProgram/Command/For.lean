/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Program/For.lean: the finite sequential fold and its empty and nonempty equations.

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Command.Basic

/-!
# Finite sequential iteration

A list of indexed commands runs from left to right using sequential composition.
-/

@[expose] public section

open Qudit

namespace QuantumProgram

variable {ι Store Cell : Type*} {H : Qudit}

/-- Sequence the indexed commands from left to right, ending with skip. -/
def Command.forList (l : List ι) (body : ι → Command Store Cell H) : Command Store Cell H :=
  l.foldr (fun i rest => (body i).seq rest) .skip

/-- The empty iteration performs a skip. -/
@[simp] theorem Command.forList_nil (body : ι → Command Store Cell H) :
    forList [] body = .skip := rfl

/-- A nonempty iteration executes its head before its tail. -/
@[simp] theorem Command.forList_cons (i : ι) (l : List ι) (body : ι → Command Store Cell H) :
    forList (i :: l) body = (body i).seq (forList l body) := rfl

/-- A finite iteration preserves a parameter exactly when every visited command does. -/
theorem Command.forList_preservesParameters_iff {P : Type*} (l : List ι)
    (body : ι → Command Store Cell H) (read : Store → P) :
    (forList l body).PreservesParameters read ↔ ∀ i ∈ l, (body i).PreservesParameters read := by
  induction l with
  | nil => simp [PreservesParameters]
  | cons i l ih => simp [PreservesParameters, ih]

/-- Relate a command sequence to a right fold over the same list by checking each entry. -/
theorem Command.forList_foldr_rel {β : Type*} (l : List ι) {body : ι → Command Store Cell H}
    {step : ι → β → β} {init : β} {r : Command Store Cell H → β → Prop}
    (hnil : r .skip init)
    (hcons : ∀ i ∈ l, ∀ p a, r p a → r ((body i).seq p) (step i a)) :
    r (.forList l body) (l.foldr step init) :=
  List.foldr_rel (r := r) hnil hcons

/-- An interpretation of skip and sequential composition interprets the list by a right fold. -/
theorem Command.forList_foldr_hom {β : Type*} (l : List ι) {body : ι → Command Store Cell H}
    (f : Command Store Cell H → β) {step : ι → β → β} {init : β}
    (hskip : f .skip = init) (hseq : ∀ i p, f ((body i).seq p) = step i (f p)) :
    f (.forList l body) = l.foldr step init := by
  rw [← hskip]
  exact (List.foldr_hom f fun i p => (hseq i p).symm).symm

/-- A specification that adds the price of each command uses their sum for the whole list. -/
theorem Command.forList_sum_rel {β : Type*} [Add β] [Zero β] (l : List ι)
    {body : ι → Command Store Cell H} {price : ι → β} {r : Command Store Cell H → β → Prop}
    (hnil : r .skip 0)
    (hcons : ∀ i ∈ l, ∀ p a, r p a → r ((body i).seq p) (price i + a)) :
    r (.forList l body) (l.map price).sum := by
  rw [List.sum_eq_foldr, List.foldr_map]
  exact forList_foldr_rel l hnil hcons

end QuantumProgram
