/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine.Depth

/-!
# Connectivity of ordered gate operands

A primitive requires a directed edge from each earlier operand to each later one.
Thus scalar and one-wire gates are unrestricted, a controlled gate uses the control-to-target
edge, and a larger primitive requires all pairs. Apply this test after decomposing macros.
-/

@[expose] public section

namespace QuantumProgram.StraightLine

variable {Gate Gate' : Type*} {n m : ℕ}
  (operands : Gate → (k : ℕ) × (Fin k ↪ Fin n)) (adj : Fin n → Fin n → Prop)

/-- The circuit uses only the allowed pairs, in operand order. -/
def RespectsConnectivity (xs : List Gate) : Prop :=
  ∀ g ∈ xs, ∀ i j, i < j → adj ((operands g).2 i) ((operands g).2 j)

instance [DecidableRel adj] (xs : List Gate) :
    Decidable (RespectsConnectivity operands adj xs) := by
  unfold RespectsConnectivity
  infer_instance

variable {operands adj} {xs ys : List Gate}

theorem respectsConnectivity_append :
    RespectsConnectivity operands adj (xs ++ ys) ↔
      RespectsConnectivity operands adj xs ∧ RespectsConnectivity operands adj ys := by
  simp only [RespectsConnectivity, List.forall_mem_append]

/-- Every occurrence must pass, even when a block is used with several placements. -/
theorem respectsConnectivity_flatMap {α : Type*} {l : List α} {emit : α → List Gate} :
    RespectsConnectivity operands adj (l.flatMap emit) ↔
      ∀ a ∈ l, RespectsConnectivity operands adj (emit a) := by
  constructor
  · exact fun h a ha g hg => h g (List.mem_flatMap.mpr ⟨a, ha, hg⟩)
  · intro h g hg
    obtain ⟨a, ha, hg⟩ := List.mem_flatMap.mp hg
    exact h a ha g hg

/-- Check the logical circuit against physical adjacency pulled back along its placement.
The operand equality records that the emitter preserves both arity and order. -/
theorem respectsConnectivity_map_iff
    (operands' : Gate' → (k : ℕ) × (Fin k ↪ Fin m)) (adj' : Fin m → Fin m → Prop)
    (r : Fin n ↪ Fin m) (emit : Gate → Gate')
    (h : ∀ g, operands' (emit g) = ⟨(operands g).1, (operands g).2.trans r⟩) :
    RespectsConnectivity operands' adj' (xs.map emit) ↔
      RespectsConnectivity operands (fun i j => adj' (r i) (r j)) xs := by
  simp only [RespectsConnectivity, List.forall_mem_map]
  refine forall_congr' fun g => forall_congr' fun _ => ?_
  rw [h]
  rfl

/-- A placement preserving the required directed edges preserves legality. -/
theorem RespectsConnectivity.map (hx : RespectsConnectivity operands adj xs)
    {operands' : Gate' → (k : ℕ) × (Fin k ↪ Fin m)} {adj' : Fin m → Fin m → Prop}
    (r : Fin n ↪ Fin m) {emit : Gate → Gate'}
    (h : ∀ g, operands' (emit g) = ⟨(operands g).1, (operands g).2.trans r⟩)
    (hr : ∀ i j, adj i j → adj' (r i) (r j)) :
    RespectsConnectivity operands' adj' (xs.map emit) :=
  (respectsConnectivity_map_iff operands' adj' r emit h).2 fun g hg i j hij =>
    hr _ _ (hx g hg i j hij)

end QuantumProgram.StraightLine
