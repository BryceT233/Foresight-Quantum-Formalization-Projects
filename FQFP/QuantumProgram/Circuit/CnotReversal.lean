/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Parametric.Relations
public import FQFP.QuantumProgram.Circuit.StraightLine.Template

/-!
# Reversing a CNOT by a Hadamard basis change

Both gate sets share the matcher and its operator proof. Each Hadamard pair may occur
in either order. The first CNOT touching the leading Hadamard suggests the two-wire
support, but the entire pattern is checked independently of that heuristic.
-/

@[expose] public section

namespace QuantumProgram

open Parametric StraightLine

/-- Recognition and emission of the two primitives needed for a CNOT basis change. -/
structure CnotBasis (G : Type) (n : ℕ) where
  /-- Emit a Hadamard. -/
  h : (Fin 1 ↪ Fin n) → G
  /-- Emit a CNOT. -/
  cx : (Fin 2 ↪ Fin n) → G
  /-- Read the operand of a Hadamard. -/
  readH : G → Option (Fin 1 ↪ Fin n)
  /-- Read the operands of a CNOT. -/
  readCx : G → Option (Fin 2 ↪ Fin n)
  /-- Recognition determines the original Hadamard. -/
  emitH : ∀ {g w}, readH g = some w → h w = g
  /-- Recognition determines the original CNOT. -/
  emitCx : ∀ {g r}, readCx g = some r → cx r = g

namespace CnotBasis

variable {G : Type} {n : ℕ} (b : CnotBasis G n)

/-- Recognize one Hadamard on each operand in either order. -/
def pair (r : Fin 2 ↪ Fin n) (x y : G) : Bool :=
  decide ((b.readH x = some (controlWire r) ∧ b.readH y = some (targetWire r)) ∨
    (b.readH x = some (targetWire r) ∧ b.readH y = some (controlWire r)))

/-- The five-gate template, accepting either order on each side. -/
def reverse? : RewriteRule G
  | x, [y, z, u, v] => do
    let r ← b.readCx z
    if b.pair r x y && b.pair r u v then some [b.cx (reverseWires r)] else none
  | _, _ => none

/-- The canonical order places the two target Hadamards against the CNOT. -/
def block (r : Fin 2 ↪ Fin n) : List G :=
  [b.h (controlWire r), b.h (targetWire r), b.cx r, b.h (targetWire r), b.h (controlWire r)]

private theorem pair_cases {r : Fin 2 ↪ Fin n} {x y : G} (hp : b.pair r x y = true) :
    (b.h (controlWire r) = x ∧ b.h (targetWire r) = y) ∨
    (b.h (targetWire r) = x ∧ b.h (controlWire r) = y) := by
  rcases of_decide_eq_true hp with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact .inl ⟨b.emitH hx, b.emitH hy⟩
  · exact .inr ⟨b.emitH hx, b.emitH hy⟩

private theorem reverse_rel {R : List G → List G → Prop}
    (canonical : ∀ r, R [b.cx (reverseWires r)] (b.block r))
    (swap : ∀ r pre post ys,
      R ys (pre ++ [b.h (controlWire r), b.h (targetWire r)] ++ post) ↔
      R ys (pre ++ [b.h (targetWire r), b.h (controlWire r)] ++ post))
    (g : G) (xs ys : List G) (hit : b.reverse? g xs = some ys) : R ys (g :: xs) := by
  unfold reverse? at hit
  split at hit
  · obtain ⟨r, hr, he⟩ := Option.bind_eq_some_iff.mp hit
    obtain rfl := b.emitCx hr
    split at he
    · obtain rfl := Option.some.inj he
      obtain ⟨p, q⟩ := Bool.and_eq_true_iff.mp ‹_›
      rcases b.pair_cases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases b.pair_cases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (swap r [b.h (controlWire r), b.h (targetWire r), b.cx r] [] _).mpr (canonical r)
      · exact canonical r
      · exact (swap r [] [b.cx r, b.h (controlWire r), b.h (targetWire r)] _).mp
          ((swap r [b.h (controlWire r), b.h (targetWire r), b.cx r] [] _).mpr (canonical r))
      · exact (swap r [] [b.cx r, b.h (targetWire r), b.h (controlWire r)] _).mp (canonical r)
    · contradiction
  · contradiction

/-- The first CNOT sharing the leading wire determines which gates to collect. -/
def select (touch : G → G → Bool) (g : G) (xs : List G) : G → Bool :=
  match xs.findSome? (fun z => if touch g z then b.readCx z else none) with
  | some r => touch (b.cx r)
  | none => fun _ => true

/-- Seek a basis change through independent instructions. -/
def rewrite (touch pass : G → G → Bool) : RewriteRule G := fun g xs =>
  match b.readH g, xs with
  | some _, _ :: _ :: _ :: _ :: _ =>
    b.reverse?.across 4 (fun _ => b.select touch g xs) pass g xs
  | _, _ => none

private theorem rewrite_hit {touch pass : G → G → Bool} {g : G} {xs ys : List G}
    (hit : b.rewrite touch pass g xs = some ys) :
    b.reverse?.across 4 (fun _ => b.select touch g xs) pass g xs = some ys := by
  unfold rewrite at hit
  split at hit
  · exact hit
  · contradiction

/-- Exact direction reversal with the same marked-gate count bound in either gate set. -/
theorem rewrite_spec {act : G → UnitaryProgram (qubitMemory n)} {counted : G → Bool}
    {touch pass : G → G → Bool}
    (hh : ∀ w, (act (b.h w)).toOperator = (Instruction.h w).program.toOperator)
    (hc : ∀ r, (act (b.cx r)).toOperator = (Instruction.cnot r).program.toOperator)
    (cost : ∀ r, counted (b.cx (reverseWires r)) = counted (b.cx r))
    (comm : ∀ {g h}, pass g h = true → Commute (act g).toOperator (act h).toOperator)
    (g : G) (xs ys : List G) (hit : b.rewrite touch pass g xs = some ys) :
    RefinesCost act counted ys (g :: xs) := by
  refine RewriteRule.across_spec (b.reverse_rel ?_ ?_) (@comm) g xs ys (b.rewrite_hit hit)
  · intro r
    refine ⟨?_, by simp [block], ?_⟩
    · have h := denote_cz_reverse r
      simp only [Parametric.denote, StraightLine.denote_cons, StraightLine.denote_nil,
        one_mul] at h
      simp only [block, StraightLine.denote_cons, StraightLine.denote_nil, one_mul, hh, hc]
      rw [mul_assoc _ _ (Instruction.cnot r).program.toOperator,
        mul_assoc _ (_ * _) (Instruction.h (targetWire r)).program.toOperator,
        h, ← mul_assoc, ← mul_assoc, hadamard_mul_self, one_mul, mul_assoc,
        hadamard_mul_self, mul_one]
    · simp only [block, List.countP_cons, List.countP_nil, cost]
      lia
  · intro r pre post out
    have hcmt : Commute (act (b.h (controlWire r))).toOperator
        (act (b.h (targetWire r))).toOperator := by
      rw [hh, hh]
      exact StraightLine.commute_onRegister (D := fun _ => Qudit.Qubit)
        (controlWire r) (targetWire r) (by
          intro i j
          fin_cases i
          fin_cases j
          exact r.injective.ne (by decide : (0 : Fin 2) ≠ 1)) _ _
    have perm := ((List.Perm.swap (b.h (targetWire r)) (b.h (controlWire r)) []).append_left
      pre).append_right post
    have eq := StraightLine.denote_replace act (StraightLine.denote_swap_cons act hcmt []) pre post
    exact ⟨fun h => h.trans (.of_perm perm eq), fun h => h.trans (.of_perm perm.symm eq.symm)⟩

/-- A direction-dependent price must cover the reversed CNOT with the original five gates. -/
theorem rewrite_cost (price : G → ℕ) {touch pass : G → G → Bool}
    (bound : ∀ r, price (b.cx (reverseWires r)) ≤ weightedCost price (b.block r))
    (g : G) (xs ys : List G) (hit : b.rewrite touch pass g xs = some ys) :
    weightedCost price ys ≤ weightedCost price (g :: xs) := by
  refine RewriteRule.weightedCost_across_le price
    (b.reverse_rel (R := fun us vs => weightedCost price us ≤ weightedCost price vs) ?_ ?_)
    g xs ys (b.rewrite_hit hit)
  · intro r
    rw [weightedCost_singleton]
    exact bound r
  · intro r pre post out
    simp only [weightedCost_append, weightedCost_pair, add_comm (price (b.h (controlWire r)))]

end CnotBasis
end QuantumProgram
