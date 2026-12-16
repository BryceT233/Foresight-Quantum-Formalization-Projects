/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine.Rewrite
public import FQFP.QuantumProgram.Circuit.StraightLine.Depth

/-!
# Certified passes on circuits

The relation compares the output to the input. Depth acceptance uses the schedule of the
entire input, so it also applies to passes that change which wires a block occupies.
-/

@[expose] public section

namespace QuantumProgram

/-- A transformation with a certificate for every input. -/
structure Pass (α : Type*) (R : α → α → Prop) where
  /-- Transform an input. -/
  run : α → α
  /-- The output satisfies the pass specification relative to the input. -/
  sound : ∀ x, R (run x) x

namespace Pass

variable {α : Type*} {R S T : α → α → Prop}

/-- Compose transformations using the composition law for their specifications. -/
def andThen (p : Pass α R) (q : Pass α S)
    (combine : ∀ {x y z}, S z y → R y x → T z x) : Pass α T :=
  ⟨fun x => q.run (p.run x), fun x => combine (q.sound _) (p.sound x)⟩

/-- Retain the same algorithm with a weaker guarantee. -/
def weaken (p : Pass α R) (h : ∀ {x y}, R y x → S y x) : Pass α S :=
  ⟨p.run, fun x => h (p.sound x)⟩

/-- Check any natural-valued cost on the complete output. For example, using
`StraightLine.weightedCost price` protects a caller with direction-dependent CNOT prices
without requiring a rule-by-rule proof. -/
def withCost (p : Pass α R) (cost : α → ℕ) (fallback : ∀ xs, R xs xs) :
    Pass α (fun ys xs => R ys xs ∧ cost ys ≤ cost xs) where
  run xs :=
    let ys := p.run xs
    if cost ys ≤ cost xs then ys else xs
  sound xs := by
    dsimp only
    split
    · exact ⟨p.sound xs, ‹_›⟩
    · exact ⟨fallback xs, le_rfl⟩

/-- Accept the candidate if its complete unit-duration schedule fits the original depth. -/
def withDepth {G : Type*} {n : ℕ} {R : List G → List G → Prop}
    (p : Pass (List G) R) (operands : G → (k : ℕ) × (Fin k ↪ Fin n))
    (fallback : ∀ xs, R xs xs) : Pass (List G) (fun ys xs =>
      R ys xs ∧ StraightLine.depth operands ys ≤ StraightLine.depth operands xs) :=
  p.withCost (StraightLine.depth operands) fallback

end Pass
end QuantumProgram
