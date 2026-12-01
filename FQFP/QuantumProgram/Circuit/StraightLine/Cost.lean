/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Additive costs of straight-line circuits

Prices are attached to instructions, so a price may depend on gate parameters and placement.
-/

@[expose] public section

namespace QuantumProgram.StraightLine

variable {Gate : Type*}

/-- Total price of the instructions in execution order. -/
def weightedCost {R : Type*} [AddMonoid R] (price : Gate → R) (xs : List Gate) : R :=
  (xs.map price).sum

/-- The first instruction contributes its price to the cost of the tail. -/
theorem weightedCost_cons {R : Type*} [AddMonoid R] (price : Gate → R) (g : Gate)
    (xs : List Gate) : weightedCost price (g :: xs) = price g + weightedCost price xs := rfl

/-- Concatenating two instruction lists adds their costs. -/
theorem weightedCost_append {R : Type*} [AddMonoid R] (price : Gate → R) (xs ys : List Gate) :
    weightedCost price (xs ++ ys) = weightedCost price xs + weightedCost price ys := by
  simp [weightedCost]

/-- Charging only the selected instructions adds one copy of the price per selected instruction. -/
theorem weightedCost_indicator {R : Type*} [AddMonoid R] (select : Gate → Bool) (price : R)
    (xs : List Gate) : weightedCost (fun g => if select g then price else 0) xs =
      xs.countP select • price := by
  induction xs with
  | nil => simp [weightedCost]
  | cons g xs ih =>
    cases hs : select g <;> simp [weightedCost_cons, hs, ih, succ_nsmul']

/-- Charging a base price to every gate and a surcharge to selected gates recovers the
corresponding linear combination of length and gate count. -/
theorem weightedCost_base_add_indicator (select : Gate → Bool) (base extra : ℕ)
    (xs : List Gate) :
    weightedCost (fun g => base + if select g then extra else 0) xs =
      base * xs.length + extra * xs.countP select := by
  rw [weightedCost, List.sum_map_add]
  change (xs.map fun _ => base).sum + weightedCost (fun g => if select g then extra else 0) xs = _
  rw [weightedCost_indicator]
  simp [List.map_const', Nat.mul_comm]

/-- An insertion pass preserves a price bound when each insertion respects its local budget. -/
theorem weightedCost_foldr_le (price : Gate → ℕ) {step : Gate → List Gate → List Gate}
    (hstep : ∀ g xs, weightedCost price (step g xs) ≤ price g + weightedCost price xs)
    (xs : List Gate) : weightedCost price (xs.foldr step []) ≤ weightedCost price xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons g xs ih => exact Nat.le_trans (hstep g _) (Nat.add_le_add_left ih _)

end QuantumProgram.StraightLine
