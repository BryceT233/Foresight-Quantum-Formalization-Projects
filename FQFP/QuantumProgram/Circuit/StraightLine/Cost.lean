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

/-- Accumulating each instruction price adds the total cost to the initial balance. -/
theorem foldl_add_weightedCost {R : Type*} [AddMonoid R] (price : Gate → R)
    (xs : List Gate) (initial : R) :
    xs.foldl (fun cost g => cost + price g) initial = initial + weightedCost price xs := by
  rw [← List.foldl_map (f := price) (g := (· + ·)), weightedCost, List.sum_eq_foldr]
  exact List.foldl_eq_apply_foldr

/-- Compute the total price in execution order in one pass without allocating a list of prices. -/
def weightedCostTR {R : Type*} [AddMonoid R] (price : Gate → R) (xs : List Gate) : R :=
  xs.foldl (fun cost g => cost + price g) 0

/-- Compiled code computes weighted costs with a single left fold. -/
@[csimp] theorem weightedCost_eq_weightedCostTR : @weightedCost = @weightedCostTR := by
  funext G R _ price xs
  simpa only [weightedCostTR, zero_add] using (foldl_add_weightedCost price xs 0).symm

/-- The first instruction contributes its price to the cost of the tail. -/
theorem weightedCost_cons {R : Type*} [AddMonoid R] (price : Gate → R) (g : Gate)
    (xs : List Gate) : weightedCost price (g :: xs) = price g + weightedCost price xs := rfl

/-- A singleton costs exactly the price of its gate. -/
theorem weightedCost_singleton {R : Type*} [AddMonoid R] (price : Gate → R) (g : Gate) :
    weightedCost price [g] = price g := add_zero _

/-- A pair costs the sum of its two gate prices in execution order. -/
theorem weightedCost_pair {R : Type*} [AddMonoid R] (price : Gate → R) (g h : Gate) :
    weightedCost price [g, h] = price g + price h := by
  rw [weightedCost_cons, weightedCost_singleton]

/-- A triple costs the sum of its three gate prices in execution order. -/
theorem weightedCost_triple {R : Type*} [AddMonoid R] (price : Gate → R) (g h k : Gate) :
    weightedCost price [g, h, k] = price g + price h + price k := by
  rw [weightedCost_cons, weightedCost_pair, add_assoc]

/-- Concatenating two instruction lists adds their costs. -/
theorem weightedCost_append {R : Type*} [AddMonoid R] (price : Gate → R) (xs ys : List Gate) :
    weightedCost price (xs ++ ys) = weightedCost price xs + weightedCost price ys := by
  simp [weightedCost]

/-- Concatenating two replacements preserves their combined price bound. -/
theorem weightedCost_append_le_append (price : Gate → ℕ) {xs ys us vs : List Gate}
    (h₁ : weightedCost price ys ≤ weightedCost price xs)
    (h₂ : weightedCost price vs ≤ weightedCost price us) :
    weightedCost price (ys ++ vs) ≤ weightedCost price (xs ++ us) := by
  simpa only [weightedCost_append] using Nat.add_le_add h₁ h₂

/-- Appending an unchanged suffix preserves a cost bound for the preceding block. -/
theorem weightedCost_append_le (price : Gate → ℕ) {xs ys : List Gate}
    (h : weightedCost price ys ≤ weightedCost price xs) (tail : List Gate) :
    weightedCost price (ys ++ tail) ≤ weightedCost price (xs ++ tail) :=
  weightedCost_append_le_append price h (Nat.le_refl _)

/-- Reordering gates preserves their total price in a commutative additive monoid. -/
theorem weightedCost_eq_of_perm {R : Type*} [AddCommMonoid R] (price : Gate → R)
    {xs ys : List Gate} (h : xs.Perm ys) : weightedCost price xs = weightedCost price ys :=
  (h.map price).sum_eq

/-- Charging only the selected instructions adds one copy of the price per selected instruction. -/
theorem weightedCost_indicator {R : Type*} [AddMonoid R] (select : Gate → Bool) (price : R)
    (xs : List Gate) : weightedCost (fun g => if select g then price else 0) xs =
      xs.countP select • price := by
  induction xs with
  | nil => simp [weightedCost]
  | cons g xs ih =>
    cases hs : select g <;> simp [weightedCost_cons, hs, ih, succ_nsmul']

/-- Pricing each selected instruction at one counts the selected instructions. -/
theorem weightedCost_eq_countP (select : Gate → Bool) (xs : List Gate) :
    weightedCost (fun g => if select g then (1 : ℕ) else 0) xs = xs.countP select := by
  simpa only [Nat.nsmul_eq_mul, Nat.mul_one] using weightedCost_indicator select (1 : ℕ) xs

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
