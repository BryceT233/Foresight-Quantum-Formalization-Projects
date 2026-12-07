/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine.Cost

/-!
# Circuits with structural repetition

An atom may be a native gate or a block with its own interpretation. Sequential execution
multiplies operators in reverse order. Repetition is interpreted by a power and priced by
scalar multiplication; neither operation expands the repeated syntax. `expand` is the explicit
boundary to instruction lists, with semantic and additive-cost correspondence theorems.
-/

@[expose] public section

namespace QuantumProgram

/-- Finite circuit syntax retaining repeated blocks instead of copying their instructions. -/
inductive StructuredCircuit (Gate : Type*) where
  /-- Execute no instructions. -/
  | skip
  /-- Execute one interpreted atom. -/
  | gate (g : Gate)
  /-- Execute the first circuit and then the second. -/
  | seq (first second : StructuredCircuit Gate)
  /-- Execute a block the specified number of times. -/
  | repeat (count : ℕ) (body : StructuredCircuit Gate)

namespace StructuredCircuit

variable {Gate Target M R : Type*}

/-- Number of syntax nodes, counting a repeated body once regardless of its repetition count. -/
def nodeCount : StructuredCircuit Gate → ℕ
  | .skip | .gate _ => 1
  | .seq p q => 1 + nodeCount p + nodeCount q
  | .repeat _ p => 1 + nodeCount p

/-- Interpret circuit structure without materializing repeated instructions. -/
def denote [Monoid M] (act : Gate → M) : StructuredCircuit Gate → M
  | .skip => 1
  | .gate g => act g
  | .seq p q => denote act q * denote act p
  | .repeat n p => denote act p ^ n

/-- Applying a monoid homomorphism to a circuit operator agrees with applying it at each gate. -/
theorem map_denote {M' : Type*} [Monoid M] [Monoid M'] (f : M →* M') (act : Gate → M)
    (c : StructuredCircuit Gate) : f (c.denote act) = c.denote (f ∘ act) := by
  induction c with
  | skip => exact map_one f
  | gate => rfl
  | seq p q hp hq => simp only [denote, map_mul, hp, hq]
  | «repeat» n p hp => simp only [denote, map_pow, hp]

/-- Additive resource interpretation, retaining repetition as scalar multiplication. -/
def weightedCost [AddMonoid R] (price : Gate → R) : StructuredCircuit Gate → R
  | .skip => 0
  | .gate g => price g
  | .seq p q => weightedCost price p + weightedCost price q
  | .repeat n p => n • weightedCost price p

/-- Independent additive resource prices can be combined before or after interpretation. -/
theorem weightedCost_add [AddCommMonoid R] (price₁ price₂ : Gate → R)
    (c : StructuredCircuit Gate) :
    c.weightedCost (fun g => price₁ g + price₂ g) =
      c.weightedCost price₁ + c.weightedCost price₂ := by
  induction c with
  | skip => exact (add_zero 0).symm
  | gate g => rfl
  | seq p q hp hq =>
    simp only [weightedCost, hp, hq, add_assoc, add_left_comm]
  | «repeat» n p hp => simp only [weightedCost, hp, nsmul_add]

/-- Explicitly expand blocks and repetitions into an instruction list in execution order. -/
def expand (emit : Gate → List Target) : StructuredCircuit Gate → List Target
  | .skip => []
  | .gate g => emit g
  | .seq p q => expand emit p ++ expand emit q
  | .repeat n p => (List.replicate n (expand emit p)).flatten

/-- Expanding a circuit preserves its reverse-order monoid interpretation. -/
theorem denote_expand [Monoid M] (act : Target → M) (emit : Gate → List Target)
    (c : StructuredCircuit Gate) :
    (((c.expand emit).reverse).map act).prod =
      c.denote (fun g => ((emit g).reverse.map act).prod) := by
  induction c with
  | skip => rfl
  | gate g => rfl
  | seq p q hp hq => simp only [expand, List.reverse_append, List.map_append,
      List.prod_append, hp, hq, denote]
  | «repeat» n p hp =>
    induction n with
    | zero => simp [expand, denote]
    | succ n ih =>
      simp only [expand, List.replicate_succ, List.flatten_cons, List.reverse_append,
        List.map_append, List.prod_append] at ih ⊢
      rw [ih, hp]
      exact (pow_succ _ n).symm

/-- Expanding a circuit preserves every additive resource interpretation. -/
theorem weightedCost_expand [AddMonoid R] (price : Target → R) (emit : Gate → List Target)
    (c : StructuredCircuit Gate) :
    StraightLine.weightedCost price (c.expand emit) =
      c.weightedCost (fun g => StraightLine.weightedCost price (emit g)) := by
  induction c with
  | skip => rfl
  | gate g => rfl
  | seq p q hp hq => rw [expand, StraightLine.weightedCost_append, hp, hq, weightedCost]
  | «repeat» n p hp =>
    induction n with
    | zero => simp [expand, weightedCost, StraightLine.weightedCost]
    | succ n ih =>
      simp only [expand, List.replicate_succ, List.flatten_cons,
        StraightLine.weightedCost_append] at ih ⊢
      rw [hp, ih]
      exact (succ_nsmul' _ _).symm

/-- Counting selected instructions after expansion is the sum of their counts in the blocks. -/
theorem countP_expand (select : Target → Bool) (emit : Gate → List Target)
    (c : StructuredCircuit Gate) :
    (c.expand emit).countP select = c.weightedCost (fun g => (emit g).countP select) := by
  simpa only [StraightLine.weightedCost_indicator, Nat.nsmul_eq_mul, Nat.mul_one] using
    c.weightedCost_expand (fun g => if select g then (1 : ℕ) else 0) emit

/-- The length of an expanded circuit is the additive cost of the block lengths. -/
theorem length_expand (emit : Gate → List Target) (c : StructuredCircuit Gate) :
    (c.expand emit).length = c.weightedCost (fun g => (emit g).length) := by
  simpa only [List.countP_true] using c.countP_expand (fun _ => true) emit

end StructuredCircuit

end QuantumProgram
