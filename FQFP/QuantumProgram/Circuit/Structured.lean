/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine.Cost
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Group.Nat.Hom

/-!
# Circuits with structural repetition

An atom may be a native gate or a block with its own interpretation. Sequential execution
multiplies operators in reverse order. Repetition is interpreted by a power and priced by
scalar multiplication; neither operation expands the repeated syntax. `expand` is the explicit
boundary to instruction lists, with semantic and additive-cost correspondence theorems.
`ofList` embeds a straight-line program. Both `map` and `reverseMap` translate its atoms
and retain symbolic repeats, with `reverseMap` reversing execution order.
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

/-- Convert the accumulated cost or convert each price before accumulation. -/
theorem map_weightedCost {S : Type*} [AddMonoid R] [AddMonoid S] (f : R →+ S)
    (price : Gate → R) (c : StructuredCircuit Gate) :
    f (c.weightedCost price) = c.weightedCost (f ∘ price) := by
  induction c with
  | skip => exact map_zero f
  | gate => rfl
  | seq p q hp hq => rw [weightedCost, map_add, hp, hq, weightedCost]
  | «repeat» n p hp => rw [weightedCost, map_nsmul, hp, weightedCost]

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

/-- Each gate consumes a natural number of units at a common price. -/
theorem weightedCost_nsmul [AddMonoid R] (c : StructuredCircuit Gate) (units : Gate → ℕ) (b : R) :
    c.weightedCost (fun g => units g • b) = c.weightedCost units • b :=
  (c.map_weightedCost (multiplesHom R b) units).symm

/-- Charging a constant price counts executed gates, including repetitions. -/
theorem weightedCost_const [AddMonoid R] (c : StructuredCircuit Gate) (b : R) :
    c.weightedCost (fun _ => b) = c.weightedCost (fun _ => (1 : ℕ)) • b := by
  simpa only [one_nsmul] using c.weightedCost_nsmul (fun _ => 1) b

/-- Pointwise price bounds are preserved by sequencing and repetition. -/
theorem weightedCost_mono [AddMonoid R] [Preorder R] [AddLeftMono R] [AddRightMono R]
    (c : StructuredCircuit Gate) {price budget : Gate → R} (h : ∀ g, price g ≤ budget g) :
    c.weightedCost price ≤ c.weightedCost budget := by
  induction c with
  | skip => exact le_rfl
  | gate g => exact h g
  | seq p q hp hq => exact add_le_add hp hq
  | «repeat» n p hp => exact nsmul_le_nsmul_right hp n

/-- A uniform gate budget bounds total cost by the executed gate count times that budget. -/
theorem weightedCost_le_of_forall [AddMonoid R] [Preorder R] [AddLeftMono R] [AddRightMono R]
    (c : StructuredCircuit Gate) {price : Gate → R} {b : R} (h : ∀ g, price g ≤ b) :
    c.weightedCost price ≤ c.weightedCost (fun _ => (1 : ℕ)) • b :=
  (c.weightedCost_mono (budget := fun _ => b) h).trans_eq (c.weightedCost_const b)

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
    simp only [expand, List.reverse_flatten, List.map_replicate, List.reverse_replicate,
      List.map_flatten, List.prod_flatten, List.prod_replicate, hp, denote]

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
    simpa only [expand, StraightLine.weightedCost, List.map_flatten, List.map_replicate,
      List.sum_flatten, List.sum_replicate, weightedCost] using congrArg (n • ·) hp

/-- Per-block cost bounds give a budget for the full emitted instruction list. -/
theorem weightedCost_expand_le [AddMonoid R] [Preorder R] [AddLeftMono R] [AddRightMono R]
    (c : StructuredCircuit Gate) (price : Target → R) (emit : Gate → List Target)
    {budget : Gate → R} (h : ∀ g, StraightLine.weightedCost price (emit g) ≤ budget g) :
    StraightLine.weightedCost price (c.expand emit) ≤ c.weightedCost budget := by
  rw [weightedCost_expand]
  exact c.weightedCost_mono h

/-- Counting selected instructions after expansion is the sum of their counts in the blocks. -/
theorem countP_expand (select : Target → Bool) (emit : Gate → List Target)
    (c : StructuredCircuit Gate) :
    (c.expand emit).countP select = c.weightedCost (fun g => (emit g).countP select) := by
  simpa only [StraightLine.weightedCost_eq_countP] using
    c.weightedCost_expand (fun g => if select g then (1 : ℕ) else 0) emit

/-- The length of an expanded circuit is the additive cost of the block lengths. -/
theorem length_expand (emit : Gate → List Target) (c : StructuredCircuit Gate) :
    (c.expand emit).length = c.weightedCost (fun g => (emit g).length) := by
  simpa only [List.countP_true] using c.countP_expand (fun _ => true) emit

/-- Execute the gates of a list from left to right. -/
def ofList (gs : List Gate) : StructuredCircuit Gate :=
  gs.foldr (fun g rest => .seq (.gate g) rest) .skip

/-- Operators multiply in reverse execution order. -/
theorem denote_ofList [Monoid M] (act : Gate → M) (gs : List Gate) :
    (ofList gs).denote act = (gs.reverse.map act).prod := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change (ofList gs).denote act * act g = _
    simp [ih]

/-- Pricing a list of gates preserves the order of addition. -/
theorem weightedCost_ofList [AddMonoid R] (price : Gate → R) (gs : List Gate) :
    (ofList gs).weightedCost price = (gs.map price).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact congrArg (price g + ·) ih

/-- Expanding a gate list concatenates the emitted blocks in execution order. -/
theorem expand_ofList (emit : Gate → List Target) (gs : List Gate) :
    (ofList gs).expand emit = (gs.map emit).flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact congrArg (emit g ++ ·) ih

/-- Translate each gate once per syntax node, preserving order and symbolic repeats. -/
def map (f : Gate → Target) : StructuredCircuit Gate → StructuredCircuit Target
  | .skip => .skip
  | .gate g => .gate (f g)
  | .seq p q => .seq (p.map f) (q.map f)
  | .repeat n p => .repeat n (p.map f)

/-- Interpret translated gates directly in the original circuit. -/
theorem denote_map [Monoid M] (c : StructuredCircuit Gate) (f : Gate → Target)
    (act : Target → M) : (c.map f).denote act = c.denote (act ∘ f) := by
  induction c with
  | skip | gate => rfl
  | seq p q hp hq => exact congrArg₂ (· * ·) hq hp
  | «repeat» n p hp => exact congrArg (· ^ n) hp

/-- Charge the price of each translated gate in the original circuit. -/
theorem weightedCost_map [AddMonoid R] (c : StructuredCircuit Gate) (f : Gate → Target)
    (price : Target → R) : (c.map f).weightedCost price = c.weightedCost (price ∘ f) := by
  induction c with
  | skip | gate => rfl
  | seq p q hp hq => exact congrArg₂ (· + ·) hp hq
  | «repeat» n p hp => exact congrArg (n • ·) hp

/-- Fuse gate translation with block emission. -/
theorem expand_map {ι : Type*} (c : StructuredCircuit Gate) (f : Gate → Target)
    (emit : Target → List ι) : (c.map f).expand emit = c.expand (emit ∘ f) := by
  induction c with
  | skip | gate => rfl
  | seq p q hp hq => exact congrArg₂ (· ++ ·) hp hq
  | «repeat» n p hp => exact congrArg (fun xs => (List.replicate n xs).flatten) hp

/-- Visit gates in reverse execution order, translating each gate once per syntax node. -/
def reverseMap (f : Gate → Target) : StructuredCircuit Gate → StructuredCircuit Target
  | .skip => .skip
  | .gate g => .gate (f g)
  | .seq p q => .seq (q.reverseMap f) (p.reverseMap f)
  | .repeat n p => .repeat n (p.reverseMap f)

/-- Reversing twice recovers the original syntax when the second translation undoes the first. -/
theorem reverseMap_reverseMap {f : Gate → Target} {g : Target → Gate}
    (h : Function.LeftInverse g f) (c : StructuredCircuit Gate) :
    (c.reverseMap f).reverseMap g = c := by
  induction c with
  | skip => rfl
  | gate a => exact congrArg gate (h a)
  | seq p q hp hq => exact congrArg₂ seq hp hq
  | «repeat» n p hp => exact congrArg (StructuredCircuit.repeat n) hp

/-- Reversal leaves the size of the unexpanded syntax unchanged. -/
theorem nodeCount_reverseMap (c : StructuredCircuit Gate) (f : Gate → Target) :
    (c.reverseMap f).nodeCount = c.nodeCount := by
  induction c with
  | skip | gate => rfl
  | seq p q hp hq => rw [reverseMap, nodeCount, hp, hq, nodeCount, Nat.add_right_comm]
  | «repeat» n p hp => exact congrArg (1 + ·) hp

/-- Translating each gate to an inverse implements the inverse of the whole circuit. -/
theorem denote_reverseMap [Group M] (c : StructuredCircuit Gate) (f : Gate → Target)
    (act : Gate → M) (act' : Target → M) (h : ∀ g, act' (f g) = (act g)⁻¹) :
    (c.reverseMap f).denote act' = (c.denote act)⁻¹ := by
  induction c with
  | skip => exact inv_one.symm
  | gate g => exact h g
  | seq p q hp hq => simp only [reverseMap, denote, hp, hq, mul_inv_rev]
  | «repeat» n p hp => simp only [reverseMap, denote, hp, inv_pow]

/-- Reversal preserves additive costs when the translation preserves prices.
For asymmetric costs, charge the actual price of each translated gate. -/
theorem weightedCost_reverseMap [AddCommMonoid R] (c : StructuredCircuit Gate)
    (f : Gate → Target) (price : Target → R) :
    (c.reverseMap f).weightedCost price = c.weightedCost (fun g => price (f g)) := by
  induction c with
  | skip => rfl
  | gate => rfl
  | seq p q hp hq => rw [reverseMap, weightedCost, hp, hq, add_comm, weightedCost]
  | «repeat» n p hp => exact congrArg (n • ·) hp

/-- Expanding after reversal reverses the order of blocks but preserves execution
order inside each emitted block. -/
theorem expand_reverseMap {ι : Type*} (c : StructuredCircuit Gate) (f : Gate → Target)
    (emit : Target → List ι) :
    (c.reverseMap f).expand emit = (c.expand fun g => (emit (f g)).reverse).reverse := by
  induction c with
  | skip => rfl
  | gate g => exact (List.reverse_reverse _).symm
  | seq p q hp hq => rw [reverseMap, expand, expand, List.reverse_append, hp, hq]
  | «repeat» n p hp =>
    simp only [reverseMap, expand, hp, List.reverse_flatten, List.map_replicate,
      List.reverse_replicate]

end StructuredCircuit

end QuantumProgram
