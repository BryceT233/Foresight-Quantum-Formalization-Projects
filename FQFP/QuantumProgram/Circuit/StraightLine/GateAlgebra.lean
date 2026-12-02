/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine.Fusion

/-!
# Pair reductions from gate multiplication

In execution order the pair `[g, h]` has operator `H * G`. An inverse law produces the empty
replacement, and a product represented by a native gate produces a singleton. A gate family
recognizes its parameters and ordered operands so the same laws apply at every placement.
Declare a family rule with `GateFamily.pairRule` and either `Product.involution` or
`Product.fusion`. A list of such rules can mix families with different parameter and operand types.
-/

@[expose] public section

namespace QuantumProgram.StraightLine

variable {Gate Key Param : Type*} {H : Qudit}

/-- A replacement of two gates certified for exact semantics, length and a selected gate count. -/
abbrev PairReduction (act : Gate → UnitaryProgram H) (counted : Gate → Bool) (g h : Gate) :=
  {ys : List Gate // RefinesCost act counted ys [g, h]}

variable {act : Gate → UnitaryProgram H} {counted : Gate → Bool} {g h : Gate}

/-- Erasing a pair reduction's certificate retains its semantic and cost guarantees. -/
theorem PairReduction.refinesCost {result : Option (PairReduction act counted g h)} {ys : List Gate}
    (hit : result.map Subtype.val = some ys) : RefinesCost act counted ys [g, h] := by
  obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp hit
  exact r.property

/-- Cancel gates from a left inverse law, including an involution applied twice. -/
@[macro_inline] def PairReduction.cancel (law : (act h).toOperator * (act g).toOperator = 1) :
    PairReduction act counted g h :=
  ⟨[], by
    refine ⟨?_, by simp, Nat.zero_le _⟩
    simpa only [denote_nil, denote_pair] using law.symm⟩

/-- Fuse a pair into a native product. If the product is counted, some input must be counted. -/
@[macro_inline] def PairReduction.fuse (k : Gate)
    (law : (act h).toOperator * (act g).toOperator = (act k).toOperator)
    (cost : counted k = true → counted g = true ∨ counted h = true) :
    PairReduction act counted g h :=
  ⟨[k], by
    refine ⟨?_, by simp, ?_⟩
    · simpa only [denote_singleton, denote_pair] using law.symm
    · simp only [List.countP_cons, List.countP_nil]
      cases hk : counted k <;> cases hg : counted g <;> cases hh : counted h <;> simp_all⟩

/-- A constructor with an executable recognizer for its parameter and operand key. -/
structure GateFamily (Gate Key Param : Type*) where
  /-- Construct the gate at the given operands. -/
  gate : Param → Key → Gate
  /-- Decompose a recognized instruction, certifying the recovered parameter and operands. -/
  read? (h : Gate) : Option {p : Param × Key // h = gate p.1 p.2}

/-- Try a family law after `g` if the next gate belongs to the family on the same operands.
Only the operand keys need decidable equality. -/
@[macro_inline] def GateFamily.reduceAfter [DecidableEq Key] (family : GateFamily Gate Key Param)
    (key : Key)
    (product : ∀ p, PairReduction act counted g (family.gate p key)) (h : Gate) :
    Option (PairReduction act counted g h) :=
  match family.read? h with
  | none => none
  | some ⟨⟨p, k⟩, recognized⟩ =>
    if hk : k = key then
      let result := product p
      some ⟨result.val, by simpa only [recognized, hk] using result.property⟩
    else none

/-- The product of any two parameters of one gate family at a common placement. -/
abbrev GateFamily.Product (family : GateFamily Gate Key Param) (act : Gate → UnitaryProgram H)
    (counted : Gate → Bool) :=
  ∀ a b k, PairReduction act counted (family.gate a k) (family.gate b k)

/-- The square law makes two occurrences of an unparameterized gate cancel. -/
@[macro_inline] def GateFamily.Product.involution {family : GateFamily Gate Key Unit}
    (law : ∀ k, (act (family.gate () k)).toOperator * (act (family.gate () k)).toOperator = 1) :
    family.Product act counted := fun () () k => .cancel (law k)

/-- The multiplication law fuses parameters in execution order. -/
@[macro_inline] def GateFamily.Product.fusion {family : GateFamily Gate Key Param}
    (combine : Param → Param → Param)
    (law : ∀ a b k, (act (family.gate b k)).toOperator * (act (family.gate a k)).toOperator =
      (act (family.gate (combine a b) k)).toOperator)
    (cost : ∀ a b k, counted (family.gate (combine a b) k) = true →
      counted (family.gate a k) = true ∨ counted (family.gate b k) = true) :
    family.Product act counted := fun a b k => .fuse _ (law a b k) (cost a b k)

/-- A certified rule on arbitrary instructions in execution order. -/
abbrev PairRule (act : Gate → UnitaryProgram H) (counted : Gate → Bool) :=
  (g h : Gate) → Option (PairReduction act counted g h)

/-- Each replacement returned by a pair rule costs at most its two input gates. -/
def PairRule.RespectsCost (rule : PairRule act counted) (price : Gate → ℕ) : Prop :=
  ∀ g h repl, rule g h = some repl → weightedCost price repl.val ≤ price g + price h

/-- Recognize both inputs of a family product and check their operand keys. -/
@[macro_inline] def GateFamily.pairRule [DecidableEq Key] (family : GateFamily Gate Key Param)
    (product : family.Product act counted) : PairRule act counted := fun g h =>
  match family.read? g with
  | none => none
  | some ⟨(a, k), hg⟩ =>
    (family.reduceAfter k (fun b => product a b k) h).map fun result =>
      ⟨result.val, by simpa only [hg] using result.property⟩

/-- Try registered rules in order, taking the first successful product of the two gates. -/
@[macro_inline] def PairRule.first? (rules : List (PairRule act counted)) : PairRule act counted :=
  fun g h => rules.findSome? (fun rule => rule g h)

/-- Search for a fusion partner using the supplied family rules and commutation test. -/
@[macro_inline] def PairRule.rewrite (rules : List (PairRule act counted))
    (canPass : Gate → Gate → Bool) : RewriteRule Gate := fun g =>
  fuseFirst? (fun h => (first? rules g h).map Subtype.val) (canPass g)

/-- Any collection of certified pair rules gives an exact rewrite across commuting gates. -/
theorem PairRule.refinesCost_rewrite (rules : List (PairRule act counted))
    {canPass : Gate → Gate → Bool}
    (comm : ∀ g h, canPass g h = true → Commute (act g).toOperator (act h).toOperator)
    {g : Gate} {xs ys : List Gate} (hit : rewrite rules canPass g xs = some ys) :
    RefinesCost act counted ys (g :: xs) :=
  RefinesCost.of_fuseFirst? (fun h _ => PairReduction.refinesCost (result := first? rules g h))
    (comm g) hit

/-- Whichever rule supplies the first match, its price bound holds after the fusion search. -/
theorem PairRule.weightedCost_rewrite_le (rules : List (PairRule act counted))
    (price : Gate → ℕ) (bound : ∀ rule ∈ rules, rule.RespectsCost price)
    {canPass : Gate → Gate → Bool} {g : Gate} {xs ys : List Gate}
    (hit : rewrite rules canPass g xs = some ys) :
    weightedCost price ys ≤ weightedCost price (g :: xs) := by
  apply weightedCost_fuseFirst?_le price (hit := hit)
  intro h repl hmatch
  obtain ⟨result, hresult, rfl⟩ := Option.map_eq_some_iff.mp hmatch
  obtain ⟨rule, hmem, hrule⟩ := List.exists_of_findSome?_eq_some hresult
  exact bound rule hmem g h result hrule

/-- Generate cancellation on matching operands from the square law of a gate family. -/
@[macro_inline] def GateFamily.cancelInvolution [DecidableEq Key]
    (family : GateFamily Gate Key Unit)
    (law : ∀ k, (act (family.gate () k)).toOperator * (act (family.gate () k)).toOperator = 1)
    (k : Key) (h : Gate) : Option (PairReduction act counted (family.gate () k) h) :=
  family.reduceAfter k (fun b => GateFamily.Product.involution law () b k) h

/-- Generate fusion on matching operands from a multiplication law on parameters. -/
@[macro_inline] def GateFamily.fuseParams [DecidableEq Key] (family : GateFamily Gate Key Param)
    (combine : Param → Param → Param)
    (law : ∀ a b k, (act (family.gate b k)).toOperator * (act (family.gate a k)).toOperator =
      (act (family.gate (combine a b) k)).toOperator)
    (cost : ∀ a b k, counted (family.gate (combine a b) k) = true →
      counted (family.gate a k) = true ∨ counted (family.gate b k) = true)
    (a : Param) (k : Key) (h : Gate) : Option (PairReduction act counted (family.gate a k) h) :=
  family.reduceAfter k (fun b => GateFamily.Product.fusion combine law cost a b k) h

end QuantumProgram.StraightLine
