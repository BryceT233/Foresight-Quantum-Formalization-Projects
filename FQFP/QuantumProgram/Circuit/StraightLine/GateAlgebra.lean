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
Use `GateFamily.ExactProduct` for operator identities, including length-increasing replacements.
`GateFamily.pairRule` recognizes the operands for both exact and cost-certified products.
`ExactPairReduction.withCost` adds bounds for a backend that promises monotone resource use.
-/

@[expose] public section

namespace QuantumProgram.StraightLine

variable {Gate Key Param : Type*} {H : Qudit}

/-- An operator identity replacing two instructions by a list of any length. -/
abbrev ExactPairReduction (act : Gate → UnitaryProgram H) (g h : Gate) :=
  {ys : List Gate // denote act ys = denote act [g, h]}

/-- A replacement of two gates certified for exact semantics, length and a selected gate count. -/
abbrev PairReduction (act : Gate → UnitaryProgram H) (counted : Gate → Bool) (g h : Gate) :=
  {ys : List Gate // RefinesCost act counted ys [g, h]}

variable {act : Gate → UnitaryProgram H} {counted : Gate → Bool} {g h : Gate}

/-- Add resource bounds to an existing operator identity. -/
@[macro_inline] def ExactPairReduction.withCost (r : ExactPairReduction act g h)
    (length_le : r.val.length ≤ [g, h].length)
    (countP_le : r.val.countP counted ≤ [g, h].countP counted) : PairReduction act counted g h :=
  ⟨r.val, r.property, length_le, countP_le⟩

/-- Erase two gates using their left inverse law. -/
@[macro_inline] def ExactPairReduction.cancel (law : (act h).toOperator * (act g).toOperator = 1) :
    ExactPairReduction act g h :=
  ⟨[], by simpa only [denote_nil, denote_pair] using law.symm⟩

/-- Replace two gates by their native product in execution order. -/
@[macro_inline] def ExactPairReduction.fuse (k : Gate)
    (law : (act h).toOperator * (act g).toOperator = (act k).toOperator) :
    ExactPairReduction act g h :=
  ⟨[k], by simpa only [denote_singleton, denote_pair] using law.symm⟩

/-- Erasing a pair reduction's certificate retains its semantic and cost guarantees. -/
theorem PairReduction.refinesCost {result : Option (PairReduction act counted g h)} {ys : List Gate}
    (hit : result.map Subtype.val = some ys) : RefinesCost act counted ys [g, h] := by
  obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp hit
  exact r.property

/-- Cancel gates from a left inverse law, including an involution applied twice. -/
@[macro_inline] def PairReduction.cancel (law : (act h).toOperator * (act g).toOperator = 1) :
    PairReduction act counted g h :=
  (ExactPairReduction.cancel law).withCost (Nat.zero_le _) (Nat.zero_le _)

/-- Fuse a pair into a native product. If the product is counted, some input must be counted. -/
@[macro_inline] def PairReduction.fuse (k : Gate)
    (law : (act h).toOperator * (act g).toOperator = (act k).toOperator)
    (cost : counted k = true → counted g = true ∨ counted h = true) :
    PairReduction act counted g h :=
  (ExactPairReduction.fuse k law).withCost (Nat.le_succ 1) (by
    change [k].countP counted ≤ [g, h].countP counted
    rw [List.countP_singleton]
    split
    · rename_i hk
      exact List.countP_pos_iff.mpr (by simpa using cost hk)
    · exact Nat.zero_le _)

/-- A constructor with an executable recognizer for its parameter and operand key. -/
structure GateFamily (Gate Key Param : Type*) where
  /-- Construct the gate at the given operands. -/
  gate : Param → Key → Gate
  /-- Decompose a recognized instruction, certifying the recovered parameter and operands. -/
  read? (h : Gate) : Option {p : Param × Key // h = gate p.1 p.2}

variable {spec : List Gate → List Gate → Prop}

/-- A pair matcher returns a replacement and evidence for the requested relation. -/
abbrev PairRule.For (spec : List Gate → List Gate → Prop) :=
  (g h : Gate) → Option {ys : List Gate // spec ys [g, h]}

/-- A pair rule carrying only its exact operator identity. -/
abbrev ExactPairRule (act : Gate → UnitaryProgram H) :=
  PairRule.For (fun ys xs => denote act ys = denote act xs)

/-- The product of any two parameters on the same operands preserves the exact operator. -/
abbrev GateFamily.ExactProduct (family : GateFamily Gate Key Param)
    (act : Gate → UnitaryProgram H) :=
  ∀ a b k, ExactPairReduction act (family.gate a k) (family.gate b k)

/-- Try a family law after `g` if the next gate belongs to the family on the same operands.
Only the operand keys need decidable equality. -/
@[macro_inline] def GateFamily.reduceAfter [DecidableEq Key] (family : GateFamily Gate Key Param)
    (key : Key)
    (product : ∀ p, {ys : List Gate // spec ys [g, family.gate p key]}) (h : Gate) :
    Option {ys : List Gate // spec ys [g, h]} :=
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
  PairRule.For (RefinesCost act counted)

/-- Reuse a backend rule in an exact pass by retaining its operator identity on every hit. -/
@[macro_inline] def PairRule.toExact (rule : PairRule act counted) : ExactPairRule act :=
  fun g h => (rule g h).map fun r => ⟨r.val, r.property.denote_eq⟩

/-- Each replacement returned by a pair rule costs at most its two input gates. -/
def PairRule.RespectsCost (rule : PairRule act counted) (price : Gate → ℕ) : Prop :=
  ∀ g h repl, rule g h = some repl → weightedCost price repl.val ≤ price g + price h

/-- Recognize both inputs of a family product and check their operand keys. -/
@[macro_inline] def GateFamily.pairRule [DecidableEq Key] (family : GateFamily Gate Key Param)
    (product : ∀ a b k, {ys : List Gate // spec ys [family.gate a k, family.gate b k]}) :
    PairRule.For spec := fun g h =>
  match family.read? g with
  | none => none
  | some ⟨(a, k), hg⟩ =>
    (family.reduceAfter k (fun b => product a b k) h).map fun result =>
      ⟨result.val, by simpa only [hg] using result.property⟩

/-- Try registered rules in order, taking the first successful product of the two gates. -/
@[macro_inline] def PairRule.first? (rules : List (PairRule.For spec)) : PairRule.For spec :=
  fun g h => rules.findSome? (fun rule => rule g h)

/-- Search for a fusion partner using the supplied family rules and commutation test. -/
@[macro_inline] def PairRule.rewrite (rules : List (PairRule.For spec))
    (canPass : Gate → Gate → Bool) : RewriteRule Gate := fun g =>
  fuseFirst? (fun h => (first? rules g h).map Subtype.val) (canPass g)

/-- A semantic pair rule preserves the operator across every gate passed by the scan. -/
theorem ExactPairRule.denote_rewrite (rules : List (ExactPairRule act))
    {canPass : Gate → Gate → Bool}
    (comm : ∀ g h, canPass g h = true → Commute (act g).toOperator (act h).toOperator)
    {g : Gate} {xs ys : List Gate} (hit : PairRule.rewrite rules canPass g xs = some ys) :
    denote act ys = denote act (g :: xs) := by
  obtain ⟨mid, h, tail, repl, rfl, rfl, matched, passed⟩ := fuseFirst?_split hit
  obtain ⟨result, _, rfl⟩ := Option.map_eq_some_iff.mp matched
  exact denote_fuse_pair result.property (fun j hj => comm g j (passed j hj))

/-- Apply exact pair identities once from right to left, across gates allowed by `canPass`. -/
@[macro_inline] def rewritePairs (rules : List (ExactPairRule act)) (canPass : Gate → Gate → Bool)
    (xs : List Gate) : List Gate :=
  RewriteRule.optimize (PairRule.rewrite rules canPass) xs

/-- Local product identities and sound commutations suffice for an exact whole-circuit pass. -/
theorem denote_rewritePairs (rules : List (ExactPairRule act)) {canPass : Gate → Gate → Bool}
    (comm : ∀ g h, canPass g h = true → Commute (act g).toOperator (act h).toOperator)
    (xs : List Gate) : denote act (rewritePairs rules canPass xs) = denote act xs :=
  RewriteRule.denote_optimize _ act (fun _ _ _ => ExactPairRule.denote_rewrite rules comm) xs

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
