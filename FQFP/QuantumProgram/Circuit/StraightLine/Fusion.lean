/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine.Rewrite

/-!
# Searching a straight-line circuit for a fusion partner

A pair rule supplies a replacement at the first matching gate. Skipped gates stay in order,
and a gate that can neither match nor be skipped blocks the search.
The same local proof can certify a rewrite across commuting gates and an entire right-to-left pass.
-/

@[expose] public section

namespace QuantumProgram.StraightLine

variable {Gate : Type*}

/-- Replace the first match reachable across skippable gates; return none on a blocked search. -/
def fuseFirst? (rule : Gate → Option (List Gate)) (skip : Gate → Bool) :
    List Gate → Option (List Gate)
  | [] => none
  | h :: tail =>
    match rule h with
    | some repl => some (repl ++ tail)
    | none => if skip h then (fuseFirst? rule skip tail).map (h :: ·) else none

/-- Tail-recursive fusion search. Skipped instructions are restored in order on a hit. -/
def fuseFirstTR (rule : Gate → Option (List Gate)) (skip : Gate → Bool)
    (xs : List Gate) : Option (List Gate) := go [] xs
where
  /-- Accumulate skipped instructions in reverse order. -/
  go (skipped : List Gate) : List Gate → Option (List Gate)
    | [] => none
    | h :: tail =>
      match rule h with
      | some repl => some (skipped.reverseAux (repl ++ tail))
      | none => if skip h then go (h :: skipped) tail else none

private theorem fuseFirstTR_go_eq (rule : Gate → Option (List Gate)) (skip : Gate → Bool)
    (skipped xs : List Gate) :
    fuseFirstTR.go rule skip skipped xs = (fuseFirst? rule skip xs).map (skipped.reverse ++ ·) := by
  induction xs generalizing skipped with
  | nil => rfl
  | cons h tail ih =>
    cases hr : rule h with
    | none =>
      cases hs : skip h <;>
        simp [fuseFirstTR.go, fuseFirst?, hr, hs, ih, Function.comp_def, List.append_assoc]
    | some repl => simp [fuseFirstTR.go, fuseFirst?, hr]

/-- Compiled fusion searches use the tail-recursive implementation. -/
@[csimp] theorem fuseFirst?_eq_fuseFirstTR : @fuseFirst? = @fuseFirstTR := by
  funext G rule skip xs
  simp [fuseFirstTR, fuseFirstTR_go_eq]

/-- With only one candidate, the result is its rule's result regardless of the skip test. -/
theorem fuseFirst?_singleton (rule : Gate → Option (List Gate)) (skip : Gate → Bool) (g : Gate) :
    fuseFirst? rule skip [g] = rule g := by
  cases hr : rule g with
  | none => cases hs : skip g <;> simp [fuseFirst?, hr, hs]
  | some repl => simp [fuseFirst?, hr]

/-- On a miss at a skippable head, recurse on the tail and retain the head. -/
theorem fuseFirst?_cons_of_skip {rule : Gate → Option (List Gate)} {skip : Gate → Bool}
    {g : Gate} {xs : List Gate} (miss : rule g = none) (pass : skip g = true) :
    fuseFirst? rule skip (g :: xs) = (fuseFirst? rule skip xs).map (g :: ·) := by
  simp [fuseFirst?, miss, pass]

/-- A successful search changes just the matched gate, after a prefix of skippable gates. -/
theorem fuseFirst?_split {rule : Gate → Option (List Gate)} {skip : Gate → Bool}
    {xs ys : List Gate} (hit : fuseFirst? rule skip xs = some ys) :
    ∃ mid h tail repl, xs = mid ++ h :: tail ∧ ys = mid ++ repl ++ tail ∧
      rule h = some repl ∧ ∀ g ∈ mid, skip g = true := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons g xs ih =>
    cases hr : rule g with
    | some repl =>
      simp only [fuseFirst?, hr, Option.some.injEq] at hit
      exact ⟨[], g, xs, repl, rfl, hit.symm, hr, by simp⟩
    | none =>
      simp only [fuseFirst?, hr] at hit
      split at hit
      · obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨mid, h, tail, repl, rfl, rfl, hmatch, hskip⟩ := ih hrest
        exact ⟨g :: mid, h, tail, repl, rfl, rfl, hmatch,
          List.forall_mem_cons.mpr ⟨by assumption, hskip⟩⟩
      · contradiction

/-- An equality-based search finds another copy of the gate and retains every other gate. -/
theorem fuseFirst?_eq_split [DecidableEq Gate] {g : Gate} {replacement xs ys : List Gate}
    {skip : Gate → Bool}
    (hit : fuseFirst? (fun h => if h = g then some replacement else none) skip xs = some ys) :
    ∃ mid tail, xs = mid ++ g :: tail ∧ ys = mid ++ replacement ++ tail ∧
      ∀ h ∈ mid, skip h = true := by
  obtain ⟨mid, h, tail, repl, hin, hout, hmatch, hskip⟩ := fuseFirst?_split hit
  split at hmatch
  · rename_i he
    subst h
    obtain rfl := Option.some.inj hmatch
    exact ⟨mid, tail, hin, hout, hskip⟩
  · contradiction

/-- Skipping a block and retaining the suffix preserves the bound for any additive pair cost. -/
theorem cost_fuse_pair_le {cost : List Gate → ℕ}
    (happend : ∀ xs ys, cost (xs ++ ys) = cost xs + cost ys)
    {g h : Gate} {replacement mid tail : List Gate}
    (hcost : cost replacement ≤ cost [g, h]) :
    cost (mid ++ replacement ++ tail) ≤ cost (g :: (mid ++ h :: tail)) := by
  have hpair : cost [g, h] = cost [g] + cost [h] := happend [g] [h]
  change _ ≤ cost ([g] ++ (mid ++ ([h] ++ tail)))
  simp only [happend, hpair] at hcost ⊢
  lia

/-- A successful search inherits the price bound of its matched pair. -/
theorem weightedCost_fuseFirst?_le (price : Gate → ℕ) {g : Gate}
    {rule : Gate → Option (List Gate)} {skip : Gate → Bool} {xs ys : List Gate}
    (hr : ∀ h repl, rule h = some repl → weightedCost price repl ≤ price g + price h)
    (hit : fuseFirst? rule skip xs = some ys) :
    weightedCost price ys ≤ price g + weightedCost price xs := by
  obtain ⟨mid, h, tail, repl, rfl, rfl, hmatch, _⟩ := fuseFirst?_split hit
  rw [← weightedCost_cons]
  apply cost_fuse_pair_le (weightedCost_append price)
  simpa only [weightedCost_pair] using hr h repl hmatch

/-- If each matching pair pays for its replacement, the full search respects the same prices,
including when it skips intervening instructions or finds no match. -/
theorem weightedCost_fuseFirst?_getD_le (price : Gate → ℕ) {g : Gate}
    {rule : Gate → Option (List Gate)} {skip : Gate → Bool}
    (hr : ∀ h repl, rule h = some repl → weightedCost price repl ≤ price g + price h)
    (xs : List Gate) :
    weightedCost price ((fuseFirst? rule skip xs).getD (g :: xs)) ≤
      price g + weightedCost price xs :=
  RewriteRule.step_rel (fun _ => fuseFirst? rule skip)
    (r := fun ys zs => weightedCost price ys ≤ weightedCost price zs)
    g xs le_rfl (fun _ hit => weightedCost_fuseFirst?_le price hr hit)

/-- Commutation with every instruction of a block implies commutation with its operator. -/
theorem commute_denote {H : Qudit} (act : Gate → UnitaryProgram H) {g : Gate}
    {mid : List Gate} (hc : ∀ h ∈ mid, Commute (act g).toOperator (act h).toOperator) :
    Commute (act g).toOperator (denote act mid) := by
  induction mid with
  | nil => exact Commute.one_right _
  | cons h mid ih =>
    obtain ⟨hh, ht⟩ := List.forall_mem_cons.mp hc
    rw [denote_cons]
    exact (ih ht).mul_right hh

variable {H : Qudit} {act : Gate → UnitaryProgram H} {counted : Gate → Bool}

private theorem denote_move_cons {g : Gate} {mid tail : List Gate}
    (hc : ∀ j ∈ mid, Commute (act g).toOperator (act j).toOperator) :
    denote act (mid ++ g :: tail) = denote act (g :: (mid ++ tail)) := by
  simp only [denote_append, denote_cons, mul_assoc, (commute_denote act hc).eq]

/-- Fuse a pair across a block that commutes with its first instruction. -/
theorem denote_fuse_pair {g h : Gate} {replacement mid tail : List Gate}
    (he : denote act replacement = denote act [g, h])
    (hc : ∀ j ∈ mid, Commute (act g).toOperator (act j).toOperator) :
    denote act (mid ++ replacement ++ tail) = denote act (g :: (mid ++ h :: tail)) := by
  rw [denote_replace act he mid tail, List.append_assoc]
  exact denote_move_cons hc

namespace RefinesCost

/-- A pair rewrite retains its cost bounds when it skips commuting gates in a larger circuit. -/
theorem fuse_pair {g h : Gate} {replacement mid tail : List Gate}
    (hr : RefinesCost act counted replacement [g, h])
    (hc : ∀ j ∈ mid, Commute (act g).toOperator (act j).toOperator) :
    RefinesCost act counted (mid ++ replacement ++ tail) (g :: (mid ++ h :: tail)) := by
  have localRewrite := ((refl mid).append hr).append (refl tail)
  rw [List.append_assoc mid [g, h] tail] at localRewrite
  exact localRewrite.trans (of_perm List.perm_middle (denote_move_cons hc))

/-- A hit inherits its pair rule's specification across every skipped gate. -/
theorem of_fuseFirst? {g : Gate} {rule : Gate → Option (List Gate)} {skip : Gate → Bool}
    {xs ys : List Gate}
    (hr : ∀ h repl, rule h = some repl → RefinesCost act counted repl [g, h])
    (hc : ∀ h, skip h = true → Commute (act g).toOperator (act h).toOperator)
    (hit : fuseFirst? rule skip xs = some ys) :
    RefinesCost act counted ys (g :: xs) := by
  obtain ⟨mid, h, tail, repl, rfl, rfl, hmatch, hskip⟩ := fuseFirst?_split hit
  exact (hr h repl hmatch).fuse_pair (fun j hj => hc j (hskip j hj))

/-- A search for an identical gate needs only the specification of the square rewrite. -/
theorem of_fuseFirst?_eq [DecidableEq Gate] {g : Gate} {replacement xs ys : List Gate}
    {skip : Gate → Bool} (hr : RefinesCost act counted replacement [g, g])
    (hc : ∀ h, skip h = true → Commute (act g).toOperator (act h).toOperator)
    (hit : fuseFirst? (fun h => if h = g then some replacement else none) skip xs = some ys) :
    RefinesCost act counted ys (g :: xs) := by
  obtain ⟨mid, tail, rfl, rfl, hskip⟩ := fuseFirst?_eq_split hit
  exact hr.fuse_pair (fun h hm => hc h (hskip h hm))

/-- A fusion search is exact and cost-nonincreasing when its pair rules and skips are valid. -/
theorem fuseFirst?_getD {g : Gate} {rule : Gate → Option (List Gate)} {skip : Gate → Bool}
    (xs : List Gate)
    (hr : ∀ h repl, rule h = some repl → RefinesCost act counted repl [g, h])
    (hc : ∀ h, skip h = true → Commute (act g).toOperator (act h).toOperator) :
    RefinesCost act counted ((fuseFirst? rule skip xs).getD (g :: xs)) (g :: xs) :=
  RewriteRule.step_rel (fun _ => fuseFirst? rule skip) (r := RefinesCost act counted)
    g xs (refl _) (fun _ hit => of_fuseFirst? hr hc hit)

end RefinesCost

end QuantumProgram.StraightLine
