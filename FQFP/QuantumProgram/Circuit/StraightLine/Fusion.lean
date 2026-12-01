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

/-- A successful search inherits the price bound of its matched pair. -/
theorem weightedCost_fuseFirst?_le (price : Gate → ℕ) {g : Gate}
    {rule : Gate → Option (List Gate)} {skip : Gate → Bool} {xs ys : List Gate}
    (hr : ∀ h repl, rule h = some repl → weightedCost price repl ≤ price g + price h)
    (hit : fuseFirst? rule skip xs = some ys) :
    weightedCost price ys ≤ price g + weightedCost price xs := by
  obtain ⟨mid, h, tail, repl, rfl, rfl, hmatch, _⟩ := fuseFirst?_split hit
  have hcost := hr h repl hmatch
  simp only [weightedCost_append, weightedCost_cons]
  lia

/-- If each matching pair pays for its replacement, the full search respects the same prices,
including when it skips intervening instructions or finds no match. -/
theorem weightedCost_fuseFirst?_getD_le (price : Gate → ℕ) {g : Gate}
    {rule : Gate → Option (List Gate)} {skip : Gate → Bool}
    (hr : ∀ h repl, rule h = some repl → weightedCost price repl ≤ price g + price h)
    (xs : List Gate) :
    weightedCost price ((fuseFirst? rule skip xs).getD (g :: xs)) ≤
      price g + weightedCost price xs := by
  cases hit : fuseFirst? rule skip xs with
  | none => exact le_rfl
  | some ys => exact weightedCost_fuseFirst?_le price hr hit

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

/-- Fuse a pair across a block that commutes with its first instruction. -/
theorem denote_fuse_pair {g h : Gate} {replacement mid tail : List Gate}
    (he : denote act replacement = denote act [g, h])
    (hc : ∀ j ∈ mid, Commute (act g).toOperator (act j).toOperator) :
    denote act (mid ++ replacement ++ tail) = denote act (g :: (mid ++ h :: tail)) := by
  simp only [denote_append, denote_cons, denote_nil, one_mul, he, mul_assoc]
  rw [(commute_denote act hc).eq]

namespace RefinesCost

/-- A pair rewrite retains its cost bounds when it skips commuting gates in a larger circuit. -/
theorem fuse_pair {g h : Gate} {replacement mid tail : List Gate}
    (hr : RefinesCost act counted replacement [g, h])
    (hc : ∀ j ∈ mid, Commute (act g).toOperator (act j).toOperator) :
    RefinesCost act counted (mid ++ replacement ++ tail) (g :: (mid ++ h :: tail)) := by
  obtain ⟨he, hl, hn⟩ := hr
  refine ⟨denote_fuse_pair he hc, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢
    lia
  · simp only [List.countP_append, List.countP_cons, List.countP_nil] at hn ⊢
    lia

/-- A hit inherits its pair rule's specification across every skipped gate. -/
theorem of_fuseFirst? {g : Gate} {rule : Gate → Option (List Gate)} {skip : Gate → Bool}
    {xs ys : List Gate}
    (hr : ∀ h repl, rule h = some repl → RefinesCost act counted repl [g, h])
    (hc : ∀ h, skip h = true → Commute (act g).toOperator (act h).toOperator)
    (hit : fuseFirst? rule skip xs = some ys) :
    RefinesCost act counted ys (g :: xs) := by
  obtain ⟨mid, h, tail, repl, rfl, rfl, hmatch, hskip⟩ := fuseFirst?_split hit
  exact (hr h repl hmatch).fuse_pair (fun j hj => hc j (hskip j hj))

/-- A fusion search is exact and cost-nonincreasing when its pair rules and skips are valid. -/
theorem fuseFirst?_getD {g : Gate} {rule : Gate → Option (List Gate)} {skip : Gate → Bool}
    (xs : List Gate)
    (hr : ∀ h repl, rule h = some repl → RefinesCost act counted repl [g, h])
    (hc : ∀ h, skip h = true → Commute (act g).toOperator (act h).toOperator) :
    RefinesCost act counted ((fuseFirst? rule skip xs).getD (g :: xs)) (g :: xs) := by
  cases hit : fuseFirst? rule skip xs with
  | none => exact refl _
  | some ys => exact of_fuseFirst? hr hc hit

end RefinesCost

end QuantumProgram.StraightLine
