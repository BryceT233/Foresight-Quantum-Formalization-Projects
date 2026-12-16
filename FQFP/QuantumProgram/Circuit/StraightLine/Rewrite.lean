/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine.Cost
public import FQFP.QuantumProgram.Circuit.Unitary

/-!
# Local rewrites of straight-line circuits

A rule inspects a gate and the suffix following it. On a hit it returns the entire rewritten
list, including the unconsumed suffix. A right-to-left pass tries the rule once at each original
gate. Successive passes may use different rules.
-/

@[expose] public section

namespace QuantumProgram.StraightLine

variable {Gate : Type*} {H : Qudit}

/-- An exact rewrite that increases neither total length nor the count of selected gates. -/
structure RefinesCost (act : Gate → UnitaryProgram H) (counted : Gate → Bool)
    (ys xs : List Gate) : Prop where
  /-- The two instruction lists have the same operator. -/
  denote_eq : denote act ys = denote act xs
  /-- The replacement has at most as many instructions. -/
  length_le : ys.length ≤ xs.length
  /-- The replacement has at most as many gates satisfying `counted`. -/
  countP_le : ys.countP counted ≤ xs.countP counted

namespace RefinesCost

variable {act : Gate → UnitaryProgram H} {counted : Gate → Bool} {xs ys zs : List Gate}

/-- Every certified rewrite respects a per-gate base price plus a surcharge for selected gates. -/
theorem weightedCost_le (h : RefinesCost act counted ys xs) (base extra : ℕ) :
    weightedCost (fun g => base + if counted g then extra else 0) ys ≤
      weightedCost (fun g => base + if counted g then extra else 0) xs := by
  rw [weightedCost_base_add_indicator, weightedCost_base_add_indicator]
  exact Nat.add_le_add (Nat.mul_le_mul_left base h.length_le)
    (Nat.mul_le_mul_left extra h.countP_le)

/-- An unchanged circuit satisfies the rewrite specification. -/
theorem refl (xs : List Gate) : RefinesCost act counted xs xs := ⟨rfl, le_rfl, le_rfl⟩

/-- Successive rewrites preserve the operator and the two cost bounds. -/
theorem trans (h₁ : RefinesCost act counted zs ys) (h₂ : RefinesCost act counted ys xs) :
    RefinesCost act counted zs xs :=
  ⟨h₁.denote_eq.trans h₂.denote_eq, h₁.length_le.trans h₂.length_le,
    h₁.countP_le.trans h₂.countP_le⟩

/-- Concatenating certified rewrites preserves exactness and both cost bounds. -/
theorem append {us vs : List Gate} (h₁ : RefinesCost act counted ys xs)
    (h₂ : RefinesCost act counted vs us) :
    RefinesCost act counted (ys ++ vs) (xs ++ us) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [denote_append, h₁.denote_eq, h₂.denote_eq]
  · simpa only [List.length_append] using Nat.add_le_add h₁.length_le h₂.length_le
  · simpa only [List.countP_append] using Nat.add_le_add h₁.countP_le h₂.countP_le

/-- An operator-preserving permutation of gates preserves their length and selected count. -/
theorem of_perm (perm : ys.Perm xs) (he : denote act ys = denote act xs) :
    RefinesCost act counted ys xs :=
  ⟨he, perm.length_eq.le, (perm.countP_eq counted).le⟩

/-- Prepending the same instruction preserves the rewrite specification. -/
theorem cons (h : RefinesCost act counted ys xs) (g : Gate) :
    RefinesCost act counted (g :: ys) (g :: xs) :=
  (refl [g]).append h

/-- A right-to-left pass inherits the specification of its insertion step. -/
theorem foldr {step : Gate → List Gate → List Gate}
    (hstep : ∀ g xs, RefinesCost act counted (step g xs) (g :: xs)) (xs : List Gate) :
    RefinesCost act counted (xs.foldr step []) xs := by
  simpa only [List.foldr_cons_nil] using
    (List.foldr_rel (l := xs) (f := step) (g := List.cons)
      (refl (act := act) (counted := counted) [])
      fun gate _ ys _ h => (hstep gate ys).trans (h.cons gate))

end RefinesCost

/-- A partial rewrite of a nonempty gate list, given its head and tail in execution order. -/
abbrev RewriteRule (Gate : Type*) := Gate → List Gate → Option (List Gate)

namespace RewriteRule

variable (rule : RewriteRule Gate)

/-- Apply one rewrite, retaining the input on a miss. -/
def step (g : Gate) (xs : List Gate) : List Gate := (rule g xs).getD (g :: xs)

/-- Certify a step by relating both its fallback and every successful replacement to the input. -/
theorem step_rel {r : List Gate → List Gate → Prop} (g : Gate) (xs : List Gate)
    (fallback : r (g :: xs) (g :: xs))
    (sound : ∀ ys, rule g xs = some ys → r ys (g :: xs)) :
    r (step rule g xs) (g :: xs) := by
  unfold step
  cases hit : rule g xs with
  | none => exact fallback
  | some ys => exact sound ys hit

/-- A choice between two partial rewrites inherits any relation certified by both rules. -/
theorem orElse_rel {r : List Gate → List Gate → Prop} {left right : RewriteRule Gate}
    (hleft : ∀ g xs ys, left g xs = some ys → r ys (g :: xs))
    (hright : ∀ g xs ys, right g xs = some ys → r ys (g :: xs))
    (g : Gate) (xs ys : List Gate) (hit : (left g xs <|> right g xs) = some ys) :
    r ys (g :: xs) := by
  rcases (Option.orElse_eq_some _ _ _).mp hit with h | ⟨_, h⟩
  · exact hleft g xs ys h
  · exact hright g xs ys h

/-- Try the rule at each gate, starting from the right. -/
def optimize (xs : List Gate) : List Gate := xs.foldr (step rule) []

/-- If every hit removes at least one gate, an entire scan either leaves the input unchanged
or strictly shortens it. In particular, equal lengths certify a fixed point. -/
theorem optimize_eq_or_length_lt
    (shorter : ∀ g xs ys, rule g xs = some ys → ys.length < (g :: xs).length)
    (xs : List Gate) : optimize rule xs = xs ∨ (optimize rule xs).length < xs.length := by
  induction xs with
  | nil => exact .inl rfl
  | cons g xs ih =>
    change step rule g (optimize rule xs) = g :: xs ∨
      (step rule g (optimize rule xs)).length < (g :: xs).length
    unfold step
    cases hit : rule g (optimize rule xs) with
    | none => exact ih.imp (congrArg (g :: ·)) Nat.succ_lt_succ
    | some ys =>
      right
      apply (shorter _ _ _ hit).trans_le
      exact Nat.succ_le_succ (ih.elim (fun h => (congrArg List.length h).le) Nat.le_of_lt)

/-- Local operator identities suffice for exactness, regardless of the size of the replacement. -/
theorem denote_optimize (act : Gate → UnitaryProgram H)
    (sound : ∀ g xs ys, rule g xs = some ys → denote act ys = denote act (g :: xs))
    (xs : List Gate) : denote act (optimize rule xs) = denote act xs := by
  simpa only [optimize, List.foldr_cons_nil] using
    (List.foldr_rel (l := xs) (f := step rule) (g := List.cons)
      (r := fun ys zs => denote act ys = denote act zs) (a := []) (b := []) rfl
      fun gate _ ys _ h =>
        (step_rel rule (r := fun us vs => denote act us = denote act vs)
          gate ys rfl (sound gate ys)).trans (by simp only [denote_cons, h]))

/-- Each successful rewrite suffices to certify the operator, length and selected gate count of
the whole pass. -/
theorem refinesCost_optimize {act : Gate → UnitaryProgram H} {counted : Gate → Bool}
    (sound : ∀ g xs ys, rule g xs = some ys → RefinesCost act counted ys (g :: xs))
    (xs : List Gate) : RefinesCost act counted (optimize rule xs) xs :=
  RefinesCost.foldr (fun g tail => step_rel rule (r := RefinesCost act counted)
    g tail (RefinesCost.refl _) (sound g tail)) xs

/-- A gate pricing respected by each successful rewrite is respected by the whole pass. -/
theorem weightedCost_optimize_le (price : Gate → ℕ)
    (bound : ∀ g xs ys, rule g xs = some ys →
      weightedCost price ys ≤ weightedCost price (g :: xs)) (xs : List Gate) :
    weightedCost price (optimize rule xs) ≤ weightedCost price xs :=
  weightedCost_foldr_le price (fun g tail =>
    step_rel rule (r := fun ys zs => weightedCost price ys ≤ weightedCost price zs)
      g tail le_rfl (bound g tail)) xs

end RewriteRule

end QuantumProgram.StraightLine
