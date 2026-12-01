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

/-- Prepending the same instruction preserves the rewrite specification. -/
theorem cons (h : RefinesCost act counted ys xs) (g : Gate) :
    RefinesCost act counted (g :: ys) (g :: xs) := by
  refine ⟨?_, Nat.succ_le_succ h.length_le, ?_⟩
  · simp only [denote_cons, h.denote_eq]
  · simp only [List.countP_cons]
    exact Nat.add_le_add_right h.countP_le _

/-- A right-to-left pass inherits the specification of its insertion step. -/
theorem foldr {step : Gate → List Gate → List Gate}
    (hstep : ∀ g xs, RefinesCost act counted (step g xs) (g :: xs)) (xs : List Gate) :
    RefinesCost act counted (xs.foldr step []) xs := by
  induction xs with
  | nil => exact refl []
  | cons g xs ih => exact (hstep g (xs.foldr step [])).trans (ih.cons g)

end RefinesCost

/-- A partial rewrite of a nonempty gate list, given its head and tail in execution order. -/
abbrev RewriteRule (Gate : Type*) := Gate → List Gate → Option (List Gate)

namespace RewriteRule

variable (rule : RewriteRule Gate)

/-- Apply one rewrite, retaining the input on a miss. -/
def step (g : Gate) (xs : List Gate) : List Gate := (rule g xs).getD (g :: xs)

/-- Try the rule at each gate, starting from the right. -/
def optimize (xs : List Gate) : List Gate := xs.foldr (step rule) []

/-- Local operator identities suffice for exactness, regardless of the size of the replacement. -/
theorem denote_optimize (act : Gate → UnitaryProgram H)
    (sound : ∀ g xs ys, rule g xs = some ys → denote act ys = denote act (g :: xs))
    (xs : List Gate) : denote act (optimize rule xs) = denote act xs := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    have tail : denote act (g :: optimize rule xs) = denote act (g :: xs) := by
      rw [denote_cons, denote_cons, ih]
    change denote act (step rule g (optimize rule xs)) = _
    unfold step
    cases hit : rule g (optimize rule xs) with
    | none => exact tail
    | some ys => exact (sound _ _ _ hit).trans tail

/-- Each successful rewrite suffices to certify the operator, length and selected gate count of
the whole pass. -/
theorem refinesCost_optimize {act : Gate → UnitaryProgram H} {counted : Gate → Bool}
    (sound : ∀ g xs ys, rule g xs = some ys → RefinesCost act counted ys (g :: xs))
    (xs : List Gate) : RefinesCost act counted (optimize rule xs) xs := by
  apply RefinesCost.foldr
  intro g tail
  unfold step
  cases hit : rule g tail with
  | none => exact RefinesCost.refl _
  | some ys => exact sound _ _ _ hit

/-- A gate pricing respected by each successful rewrite is respected by the whole pass. -/
theorem weightedCost_optimize_le (price : Gate → ℕ)
    (bound : ∀ g xs ys, rule g xs = some ys →
      weightedCost price ys ≤ weightedCost price (g :: xs)) (xs : List Gate) :
    weightedCost price (optimize rule xs) ≤ weightedCost price xs := by
  apply weightedCost_foldr_le
  intro g tail
  unfold step
  cases hit : rule g tail with
  | none => exact le_rfl
  | some ys => exact bound _ _ _ hit

end RewriteRule

end QuantumProgram.StraightLine
