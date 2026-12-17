/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine.Fusion

/-!
# Commuting windows and iteration of circuit passes

Each bypassed gate moves to the left of the entire prefix collected so far.
The template sees only that prefix. No exchanges are committed on a miss.
-/

@[expose] public section

namespace QuantumProgram.StraightLine

variable {G : Type*}

/-- Run at most the given number of passes, repeating only after a strict length decrease. -/
def repeatShortening (pass : List G → List G) :
    ℕ → List G → List G
  | 0, gs => gs
  | k + 1, gs =>
    let ys := pass gs
    if ys.length < gs.length then repeatShortening pass k ys else ys

/-- Lift a transitive specification through bounded iteration. -/
theorem repeatShortening_rel {R : List G → List G → Prop}
    {pass : List G → List G}
    (refl : ∀ xs, R xs xs) (trans : ∀ {xs ys zs}, R xs ys → R ys zs → R xs zs)
    (step : ∀ xs, R (pass xs) xs) (k : ℕ) (xs : List G) :
    R (repeatShortening pass k xs) xs := by
  induction k generalizing xs with
  | zero => exact refl xs
  | succ k ih =>
    simp only [repeatShortening]
    split
    · exact trans (ih _) (step xs)
    · exact step xs

/-- A strictly shortening pass reaches a fixed point within the input length. -/
theorem repeatShortening_fixed {pass : List G → List G}
    (progress : ∀ xs, pass xs = xs ∨ (pass xs).length < xs.length)
    (k : ℕ) (xs : List G) (hk : xs.length ≤ k) :
    pass (repeatShortening pass k xs) = repeatShortening pass k xs := by
  induction k generalizing xs with
  | zero => exact (progress xs).resolve_right (by lia)
  | succ k ih =>
    simp only [repeatShortening]
    split
    · exact ih (pass xs) (by lia)
    · exact congrArg pass ((progress xs).resolve_right (by assumption))

/-- Accept only strict improvements, even for custom length-preserving rules. -/
def shorten (pass : List G → List G) (xs : List G) : List G :=
  let ys := pass xs
  if ys.length < xs.length then ys else xs

/-- Compare list spines in lockstep. Pass the reconstructed candidate to the continuation
only on strict improvement. This shares the traversal with the next round during reduction,
so comparing lengths does not repeatedly unfold every previous synthesis pass. -/
def ifShorter : List G → List G → (List G → List G) → List G → List G
  | _, [], _, fallback => fallback
  | [], _ :: _, f, _ => f []
  | y :: ys, _ :: xs, f, fallback => ifShorter ys xs (fun zs => f (y :: zs)) fallback

/-- Compiled code can reuse the candidate directly. -/
def ifShorterLength (ys xs : List G) (f : List G → List G) (fallback : List G) : List G :=
  if ys.length < xs.length then f ys else fallback

@[csimp] theorem ifShorter_eq : @ifShorter = @ifShorterLength := by
  funext G ys xs f fallback
  induction ys generalizing xs f with
  | nil => cases xs <;> simp [ifShorter, ifShorterLength]
  | cons y ys ih =>
    cases xs with
    | nil => simp [ifShorter, ifShorterLength]
    | cons x xs => rw [ifShorter, ih]; simp [ifShorterLength]

/-- At most one successful round per original instruction. -/
def iterateShorter (pass : List G → List G) : ℕ → List G → List G
  | 0, xs => xs
  | k + 1, xs => ifShorter (pass xs) xs (iterateShorter pass k) xs

private theorem iterateShorter_eq (pass : List G → List G) (k : ℕ) (xs : List G) :
    iterateShorter pass k xs = repeatShortening (shorten pass) k xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [iterateShorter, ifShorter_eq, ifShorterLength, repeatShortening, shorten]
    by_cases h : (pass xs).length < xs.length <;> simp [h, ih]

/-- Iterate a complete pipeline while its output gets shorter. -/
def stabilize (pass : List G → List G) (xs : List G) :=
  iterateShorter pass xs.length xs

/-- Relate the single-traversal implementation to the bounded fixed-point specification. -/
theorem stabilize_eq (pass : List G → List G) (xs : List G) :
    stabilize pass xs = repeatShortening (shorten pass) xs.length xs :=
  iterateShorter_eq pass xs.length xs

/-- Iteration preserves any reflexive, transitive pass specification. -/
theorem stabilize_rel {R : List G → List G → Prop} {pass : List G → List G}
    (refl : ∀ xs, R xs xs) (trans : ∀ {xs ys zs}, R xs ys → R ys zs → R xs zs)
    (step : ∀ xs, R (pass xs) xs) (xs : List G) : R (stabilize pass xs) xs := by
  rw [stabilize_eq]
  refine repeatShortening_rel refl trans ?_ _ _
  intro ys
  simp only [shorten]
  split
  · exact step _
  · exact refl _

/-- A second call cannot expose another strict improvement. -/
theorem stabilize_idempotent (pass : List G → List G) (xs : List G) :
    stabilize pass (stabilize pass xs) = stabilize pass xs := by
  have fixed : shorten pass (stabilize pass xs) = stabilize pass xs := by
    rw [stabilize_eq]
    refine repeatShortening_fixed ?_ _ _ le_rfl
    intro ys
    simp only [shorten]
    split
    · exact .inr ‹_›
    · exact .inl rfl
  rw [stabilize_eq pass (stabilize pass xs)]
  cases (stabilize pass xs).length <;> simp [repeatShortening, fixed]

namespace RewriteRule

/-- Run a right-to-left scan and hand the result to the next pass. Branching on each hit
before continuing keeps successive passes from re-evaluating the same suffix. -/
def scanThen (rule : RewriteRule G) :
    List G → (List G → List G) → List G
  | [], f => f []
  | g :: xs, f => scanThen rule xs fun ys =>
    match rule g ys with
    | some zs => f zs
    | none => f (g :: ys)

/-- A scan with a continuation implements ordinary pass composition. -/
theorem scanThen_apply (rule : RewriteRule G) (xs : List G) (f : List G → List G) :
    scanThen rule xs f = f (optimize rule xs) := by
  induction xs generalizing f with
  | nil => rfl
  | cons g xs ih =>
    rw [scanThen, ih]
    change _ = f (step rule g (optimize rule xs))
    unfold step
    cases rule g (optimize rule xs) <;> rfl

/-- Compiled code shares the fold result without allocating a continuation per gate. -/
def scanThenFold (rule : RewriteRule G) (xs : List G) (f : List G → List G) :=
  f (optimize rule xs)

@[csimp] theorem scanThen_eq : @scanThen = @scanThenFold := by
  funext G rule xs f
  exact scanThen_apply rule xs f

/-- Gather the next `k` selected gates, moving other commuting gates before the window. -/
def gather (rule : RewriteRule G) (keep : G → Bool) (pass : G → G → Bool)
    (g : G) (part : List G) (k : ℕ) (xs : List G) : Option (List G) :=
  match k, xs with
  | 0, tail => (rule g part).map (· ++ tail)
  | _ + 1, [] => none
  | m + 1, h :: tail =>
    if keep h then gather rule keep pass g (part ++ [h]) m tail
    else if (g :: part).all (pass h) then
      (gather rule keep pass g part (m + 1) tail).map (h :: ·)
    else none
termination_by structural xs

/-- Tail-recursive search with a reversed buffer for the bypassed instructions. -/
def gatherTR (rule : RewriteRule G) (keep : G → Bool) (pass : G → G → Bool)
    (g : G) (part : List G) (k : ℕ) (xs : List G) : Option (List G) :=
  go [] part k xs
where
  /-- Restore the bypassed gates only after a successful match. -/
  go (skip part : List G) (k : ℕ) (xs : List G) : Option (List G) :=
    match k, xs with
    | 0, tail => (rule g part).map fun ys => skip.reverseAux (ys ++ tail)
    | _ + 1, [] => none
    | m + 1, h :: tail =>
      if keep h then go skip (part ++ [h]) m tail
      else if (g :: part).all (pass h) then go (h :: skip) part (m + 1) tail
      else none
  termination_by structural xs

private theorem gatherTR_go_eq (rule : RewriteRule G) (keep : G → Bool) (pass : G → G → Bool)
    (g : G) (skip part : List G) (k : ℕ) (xs : List G) :
    gatherTR.go rule keep pass g skip part k xs =
      (gather rule keep pass g part k xs).map (skip.reverse ++ ·) := by
  induction xs generalizing skip part k with
  | nil => cases k <;> simp [gatherTR.go, gather]
  | cons h xs ih =>
    cases k with
    | zero => simp [gatherTR.go, gather, Function.comp_def]
    | succ k =>
      rw [gatherTR.go, gather]
      split
      · exact ih _ _ _
      · split <;> simp [ih, Function.comp_def, List.append_assoc]

/-- Long gaps in the input do not consume stack space in the compiled matcher. -/
@[csimp] theorem gather_eq_gatherTR : @gather = @gatherTR := by
  funext G rule keep pass g part k xs
  simp [gatherTR, gatherTR_go_eq]

/-- Extend an adjacent template to a window with `k` further selected instructions. -/
def across (rule : RewriteRule G) (k : ℕ) (keep pass : G → G → Bool) : RewriteRule G :=
  fun g => gather rule (keep g) pass g [] k

private theorem gather_rel {R : List G → List G → Prop} {rule : RewriteRule G}
    {keep : G → Bool} {pass : G → G → Bool}
    (localRule : ∀ g part ys, rule g part = some ys → R ys (g :: part))
    (append : ∀ {ys xs}, R ys xs → ∀ tail, R (ys ++ tail) (xs ++ tail))
    (move : ∀ {ys p xs h}, R ys (p ++ xs) → (∀ j ∈ p, pass h j = true) →
      R (h :: ys) (p ++ h :: xs))
    (g : G) (part : List G) (k : ℕ) (xs ys : List G)
    (hit : gather rule keep pass g part k xs = some ys) : R ys ((g :: part) ++ xs) := by
  induction xs generalizing part k ys with
  | nil =>
    cases k with
    | zero =>
      obtain ⟨_, he, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact append (localRule _ _ _ he) _
    | succ => contradiction
  | cons h xs ih =>
    cases k with
    | zero =>
      obtain ⟨_, he, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact append (localRule _ _ _ he) _
    | succ k =>
      rw [gather] at hit
      split at hit
      · simpa only [List.cons_append, List.append_assoc, List.nil_append] using
          ih _ _ _ hit
      · split at hit
        · obtain ⟨_, he, rfl⟩ := Option.map_eq_some_iff.mp hit
          exact move (ih _ _ _ he) (List.all_eq_true.mp ‹_›)
        · contradiction

/-- A commuting window inherits both cost bounds and the exact operator identity. -/
theorem across_spec {H : Qudit} {act : G → UnitaryProgram H} {counted : G → Bool}
    {rule : RewriteRule G} {keep pass : G → G → Bool} {k : ℕ}
    (localRule : ∀ g part ys, rule g part = some ys → RefinesCost act counted ys (g :: part))
    (comm : ∀ {g h}, pass g h = true → Commute (act g).toOperator (act h).toOperator)
    (g : G) (xs ys : List G) (hit : across rule k keep pass g xs = some ys) :
    RefinesCost act counted ys (g :: xs) := by
  refine gather_rel localRule (fun h tail => h.append (.refl tail)) ?_ g [] k xs ys hit
  intro us p tail h hr hp
  refine (hr.cons h).trans (.of_perm List.perm_middle.symm ?_)
  have hc := commute_denote act (g := h) (mid := p) (fun j hj => comm (hp j hj))
  simp only [denote_cons, denote_append, mul_assoc, hc.eq]

/-- Pricing a commuting window requires only the price bound of the adjacent template. -/
theorem weightedCost_across_le (price : G → ℕ) {rule : RewriteRule G}
    {keep pass : G → G → Bool} {k : ℕ}
    (bound : ∀ g part ys, rule g part = some ys →
      weightedCost price ys ≤ weightedCost price (g :: part))
    (g : G) (xs ys : List G) (hit : across rule k keep pass g xs = some ys) :
    weightedCost price ys ≤ weightedCost price (g :: xs) := by
  refine gather_rel (R := fun us vs => weightedCost price us ≤ weightedCost price vs)
    bound (weightedCost_append_le price) ?_ g [] k xs ys hit
  intro us p tail h hr _
  have perm : (p ++ h :: tail).Perm (h :: (p ++ tail)) := List.perm_middle
  rw [weightedCost_eq_of_perm price perm]
  exact Nat.add_le_add_left hr _

end RewriteRule
end QuantumProgram.StraightLine
