/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine.Pass
public import Mathlib.Data.List.SplitBy
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Comparing exact circuit transformations

Score complete candidates, including the identity. Strict improvement retains the input on
ties. A candidate may use a locally expensive intermediate representation.
-/

@[expose] public section

namespace QuantumProgram

variable {α β : Type*} {R : α → α → Prop}

/-- Compare complete outputs of certified passes using a caller-supplied objective. -/
def Pass.best [LinearOrder β] (score : α → β) (refl : ∀ a, R a a)
    (ps : List (Pass α R)) : Pass α (fun y x => R y x ∧ score y ≤ score x) :=
  ps.foldl (fun best p => {
    run := fun x => let y := p.run x; let z := best.run x; if score y < score z then y else z
    sound := by
      intro x
      dsimp only
      split
      · exact ⟨p.sound x, le_trans (le_of_lt ‹_›) (best.sound x).2⟩
      · exact best.sound x
  }) ⟨id, fun x => ⟨refl x, le_rfl⟩⟩

/-- The selected score is no larger than the score of any supplied candidate. -/
theorem Pass.best_le [LinearOrder β] (score : α → β) (refl : ∀ a, R a a)
    {ps : List (Pass α R)} {p : Pass α R} (hp : p ∈ ps) (x : α) :
    score ((Pass.best score refl ps).run x) ≤ score (p.run x) := by
  induction ps using List.reverseRecOn with
  | nil => contradiction
  | append_singleton ps q ih =>
    have step : score ((Pass.best score refl (ps ++ [q])).run x) =
        min (score (q.run x)) (score ((Pass.best score refl ps).run x)) := by
      simp only [Pass.best, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split
      · exact (min_eq_left (le_of_lt ‹_›)).symm
      · exact (min_eq_right (le_of_not_gt ‹_›)).symm
    rw [step]
    rcases List.mem_append.mp hp with h | h
    · exact le_trans (min_le_right _ _) (ih h)
    · obtain rfl := List.mem_singleton.mp h
      exact min_le_left _ _

namespace StraightLine

/-- Process maximal runs of admitted instructions. Each barrier is a singleton run. -/
def mapRuns (admit : α → Bool) (f : List α → List α) (xs : List α) :=
  (xs.splitBy (fun a b => admit a && admit b)).flatMap f

/-- Lift an append-compatible specification from blocks to circuits. -/
theorem mapRuns_rel {S : List α → List α → Prop} (admit : α → Bool) (f : List α → List α)
    (nil : S [] []) (append : ∀ {xs ys us vs}, S xs ys → S us vs → S (xs ++ us) (ys ++ vs))
    (block : ∀ gs, S (f gs) gs) (gs : List α) : S (mapRuns admit f gs) gs := by
  have blocks_rel (blocks : List (List α)) : S (blocks.flatMap f) blocks.flatten := by
    induction blocks with
    | nil => exact nil
    | cons b _ ih => exact append (block b) ih
  have h := blocks_rel (gs.splitBy (fun a b => admit a && admit b))
  rwa [List.flatten_splitBy] at h

variable {H : Qudit} {G K : Type*}

/-- Translate an instruction sequence, abandoning a block on any unsupported primitive. -/
def translate? (emit : G → Option (List K)) (xs : List G) : Option (List K) :=
  (xs.mapM emit).map List.flatten

/-- Partial translation preserves the exact operator whenever all instructions translate. -/
theorem denote_translate (act : G → UnitaryProgram H) (act' : K → UnitaryProgram H)
    {emit : G → Option (List K)}
    (sound : ∀ {g ys}, emit g = some ys → denote act' ys = (act g).toOperator)
    {xs ys} (h : translate? emit xs = some ys) : denote act' ys = denote act xs := by
  obtain ⟨pieces, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  clear h
  induction xs generalizing pieces with
  | nil => obtain rfl := Option.some.inj hp; rfl
  | cons g xs ih =>
    rw [List.mapM_cons] at hp
    obtain ⟨p, he, hs⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨ps, hps, ht⟩ := Option.bind_eq_some_iff.mp hs
    obtain rfl := Option.some.inj ht
    rw [List.flatten_cons, denote_append, sound he, ih _ hps, denote_cons]

theorem denote_mapRuns (act : G → UnitaryProgram H) (admit : G → Bool)
    {f : List G → List G} (sound : ∀ gs, denote act (f gs) = denote act gs) (gs : List G) :
    denote act (mapRuns admit f gs) = denote act gs := by
  refine mapRuns_rel (S := fun xs ys => denote act xs = denote act ys)
    admit f rfl ?_ sound gs
  intro xs ys us vs h k
  rw [denote_append, denote_append, h, k]

/-- Insert an instruction after the initial run of gates it can cross. -/
def movePast (cross : G → G → Bool) (g : G) : List G → List G
  | [] => [g]
  | h :: xs => if cross g h then h :: movePast cross g xs else g :: h :: xs

/-- Move selected gates across commuting neighbors, processing the suffix first. -/
theorem denote_reorder (act : G → UnitaryProgram H) (cross : G → G → Bool)
    (comm : ∀ {g h}, cross g h → Commute (act g).toOperator (act h).toOperator)
    (gs : List G) : denote act (gs.foldr (movePast cross) []) = denote act gs := by
  have move (g : G) (xs : List G) : denote act (movePast cross g xs) = denote act (g :: xs) := by
    induction xs with
    | nil => rfl
    | cons h xs ih =>
      rw [movePast]
      split
      · rw [denote_swap_cons act (comm ‹_›) xs, denote_cons, denote_cons act h, ih]
      · rfl
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [List.foldr_cons, move, denote_cons, ih, denote_cons]

/-- A schedule with arbitrary natural gate durations. Even a zero-duration multi-wire
gate synchronizes the clocks of all its operands. -/
def durationDepth {n : ℕ} (operands : α → (k : ℕ) × (Fin k ↪ Fin n))
    (duration : α → ℕ) (gs : List α) : ℕ :=
  let finish := gs.foldl (fun last g =>
    let s := gateSupport operands g
    let t := s.sup fun i => last i + duration g
    s.piecewise (fun _ => t) last) (fun _ => 0)
  Finset.univ.sup finish

/-- Transformations with exact operator semantics and no a priori cost restriction. -/
abbrev ExactPass (act : G → UnitaryProgram H) :=
  Pass (List G) (fun ys xs => denote act ys = denote act xs)

/-- Stable priority insertion subject to a certified commutation test. -/
def prioritize (selected : G → Bool) (later : Bool) (canPass : G → G → Bool) (gs : List G) :=
  gs.foldr (movePast fun g h => selected g == later && selected h != later && canPass g h) []

theorem denote_prioritize (act : G → UnitaryProgram H) (selected : G → Bool) (later : Bool)
    {canPass : G → G → Bool}
    (comm : ∀ {g h}, canPass g h → Commute (act g).toOperator (act h).toOperator) (gs : List G) :
    denote act (prioritize selected later canPass gs) = denote act gs :=
  denote_reorder act (fun g h => selected g == later && selected h != later && canPass g h)
    (fun h => comm (Bool.and_eq_true_iff.mp h).2) gs

variable {P Q : List G → List G → Prop}

/-- Require both default budgets on each candidate before comparing objective scores. -/
def protect (counted : G → Bool) (refl : ∀ xs, Q xs xs)
    (bound : ∀ {ys xs}, P ys xs → ys.length ≤ xs.length → ys.countP counted ≤ xs.countP counted →
      Q ys xs) (p : Pass (List G) P) : Pass (List G) Q where
  run xs :=
    let ys := p.run xs
    if ys.length ≤ xs.length ∧ ys.countP counted ≤ xs.countP counted then ys else xs
  sound xs := by
    dsimp only
    split
    · rename_i h
      exact bound (p.sound xs) h.1 h.2
    · exact refl _

/-- Minimize a score while also respecting length and the designated gate budget. -/
def bestBounded [LinearOrder β] (counted : G → Bool) (score : List G → β)
    (refl : ∀ xs, Q xs xs)
    (bound : ∀ {ys xs}, P ys xs → ys.length ≤ xs.length → ys.countP counted ≤ xs.countP counted →
      Q ys xs) (ps : List (Pass (List G) P)) :
    Pass (List G) (fun ys xs => Q ys xs ∧ score ys ≤ score xs) :=
  Pass.best score refl (ps.map (protect counted refl bound))

end StraightLine
end QuantumProgram
