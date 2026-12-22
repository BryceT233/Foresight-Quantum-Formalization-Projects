/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Pairwise

/-!
# Unit-duration depth of straight-line circuits

Each instruction keeps its position in the list and receives a layer number. Occupied wires
must see strictly increasing positive layers. A zero-wire instruction receives layer zero
in the earliest schedule and consumes no physical layer.
-/

@[expose] public section

namespace QuantumProgram.StraightLine

variable {Gate : Type*} {n : ℕ} (operands : Gate → (k : ℕ) × (Fin k ↪ Fin n))

/-- Physical wires used by one instruction. -/
def gateSupport (g : Gate) : Finset (Fin n) := Finset.univ.map (operands g).2

/-- Schedule a suffix given the last layer already occupied on each wire. -/
def earliestScheduleFrom (last : Fin n → ℕ) : List Gate → List (Gate × ℕ)
  | [] => []
  | g :: gs =>
    let s := gateSupport operands g
    let t := s.sup fun i => last i + 1
    (g, t) :: earliestScheduleFrom (s.piecewise (fun _ => t) last) gs

/-- Assign the earliest possible layer to each instruction in execution order. -/
def earliestSchedule (gs : List Gate) : List (Gate × ℕ) :=
  earliestScheduleFrom operands (fun _ => 0) gs

/-- The largest assigned layer, or zero for an empty schedule. -/
def scheduleDepth (xs : List (Gate × ℕ)) : ℕ := xs.foldr (fun p d => max p.2 d) 0

/-- Minimum parallel depth when gates take one layer and each wire keeps its instruction order. -/
def depth (gs : List Gate) : ℕ := scheduleDepth (earliestSchedule operands gs)

theorem depth_nil : depth operands [] = 0 := rfl

/-- A zero-wire instruction occupies no layer and leaves all wires available to the suffix. -/
theorem depth_cons_of_gateSupport_empty {g : Gate} (hg : gateSupport operands g = ∅)
    (gs : List Gate) : depth operands (g :: gs) = depth operands gs := by
  simp [depth, earliestSchedule, earliestScheduleFrom, hg, scheduleDepth, Finset.piecewise_same]

/-- Wire-order constraints for a schedule that starts with given wire availability. -/
def IsScheduleFrom (last : Fin n → ℕ) (xs : List (Gate × ℕ)) : Prop :=
  (∀ p ∈ xs, ∀ i ∈ gateSupport operands p.1, last i < p.2) ∧
    xs.Pairwise (fun a b => ∀ i ∈ gateSupport operands a.1, i ∈ gateSupport operands b.1 →
      a.2 < b.2)

/-- Every gate touching a wire has a positive layer, and gates sharing a wire keep strict order. -/
def IsSchedule (xs : List (Gate × ℕ)) : Prop := IsScheduleFrom operands (fun _ => 0) xs

/-- In a legal schedule, any two instructions assigned the same layer have disjoint supports. -/
theorem IsSchedule.pairwise_disjoint {xs : List (Gate × ℕ)} (h : IsSchedule operands xs) :
    xs.Pairwise (fun a b => a.2 = b.2 →
      Disjoint (gateSupport operands a.1) (gateSupport operands b.1)) := by
  apply h.2.imp
  intro a b hab he
  exact Finset.disjoint_left.mpr fun _ ha hb => (hab _ ha hb).ne he

private theorem fits_mono {a b : Fin n → ℕ} (hab : ∀ i, a i ≤ b i) {xs : List (Gate × ℕ)}
    (h : IsScheduleFrom operands b xs) : IsScheduleFrom operands a xs :=
  ⟨fun p hp i hi => (hab i).trans_lt (h.1 p hp i hi), h.2⟩

private theorem fits_cons {last : Fin n → ℕ} {g : Gate} {t : ℕ} {xs : List (Gate × ℕ)} :
    IsScheduleFrom operands last ((g, t) :: xs) ↔
      (∀ i ∈ gateSupport operands g, last i < t) ∧
        IsScheduleFrom operands ((gateSupport operands g).piecewise (fun _ => t) last) xs := by
  simp only [IsScheduleFrom, List.forall_mem_cons, List.pairwise_cons]
  constructor
  · rintro ⟨⟨hg, hs⟩, hpair, htail⟩
    refine ⟨hg, ?_, htail⟩
    intro p hp i hi
    by_cases h : i ∈ gateSupport operands g
    · simpa [Finset.piecewise, h] using hpair p hp i h hi
    · simpa [Finset.piecewise, h] using hs p hp i hi
  · rintro ⟨hg, hs, htail⟩
    refine ⟨⟨hg, ?_⟩, ?_, htail⟩
    · intro p hp i hi
      have h := hs p hp i hi
      by_cases hg' : i ∈ gateSupport operands g
      · exact (hg i hg').trans (by simpa [Finset.piecewise, hg'] using h)
      · simpa [Finset.piecewise, hg'] using h
    · intro p hp i hg' hi
      simpa [Finset.piecewise, hg'] using hs p hp i hi

/-- Erasing the layer numbers recovers the original instruction list. -/
theorem map_fst_earliestSchedule (gs : List Gate) :
    (earliestSchedule operands gs).map Prod.fst = gs := by
  suffices ∀ last, (earliestScheduleFrom operands last gs).map Prod.fst = gs from this _
  induction gs with
  | nil => intro last; rfl
  | cons g gs ih => intro last; simp [earliestScheduleFrom, ih]

/-- The earliest schedule respects all wire dependencies, including within a parallel layer. -/
theorem isSchedule_earliestSchedule (gs : List Gate) : IsSchedule operands
    (earliestSchedule operands gs) := by
  suffices ∀ last, IsScheduleFrom operands last (earliestScheduleFrom operands last gs) from this _
  induction gs with
  | nil => simp [earliestScheduleFrom, IsScheduleFrom]
  | cons g gs ih =>
    intro last
    exact (fits_cons operands).2 ⟨fun _ hi => Finset.le_sup (f := fun i => last i + 1) hi, ih _⟩

/-- Any assignment respecting the wire dependencies has depth at least the computed depth. -/
theorem depth_le_scheduleDepth {xs : List (Gate × ℕ)} (h : IsSchedule operands xs) :
    depth operands (xs.map Prod.fst) ≤ scheduleDepth xs := by
  suffices ∀ last, IsScheduleFrom operands last xs →
      scheduleDepth (earliestScheduleFrom operands last (xs.map Prod.fst)) ≤ scheduleDepth xs from
    this _ h
  clear h
  induction xs with
  | nil => intro last _; exact le_rfl
  | cons p xs ih =>
    obtain ⟨g, t⟩ := p
    intro last hs
    obtain ⟨hg, ht⟩ := (fits_cons operands).1 hs
    have hle : (gateSupport operands g).sup (fun i => last i + 1) ≤ t := Finset.sup_le hg
    apply max_le_max hle
    apply ih
    exact fits_mono operands ((gateSupport operands g).piecewise_le_piecewise
      (fun _ => hle) le_rfl) ht

/-- The earliest schedule uses at most one layer per selected instruction when
every omitted instruction has empty support. -/
theorem depth_le_countP (select : Gate → Bool)
    (h : ∀ g, select g = false → gateSupport operands g = ∅) (gs : List Gate) :
    depth operands gs ≤ gs.countP select := by
  suffices ∀ (b : ℕ) (last : Fin n → ℕ), (∀ i, last i ≤ b) →
      scheduleDepth (earliestScheduleFrom operands last gs) ≤ b + gs.countP select by
    simpa only [depth, earliestSchedule, Nat.zero_add] using this 0 (fun _ => 0) (fun _ => le_rfl)
  induction gs with
  | nil => exact fun _ _ _ => Nat.zero_le _
  | cons g gs ih =>
    intro b last hb
    cases hg : select g with
    | false =>
      rw [earliestScheduleFrom, h g hg]
      simpa [scheduleDepth, List.countP_cons, hg] using ih b last hb
    | true =>
      let s := gateSupport operands g
      let t := s.sup fun i => last i + 1
      have ht : t ≤ b + 1 := Finset.sup_le fun i _ => Nat.succ_le_succ (hb i)
      have hs : ∀ i, s.piecewise (fun _ => t) last i ≤ b + 1 := by
        intro i
        rw [Finset.piecewise]
        split
        · exact ht
        · exact (hb i).trans (Nat.le_succ _)
      rw [List.countP_cons, ite_eq_left hg, ← Nat.add_assoc, Nat.add_right_comm]
      exact max_le (ht.trans (Nat.le_add_right _ _)) (ih _ _ hs)

end QuantumProgram.StraightLine
