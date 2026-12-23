/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.RandomBranch

/-! # Exact adaptive Clifford simulation

Evaluate a proposed transcript, following just one path. False records the
plus eigenvalue. An impossible or malformed transcript has mass zero. The
semantic specification composes the physical branches without normalization.

The work model counts row operations. One operation builds a signed check,
tests commutation, multiplies two rows, or updates a row under a gate or
reflection. Each uses a bounded number of passes over the two masks. This
excludes rational arithmetic and the user's classical control computation.
-/

@[expose] public section

open Qudit

namespace QuantumProgram.CliffordT.Tableau

open Exact

variable {n : ℕ}

/-- Measurement decision. The continuation computes only the requested frame. -/
structure Decision (n : ℕ) where
  /-- No fixed bit means a fair coin. -/
  fixed : Option Bool
  /-- Updated frame for the supplied bit, meaningful on nonzero branches. -/
  next : Bool → Frame n
  /-- Row operations for classification and one selected update. -/
  work : ℕ

/-- Exact rational conditional mass. -/
def Decision.mass (d : Decision n) (b : Bool) : ℚ :=
  match d.fixed with
  | none => 1 / 2
  | some c => if b = c then 1 else 0

/-- The selected outcome always has positive mass, even if a fixed bit overrides the coin. -/
theorem Decision.mass_getD_pos (d : Decision n) (coin : Bool) :
    0 < d.mass (d.fixed.getD coin) := by
  cases h : d.fixed <;> norm_num [mass, h]

/-- Number of callbacks in the two vector maps of a frame transformation. -/
def Frame.rows (t : Frame n) : ℕ := t.xs.size + t.zs.size

/-- Classify a check once. A pivot pays for building the signed axis and
transforming both vectors. A deterministic test leaves both vectors untouched. -/
def Frame.measure (t : Frame n) (a : Check n) : Decision n :=
  let (s, k) := t.scan (a.row false) (List.finRange n)
  match s with
  | .pivot i => ⟨none, fun b => t.transform (Row.reflect t.zs[i.val] (a.row b)),
      k + 2 + t.rows⟩
  | .residual q => ⟨some (q.phase == 2), fun _ => t, k + 1⟩

/-- Local simulation law including a zero-probability outcome. -/
theorem Frame.Represents.measure {t : Frame n} {ρ : Density (qubitMemory n)}
    (h : t.Represents ρ) (a : Check n) (b : Bool) :
    let d := t.measure a
    ∃ σ, (d.next b).Represents σ ∧ a.instrument.branch b ρ.op = (d.mass b : ℂ) • σ.op := by
  unfold Frame.measure
  generalize he : t.scan (a.row false) (List.finRange n) = sk
  obtain ⟨s, k⟩ := sk
  cases s with
  | pivot i =>
    obtain ⟨σ, hs, hb⟩ := h.random_branch a b i (h.pivot (congrArg Prod.fst he))
    exact ⟨σ, hs, by simpa [Decision.mass] using hb⟩
  | residual q =>
    refine ⟨ρ, h, ?_⟩
    rw [Check.instrument, Observable.signInstrument_branch_of_eigen _ _ ρ
      (h.residual a (congrArg Prod.fst he))]
    by_cases hh : b = (q.phase == 2) <;> simp [Decision.mass, hh]

/-- Linear row work per measurement, including construction of its signed rows. -/
theorem Frame.measure_work (t : Frame n) (a : Check n) : (t.measure a).work ≤ 5 * n + 2 := by
  have h := t.scan_cost (a.row false) (List.finRange n)
  unfold measure
  generalize t.scan (a.row false) (List.finRange n) = sk at *
  obtain ⟨s, k⟩ := sk
  cases s <;> simp [rows] at * <;> lia

/-- A finite adaptive stabilizer circuit. Only measurements consume a transcript bit. -/
inductive Circuit (n : ℕ) where
  | done
  | gate (g : Op n) (rest : Circuit n)
  | measure (a : Check n) (rest : Bool → Circuit n)

/-- Exact path mass, final frame, and the number of row operations executed. -/
structure Result (n : ℕ) where
  /-- Joint probability of the transcript. -/
  mass : ℚ
  /-- Conditional state when the mass is positive. -/
  frame : Frame n
  /-- Row work along the selected path. -/
  work : ℕ

namespace Circuit

/-- Maximum path length. Computing this bound visits both continuations at
each measurement. Neither simulation algorithm needs to evaluate it. -/
def height : Circuit n → ℕ
  | .done => 0
  | .gate _ c => c.height + 1
  | .measure _ f => max (f false).height (f true).height + 1

/-- Execute one record. Stop at the first impossible outcome, without
evaluating the unreachable continuation or charging for its rows. -/
def run : Circuit n → Frame n → List Bool → Result n
  | .done, t, bs => ⟨if bs.isEmpty then 1 else 0, t, 0⟩
  | .gate g c, t, bs =>
    let r := c.run (t.transform (update · g)) bs
    { r with work := t.rows + r.work }
  | .measure _ _, t, [] => ⟨0, t, 0⟩
  | .measure a f, t, b :: bs =>
    let d := t.measure a
    if d.mass b = 0 then ⟨0, t, d.work⟩
    else
      let r := (f b).run (d.next b) bs
      ⟨d.mass b * r.mass, r.frame, d.work + r.work⟩

/-- The probability factors even when the evaluator skips an impossible suffix. -/
theorem mass_measure_cons (a : Check n) (f : Bool → Circuit n) (t : Frame n)
    (b : Bool) (bs : List Bool) :
    ((measure a f).run t (b :: bs)).mass =
      (t.measure a).mass b * ((f b).run ((t.measure a).next b) bs).mass := by
  by_cases h : (t.measure a).mass b = 0 <;> simp [run, h]

/-- Independent semantics on arbitrary input operators via the gate channels
and the two physical measurement branches. -/
noncomputable def branch : Circuit n → List Bool → Superoperator (qubitMemory n) (qubitMemory n)
  | .done, [] => LinearMap.id
  | .done, _ :: _ => 0
  | .gate g c, bs => (c.branch bs).comp (native g).program.toChannel.toSuperoperator
  | .measure _ _, [] => 0
  | .measure a f, b :: bs => ((f b).branch bs).comp (a.instrument.branch b)

/-- Joint correctness for every path from any represented state. -/
theorem run_spec (c : Circuit n) {t : Frame n} {ρ : Density (qubitMemory n)}
    (h : t.Represents ρ) (bs : List Bool) :
    ∃ σ, (c.run t bs).frame.Represents σ ∧
      c.branch bs ρ.op = ((c.run t bs).mass : ℂ) • σ.op := by
  induction c generalizing t ρ bs with
  | done => exact ⟨ρ, h, by cases bs <;> simp [branch, run]⟩
  | gate g c ih =>
    obtain ⟨σ, hs, he⟩ := ih (h.gate g) bs
    exact ⟨σ, hs, he⟩
  | measure a f ih =>
    cases bs with
    | nil => exact ⟨ρ, h, by simp [branch, run]⟩
    | cons b bs =>
      obtain ⟨τ, ht, he⟩ := h.measure a b
      rw [run, branch, LinearMap.comp_apply, he, map_smul]
      dsimp only
      split
      · rename_i hz
        exact ⟨ρ, h, by simp [hz]⟩
      · obtain ⟨σ, hs, hb⟩ := ih b ht bs
        exact ⟨σ, hs, by simp only [hb, smul_smul, Rat.cast_mul]⟩

/-- The probability read from the unnormalized physical branch is exactly rational. -/
theorem probability (c : Circuit n) (bs : List Bool) :
    (c.branch bs (Frame.zeroState n).op).trace = ((c.run (Frame.initial n) bs).mass : ℂ) := by
  obtain ⟨σ, _, he⟩ := c.run_spec (Frame.represents_initial n) bs
  rw [he, Density.trace_smul_op]

/-- A possible record represents the normalized physical output. -/
theorem conditional (c : Circuit n) (bs : List Bool)
    (hp : (c.run (Frame.initial n) bs).mass ≠ 0) :
    let X := c.branch bs (Frame.zeroState n).op
    ∃ σ, (c.run (Frame.initial n) bs).frame.Represents σ ∧ σ.op = X.trace⁻¹ • X := by
  obtain ⟨σ, hs, he⟩ := c.run_spec (Frame.represents_initial n) bs
  refine ⟨σ, hs, ?_⟩
  rw [he, Density.trace_smul_op, inv_smul_smul₀ (by exact_mod_cast hp)]

/-- A single transcript requires linear row work per instruction. -/
theorem run_work (c : Circuit n) (t : Frame n) (bs : List Bool) :
    (c.run t bs).work ≤ c.height * (5 * n + 2) := by
  induction c generalizing t bs with
  | done => simp [run]
  | gate g c ih =>
    rw [run, height, Nat.succ_mul, Nat.add_comm (c.height * _)]
    exact Nat.add_le_add (by simp [Frame.rows]; lia) (ih _ _)
  | measure a f ih =>
    cases bs with
    | nil => exact Nat.zero_le _
    | cons b bs =>
      rw [run, height, Nat.succ_mul, Nat.add_comm (max _ _ * _)]
      dsimp only
      split
      · exact (t.measure_work a).trans (Nat.le_add_right _ _)
      · refine Nat.add_le_add (t.measure_work a) ((ih b _ _).trans (Nat.mul_le_mul_right _ ?_))
        cases b <;> simp

/-- Charging one row width for each row operation yields a quadratic bound. -/
theorem run_width_work (c : Circuit n) (t : Frame n) (bs : List Bool) :
    (c.run t bs).work * (n + 1) ≤ 5 * c.height * (n + 1) ^ 2 := by
  calc
    _ ≤ c.height * (5 * (n + 1)) * (n + 1) :=
      Nat.mul_le_mul_right _ ((c.run_work t bs).trans (Nat.mul_le_mul_left _ (by lia)))
    _ = _ := by ring

end Circuit

end QuantumProgram.CliffordT.Tableau
