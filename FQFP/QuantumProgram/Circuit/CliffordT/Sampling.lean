/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Simulator

/-! # Sampling adaptive measurement records

One independent bit is reserved for each measurement, including deterministic
ones. Use `sample?` to detect tape exhaustion on the chosen path. The specification averages over
all bit tapes of a given length and agrees with the physical branch trace.

For example, measure X twice on the first wire of a fresh register.

```lean
open QuantumProgram.CliffordT.Tableau

def twice : Circuit 1 :=
  .measure ⟨1, 0, false⟩ fun _ => .measure ⟨1, 0, false⟩ fun _ => .done

#eval (twice.sample? (Frame.initial 1) [true, false]).map Prod.fst  -- some [true, true]
#eval twice.sample? (Frame.initial 1) [true]  -- none
#eval (twice.run (Frame.initial 1) [true, true]).mass   -- 1/2
#eval (twice.run (Frame.initial 1) [true, false]).mass  -- 0
```

All input masks are little-endian. A common bit in both masks contributes
one Y. A negative check exchanges the two outcome labels.
-/

@[expose] public section

open Qudit

namespace QuantumProgram.CliffordT.Tableau

open Exact

variable {n : ℕ}

namespace Circuit

/-- Checked sampling. Return none immediately if a measurement has no
reserved bit. Gate-only paths need no tape. No traversal of unused
continuations or computation of the circuit height is required. -/
def sample? : Circuit n → Frame n → List Bool → Option (List Bool × ℕ)
  | .done, _, _ => some ([], 0)
  | .gate g c, t, coins =>
    (c.sample? (t.transform (update · g)) coins).map fun r => (r.1, t.rows + r.2)
  | .measure _ _, _, [] => none
  | .measure a f, t, coin :: coins =>
    let d := t.measure a
    let b := d.fixed.getD coin
    ((f b).sample? (d.next b) coins).map fun r => (b :: r.1, d.work + r.2)

/-- Total replay with false padding. Padding can bias random outcomes.
Prefer `sample?` when the number of available bits may be insufficient. -/
def sample : Circuit n → Frame n → List Bool → List Bool × ℕ
  | .done, _, _ => ([], 0)
  | .gate g c, t, coins =>
    let r := c.sample (t.transform (update · g)) coins
    (r.1, t.rows + r.2)
  | .measure a f, t, coins =>
    let d := t.measure a
    let b := d.fixed.getD (coins.headD false)
    let r := (f b).sample (d.next b) coins.tail
    (b :: r.1, d.work + r.2)

/-- The checked sampler accepts precisely the paths with sufficient tape,
returning the same transcript and row work as total replay. -/
theorem sample?_eq (c : Circuit n) (t : Frame n) (coins : List Bool) :
    c.sample? t coins = if (c.sample t coins).1.length ≤ coins.length then
      some (c.sample t coins) else none := by
  induction c generalizing t coins with
  | done => simp [sample?, sample]
  | gate g c ih =>
    simp only [sample?, sample, ih]
    rw [apply_ite (Option.map _)]
    rfl
  | measure a f ih =>
    cases coins with
    | nil => simp [sample?, sample]
    | cons coin coins =>
      simp only [sample?, sample, List.headD_cons, List.tail_cons, ih,
        List.length_cons, Nat.succ_le_succ_iff]
      split_ifs <;> rfl

/-- The sampler uses exactly the row work of evaluating its chosen path. -/
theorem sample_work (c : Circuit n) (t : Frame n) (coins : List Bool) :
    (c.sample t coins).2 = (c.run t (c.sample t coins).1).work := by
  induction c generalizing t coins with
  | done => rfl
  | gate g c ih => simp only [sample, run, ih]
  | measure a f ih =>
    simp only [sample, run, ite_eq_right (Decision.mass_getD_pos _ _).ne', ih]

/-- Expectation under independent uniform bits. Only used in the specification. -/
def average : ℕ → (List Bool → ℚ) → ℚ
  | 0, f => f []
  | k + 1, f => (average k (fun l => f (false :: l)) +
      average k (fun l => f (true :: l))) / 2

private theorem average_const (k : ℕ) (x : ℚ) : average k (fun _ => x) = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [average, ih]; ring

private theorem average_cons (k : ℕ) (fixed : Option Bool)
    (f : Bool → List Bool → List Bool) (b : Bool) (bs : List Bool) :
    average (k + 1) (fun l =>
      let a := fixed.getD (l.headD false)
      if a :: f a l.tail = b :: bs then 1 else 0) =
    (match fixed with
    | none => (1 / 2 : ℚ)
    | some a => if b = a then 1 else 0) *
      average k (fun l => if f b l = bs then 1 else 0) := by
  rcases fixed with _ | a
  · cases b <;> simp [average, average_const] <;> ring
  · by_cases h : b = a
    · subst a; simp [average]
    · simp [average, h, Ne.symm h, average_const]

private theorem sample_mass_aux (c : Circuit n) (t : Frame n) (bs : List Bool) {k : ℕ}
    (hk : c.height ≤ k ∨ bs.length ≤ k) :
    average k (fun l => if (c.sample t l).1 = bs then 1 else 0) = (c.run t bs).mass := by
  induction c generalizing t bs k with
  | done => cases bs <;> simp [sample, run, average_const]
  | gate g c ih =>
    rw [height] at hk
    exact ih (t.transform (update · g)) bs (k := k) (by lia)
  | measure a f ih =>
    cases bs with
    | nil => simp [sample, run, average_const]
    | cons b bs =>
      cases k with
      | zero => simp [height] at hk
      | succ k =>
        rw [height, List.length_cons, Nat.succ_le_succ_iff, Nat.succ_le_succ_iff] at hk
        have hb : (f b).height ≤ k ∨ bs.length ≤ k := by
          cases b <;> simp only [max_le_iff] at hk <;> tauto
        let d := t.measure a
        rw [mass_measure_cons]
        exact (average_cons k d.fixed (fun v l => ((f v).sample (d.next v) l).1) b bs).trans
          (congrArg (d.mass b * ·) (ih b (d.next b) bs hb))

/-- The probability of each transcript on a uniform tape equals the mass
computed by the path evaluator, even for adaptive circuits of unequal lengths. -/
theorem sample_mass (c : Circuit n) (t : Frame n) (bs : List Bool) {k : ℕ}
    (hk : c.height ≤ k) :
    average k (fun l => if (c.sample t l).1 = bs then 1 else 0) = (c.run t bs).mass :=
  sample_mass_aux c t bs (.inl hk)

/-- A successful checked replay returns exactly the work charged by the
path evaluator. This includes no rows from unchosen continuations. -/
theorem sample?_work (c : Circuit n) (t : Frame n) (coins bs : List Bool) (w : ℕ)
    (h : c.sample? t coins = some (bs, w)) : w = (c.run t bs).work := by
  rw [sample?_eq] at h
  split at h
  · have e := c.sample_work t coins
    rw [Option.some.inj h] at e
    exact e
  · contradiction

private theorem average_congr (k : ℕ) {f g : List Bool → ℚ}
    (h : ∀ l : List Bool, l.length = k → f l = g l) : average k f = average k g := by
  induction k generalizing f g with
  | zero => exact h [] rfl
  | succ k ih =>
    rw [average, average, ih (f := fun l => f (false :: l)) (g := fun l => g (false :: l))
      (fun l hl => h _ (congrArg Nat.succ hl)), ih (f := fun l => f (true :: l))
      (g := fun l => g (true :: l)) (fun l hl => h _ (congrArg Nat.succ hl))]

/-- Every record fitting the tape has exactly its physical probability.
Longer paths report exhaustion. The probability counts all input tapes,
including those that run out of bits on another branch. -/
theorem sample?_probability (c : Circuit n) (bs : List Bool) {k : ℕ} (hk : bs.length ≤ k) :
    (average k (fun l => if (c.sample? (Frame.initial n) l).map Prod.fst = some bs then 1 else 0)
      : ℂ) = (c.branch bs (Frame.zeroState n).op).trace := by
  rw [probability, ← sample_mass_aux c _ _ (.inr hk)]
  congr 1
  apply average_congr
  intro l hl
  rw [sample?_eq, hl]
  split
  · simp
  · rename_i h
    have hn : (c.sample (Frame.initial n) l).1 ≠ bs := by
      intro he
      exact h (he.symm ▸ hk)
    simp [hn]

/-- Distributional correctness from the all-zero register. -/
theorem sample_probability (c : Circuit n) (bs : List Bool) {k : ℕ} (hk : c.height ≤ k) :
    (average k (fun l => if (c.sample (Frame.initial n) l).1 = bs then 1 else 0) : ℂ) =
      (c.branch bs (Frame.zeroState n).op).trace := by
  rw [sample_mass c _ _ hk, probability]

end Circuit

end QuantumProgram.CliffordT.Tableau
