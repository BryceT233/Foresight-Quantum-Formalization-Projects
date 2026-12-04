/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Nodup

/-!
# Enumeration of words of a fixed length

`FQFP.CoeffWordTable.fixedWords` lists all words of a given length on
a finite alphabet, with each word appearing exactly once.
-/

@[expose] public section

namespace FQFP.CoeffWordTable

/-- Enumerate every ordered word of fixed length on `Fin alphabetSize`. -/
def fixedWords (alphabetSize : ℕ) : ℕ → List (List (Fin alphabetSize))
  | 0 => [[]]
  | n + 1 => (fixedWords alphabetSize n).flatMap fun w ↦
      (List.finRange alphabetSize).map fun letter ↦ letter :: w

/-- Membership is exactly the word-length condition. -/
theorem mem_fixedWords_iff_length (alphabetSize n : ℕ)
    (w : List (Fin alphabetSize)) :
    w ∈ fixedWords alphabetSize n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [fixedWords]
  | succ n ih =>
      cases w with
      | nil => simp [fixedWords]
      | cons a w =>
          simp only [fixedWords, List.mem_flatMap, List.mem_map]
          constructor
          · rintro ⟨v, hv, b, hb, hbw⟩
            have h := List.cons.inj hbw
            simpa [h.2] using (ih v).mp hv
          · intro hlen
            refine ⟨w, (ih w).mpr ?_, a, List.mem_finRange a, rfl⟩
            simpa using hlen

/-- Fixed-length enumeration has no repeated words. -/
theorem fixedWords_nodup (alphabetSize n : ℕ) :
    (fixedWords alphabetSize n).Nodup := by
  induction n with
  | zero => simp [fixedWords]
  | succ n ih =>
      rw [fixedWords, List.nodup_flatMap]
      constructor
      · intro w hw
        exact (List.nodup_finRange alphabetSize).map
          (fun a b h ↦ (List.cons.inj h).1)
      · apply ih.imp
        intro w v hne
        apply List.disjoint_left.mpr
        intro x hx hy
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨b, _, hab⟩ := List.mem_map.mp hy
        exact hne (List.cons.inj hab).2.symm

/-- An alphabet with `alphabetSize` letters has `alphabetSize ^ n` words of length `n`. -/
theorem length_fixedWords (alphabetSize n : ℕ) : (fixedWords alphabetSize n).length =
    alphabetSize ^ n := by
  induction n with
  | zero => simp [fixedWords]
  | succ n ih => simp [fixedWords, List.length_flatMap, ih, pow_succ]

end FQFP.CoeffWordTable
