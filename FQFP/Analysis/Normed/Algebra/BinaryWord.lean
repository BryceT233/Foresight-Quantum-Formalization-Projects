/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.Word

/-!
# Binary word bounds and differences

Positive-length words are bounded without `NormOneClass`. Weighted coefficient tables
are handled directly by `FQFP.Analysis.Normed.Algebra.WordTable`; this file supplies binary word
bounds, unweighted finite sums, and telescoping differences of ordered products.

## Main results

* `FQFP.BCH.norm_binWord_le_of_pos` bounds a nonempty word by the sum of the letter norms raised to
  the word length.
* `FQFP.BCH.norm_prod_sub_prod_le` bounds the difference of products of length `n + 1` by `M ^ n`
  times the sum of the factorwise errors when each factor has norm at most `M`.
* `FQFP.BCH.norm_sum_binWord_diff_le` bounds the change in a sum of binary words when one letter is
  replaced, counting each occurrence of that letter.
-/

@[expose] public section

open Finset

namespace FQFP

/-- A two-letter assignment is bounded when each of its two values is bounded. -/
lemma norm_pair_le {A : Type*} [Norm A] (x y : A) {M : ℝ}
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (i : Fin 2) : ‖![x, y] i‖ ≤ M := by
  fin_cases i
  · exact hx
  · exact hy

namespace BCH

section Bounds

variable {𝔸 : Type*} [NormedRing 𝔸]

/-- A positive-length binary word is bounded by the sum of the letter norms to its length. -/
lemma norm_binWord_le_of_pos {n : ℕ} (hn : 0 < n) (v : Fin n → Fin 2) (a b : 𝔸) :
    ‖wordEval ![a, b] v‖ ≤ (‖a‖ + ‖b‖) ^ n := by
  simp only [wordEval, List.map_ofFn, Function.comp_def]
  exact norm_word_le_of_pos hn _ fun i ↦
    norm_pair_le a b (le_add_of_nonneg_right (norm_nonneg b))
      (le_add_of_nonneg_left (norm_nonneg a)) (v i)

/-- A nonempty binary word satisfies the uniform bound without an assumption on `‖1‖`. -/
lemma norm_prod_map_pair_le_of_ne_nil (l : List (Fin 2)) (hl : l ≠ []) (a b : 𝔸) :
    ‖(l.map ![a, b]).prod‖ ≤ (‖a‖ + ‖b‖) ^ l.length := by
  simpa only [wordEval, List.ofFn_getElem] using
    norm_binWord_le_of_pos (List.length_pos_iff.mpr hl) (fun i : Fin l.length ↦ l[i.val]) a b

end Bounds

/-! ### The unweighted group bound -/

section GroupBound

variable {𝔸 : Type*} [NormedRing 𝔸]

/-- A sum of positive-length binary words is bounded by its number of words times their bound. -/
theorem norm_sum_wordEval_le_of_pos {ι : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n)
    (v : ι → Fin n → Fin 2) (a b : 𝔸) :
    ‖∑ i, wordEval ![a, b] (v i)‖ ≤ (Fintype.card ι : ℝ) * (‖a‖ + ‖b‖) ^ n := by
  simpa using norm_sum_le_of_le univ (fun i _ ↦ norm_binWord_le_of_pos hn (v i) a b)

end GroupBound

/-! ### Telescoping a difference of two word products

`∥u v - u' v'∥` is bounded by charging one `‖u i - v i‖` per position and `M` to all the others.
This is the primitive behind every "difference of a monomial" estimate: one application replaces a
hand-written expansion of the difference into `k` terms and `k - 1` triangle steps. -/

section Telescoping

variable {𝔸 : Type*} [NormedRing 𝔸]

/-- **Telescoping bound for a difference of products.** If the letters of `u` and `v` are bounded by
`M` and differ by at most `d i` at position `i`, then the products differ by at most
`M ^ n * ∑ i, d i`, where `n + 1` is the number of letters.

The factor `M ^ n` is what one pays for the `n` letters that are merely bounded; the single
differing position costs `d i`. -/
theorem norm_prod_sub_prod_le {n : ℕ} (u v : Fin (n + 1) → 𝔸) {M : ℝ} (d : Fin (n + 1) → ℝ)
    (hu : ∀ i, ‖u i‖ ≤ M) (hv : ∀ i, ‖v i‖ ≤ M) (hd : ∀ i, ‖u i - v i‖ ≤ d i) :
    ‖(List.ofFn u).prod - (List.ofFn v).prod‖ ≤ M ^ n * ∑ i, d i := by
  induction n with
  | zero => simpa using hd 0
  | succ n ih =>
    have htail := ih (fun i ↦ u i.succ) (fun i ↦ v i.succ) (fun i ↦ d i.succ)
      (fun i ↦ hu i.succ) (fun i ↦ hv i.succ) (fun i ↦ hd i.succ)
    have hprod := norm_word_le_of_pos (Nat.succ_pos n) (fun i ↦ v i.succ)
      (fun i ↦ hv i.succ)
    have split (a b c e : 𝔸) : a * b - c * e = (a - c) * e + a * (b - e) := by
      rw [sub_mul, mul_sub, sub_add_sub_cancel']
    rw [List.ofFn_succ (f := u), List.ofFn_succ (f := v), List.prod_cons, List.prod_cons,
      split, Fin.sum_univ_succ]
    refine (norm_add_le_of_le (norm_mul_le_of_le (hd 0) hprod)
      (norm_mul_le_of_le (hu 0) htail)).trans_eq ?_
    rw [mul_add, mul_comm (d 0), ← mul_assoc, ← pow_succ']

/-- **Difference of two binary word products.** If the pattern `v` is read at `z` and at `x` in the
`a`-positions (`v i = 0`) and at `y` everywhere else, then the products differ by at most the number
of `a`-positions times `M ^ n * ‖z - x‖`.

Stated with `wordEval` spelled out: `wordEval letters v` *is*
`((List.ofFn v).map letters).prod`, and keeping the `List` form here means the two readings can be
rewritten independently. -/
theorem norm_binWord_sub_le {n : ℕ} (v : Fin (n + 1) → Fin 2) (z x y : 𝔸) {M : ℝ}
    (hz : ‖z‖ ≤ M) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖(List.ofFn fun i => (![z, y] : Fin 2 → 𝔸) (v i)).prod
        - (List.ofFn fun i => (![x, y] : Fin 2 → 𝔸) (v i)).prod‖
      ≤ ((Finset.univ.filter fun i => v i = 0).card : ℝ) * M ^ n * ‖z - x‖ := by
  have hd (j : Fin 2) : ‖![z, y] j - ![x, y] j‖ ≤ if j = 0 then ‖z - x‖ else 0 := by
    fin_cases j <;> simp
  refine (norm_prod_sub_prod_le _ _ (fun i ↦ if v i = 0 then ‖z - x‖ else 0)
    (fun i ↦ norm_pair_le z y hz hy (v i)) (fun i ↦ norm_pair_le x y hx hy (v i))
    (fun i ↦ hd (v i))).trans_eq ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (M ^ n)]

/-- Changing the first letter of a list word contributes one error per occurrence. -/
lemma norm_prod_map_pair_sub_le {n : ℕ} (w : List (Fin 2)) (hw : w.length = n + 1)
    (z x y : 𝔸) {M : ℝ} (hz : ‖z‖ ≤ M) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖(w.map ![z, y]).prod - (w.map ![x, y]).prod‖ ≤
      (w.count 0 : ℝ) * M ^ n * ‖z - x‖ := by
  rw [← List.ofFn_get w, List.ofFn_congr hw, List.map_ofFn, List.map_ofFn, List.count_ofFn]
  exact norm_binWord_sub_le _ z x y hz hx hy

/-- **Difference of two word expansions**, summed over an index type: the constant is the total
number of `a`-positions, which is what makes the sharp constants of the `Lean-BCH` quintic group
bounds (`10`, `25`, `35`, `5`) come out. -/
theorem norm_sum_binWord_diff_le {ι : Type*} [Fintype ι] {n : ℕ} (v : ι → Fin (n + 1) → Fin 2)
    (z x y : 𝔸) {M : ℝ} (hz : ‖z‖ ≤ M) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖(∑ i, (List.ofFn fun j => (![z, y] : Fin 2 → 𝔸) (v i j)).prod)
        - ∑ i, (List.ofFn fun j => (![x, y] : Fin 2 → 𝔸) (v i j)).prod‖
      ≤ (∑ i, ((Finset.univ.filter fun j => v i j = 0).card : ℝ)) * M ^ n * ‖z - x‖ := by
  rw [← sum_sub_distrib, sum_mul, sum_mul]
  exact norm_sum_le_of_le _ fun i _ ↦ norm_binWord_sub_le (v i) z x y hz hx hy

end Telescoping

end BCH

end FQFP
