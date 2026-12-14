/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Word.PositivePower
public import FQFP.RingTheory.PowerSeries.Noncommutative.ExponentialListCoefficients
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Field.Basic

/-!
# Word coefficients of the logarithm of an exponential product

Finite tables give rational homogeneous coefficients independent of the target algebra.
Keeping repeated words makes it possible to count expansions before any cancellation.
-/

@[expose] public section

namespace FQFP.CoeffWordTable

open Finset

variable {ι : Type*}

/-- Associative coefficients in total degree `n` of an ordered exponential product. -/
def exponentialTerms : List ι → ℕ → Table ℚ ι
  | [], n => if n = 0 then unit else []
  | a :: l, n => (List.range (n + 1)).flatMap fun i ↦
    mul [(List.replicate i a, (i.factorial : ℚ)⁻¹)] (exponentialTerms l (n - i))

/-- Associative coefficients in a power of the positive-degree part of an exponential product. -/
def positiveTerms (l : List ι) : ℕ → ℕ → Table ℚ ι := positivePowerTable (exponentialTerms l) id

lemma positiveTerms_succ (l : List ι) (k n : ℕ) :
    positiveTerms l (k + 1) n = (List.range (n - k)).flatMap fun i ↦
      mul (exponentialTerms l (i + 1)) (positiveTerms l k (n - (i + 1))) := rfl

/-- Associative word table for a logarithm coefficient. -/
def logarithmTerms (l : List ι) (n : ℕ) : Table ℚ ι :=
  (List.range (n + 1)).flatMap fun k ↦ smul (logCoeff k) (positiveTerms l k n)

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- Word evaluation recovers the exponential product coefficient. -/
theorem eval_exponentialTerms (x : ι → A) (l : List ι) (n : ℕ) :
    eval (RingHom.id ℚ) x (exponentialTerms l n) = expListTerm (l.map x) n := by
  induction l generalizing n with
  | nil => by_cases hn : n = 0 <;> simp [exponentialTerms, expListTerm, hn, eval_nil, eval_unit]
  | cons a l ih =>
    rw [exponentialTerms, eval_flatMap_range, List.map_cons, expListTerm,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [eval_mul, eval_singleton, ih]

/-- Word evaluation recovers a homogeneous positive power coefficient. -/
theorem eval_positiveTerms (x : ι → A) (l : List ι) (k n : ℕ) :
    eval (RingHom.id ℚ) x (positiveTerms l k n) =
      positivePowerCoeff (expListTerm (l.map x)) k n :=
  eval_positivePowerTable _ x _ id (fun _ => rfl) _ k n (fun i _ _ => eval_exponentialTerms x l i)

/-- The same homogeneous table represents the logarithm in every rational algebra. -/
theorem eval_logarithmTerms (x : ι → A) (l : List ι) (n : ℕ) :
    eval (RingHom.id ℚ) x (logarithmTerms l n) = expListLogCoeff (l.map x) n := by
  simp [logarithmTerms, expListLogCoeff, eval_flatMap_range, eval_smul, eval_positiveTerms]

/-- Each row carries the indicated total degree and an absolute coefficient at most one. -/
private def RowsBounded (n : ℕ) (t : Table ℚ ι) : Prop :=
  ∀ p ∈ t, p.1.length = n ∧ |p.2| ≤ 1

private theorem rowsBounded_mul {m n} {u v : Table ℚ ι} (hu : RowsBounded m u)
    (hv : RowsBounded n v) : RowsBounded (m + n) (mul u v) := by
  intro p hp
  obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
  exact ⟨by simp [(hu a ha).1, (hv b hb).1], by
    simpa [abs_mul] using mul_le_mul (hu a ha).2 (hv b hb).2 (abs_nonneg _) zero_le_one⟩

private theorem exponential_rows (l : List ι) (n : ℕ) : RowsBounded n (exponentialTerms l n) := by
  induction l generalizing n with
  | nil =>
    by_cases hn : n = 0 <;> simp [RowsBounded, exponentialTerms, hn, unit]
  | cons a l ih =>
    intro p hp
    obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hp
    have hi' := List.mem_range.mp hi
    have hrow : RowsBounded i [(List.replicate i a, (i.factorial : ℚ)⁻¹)] := by
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      simp only [List.length_replicate, abs_inv,
        abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℚ) ≤ ↑i.factorial), true_and]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast i.factorial_pos)
    simpa [Nat.add_sub_of_le (by lia : i ≤ n)] using rowsBounded_mul hrow (ih (n - i)) p hmem

private theorem positive_rows (l : List ι) (k n : ℕ) : RowsBounded n (positiveTerms l k n) := by
  induction k generalizing n with
  | zero => by_cases hn : n = 0 <;> simp [RowsBounded, positiveTerms, positivePowerTable, hn, unit]
  | succ k ih =>
    intro p hp
    obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hp
    have hi' := List.mem_range.mp hi
    simpa [Nat.add_sub_of_le (by lia : i + 1 ≤ n)] using
      rowsBounded_mul (exponential_rows l (i + 1)) (ih (n - (i + 1))) p hmem

/-- All logarithm rows are homogeneous with absolute weight at most one. -/
theorem logarithmTerms_row (l : List ι) (n : ℕ) {p : List ι × ℚ}
    (hp : p ∈ logarithmTerms l n) : p.1.length = n ∧ |p.2| ≤ 1 := by
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
  have hb := positive_rows l k n r hr
  refine ⟨hb.1, ?_⟩
  have hc : |logCoeff k| ≤ 1 := by
    cases k with
    | zero => simp [logCoeff]
    | succ k =>
      simp only [logCoeff, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℚ) ≤ ↑(k + 1 : ℕ))]
      exact (div_le_one (by positivity)).2 (by exact_mod_cast Nat.succ_pos k)
  simpa [abs_mul] using mul_le_mul hc hb.2 (abs_nonneg _) zero_le_one

private theorem length_flatMap_range {β : Type*} (f : ℕ → List β) (n : ℕ) :
    ((List.range n).flatMap f).length = ∑ i ∈ range n, (f i).length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, sum_range_succ]

private theorem length_mul (s t : Table ℚ ι) : (mul s t).length = s.length * t.length := by
  induction s with
  | nil => simp [mul]
  | cons p s ih =>
    change ((t.map _) ++ mul s t).length = _
    simp [ih, Nat.add_mul, Nat.add_comm]

private theorem length_exponentialTerms (l : List ι) (n : ℕ) :
    (exponentialTerms l n).length ≤ (2 ^ l.length) ^ n := by
  suffices ∀ d, (exponentialTerms l d).length ≤ (d + 1) ^ l.length by
    refine (this n).trans ?_
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)) _
  intro d
  induction l generalizing d with
  | nil => by_cases hd : d = 0 <;> simp [exponentialTerms, hd, unit]
  | cons a l ih =>
    rw [exponentialTerms, length_flatMap_range, List.length_cons, pow_succ]
    calc
      _ ≤ ∑ _i ∈ range (d + 1), (d + 1) ^ l.length := by
        apply sum_le_sum
        intro i _
        rw [length_mul]
        simpa using (ih (d - i)).trans (Nat.pow_le_pow_left (by lia : d - i + 1 ≤ d + 1) _)
      _ = _ := by simp [Nat.mul_comm]

private theorem sum_choose_column (n k : ℕ) :
    ∑ i ∈ range n, i.choose k = n.choose (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.add_comm]

private theorem length_positiveTerms (l : List ι) (k n : ℕ) :
    (positiveTerms l k n).length ≤ (2 ^ l.length) ^ n * n.choose k := by
  induction k generalizing n with
  | zero => by_cases hn : n = 0 <;> simp [positiveTerms, positivePowerTable, hn, unit]
  | succ k ih =>
    rw [positiveTerms_succ, length_flatMap_range]
    calc
      _ ≤ ∑ i ∈ range (n - k), (2 ^ l.length) ^ n * (n - (i + 1)).choose k := by
        apply sum_le_sum
        intro i hi
        have h := mem_range.mp hi
        rw [length_mul]
        grw [length_exponentialTerms, ih]
        rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (by lia : i + 1 ≤ n)]
      _ ≤ ∑ i ∈ range n, (2 ^ l.length) ^ n * (n - (i + 1)).choose k :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le ..)) (by simp)
      _ = _ := by
        rw [← mul_sum, ← sum_choose_column n k]
        congr 1
        simpa only [Nat.sub_sub, Nat.add_comm 1] using
          Finset.sum_range_reflect (fun j ↦ j.choose k) n

/-- An exponential bound on the number of uncollected rows in every logarithm degree.
Together with the row bound this bounds the sum of absolute coefficients. -/
theorem length_logarithmTerms_le (l : List ι) (n : ℕ) :
    (logarithmTerms l n).length ≤ (2 ^ l.length * 2) ^ n := by
  rw [logarithmTerms, length_flatMap_range, mul_pow, ← Nat.sum_range_choose n, mul_sum]
  apply sum_le_sum
  intro k _
  simpa [smul] using length_positiveTerms l k n

end FQFP.CoeffWordTable
