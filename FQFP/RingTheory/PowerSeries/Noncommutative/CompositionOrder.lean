/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.RingTheory.PowerSeries.Noncommutative.Palindromic
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-!
# Raising the order of palindromic exponential compositions

At the first degree where factors can differ, the coefficient error of their
product is the sum of their errors. Scaling the factors makes this error
proportional to a power sum of the scales. For a palindrome, formal logarithm
parity supplies the next even degree of agreement.
-/

@[expose] public noncomputable section

open Finset PowerSeries

namespace FQFP

variable {A : Type*} [Ring A]

private lemma coeff_mul_of_zero_below_left (p q : PowerSeries A) (n : ℕ)
    (h : ∀ i < n, coeff i p = 0) :
    coeff n (p * q) = coeff n p * coeff 0 q := by
  rw [coeff_mul, sum_eq_single (n, 0)]
  · intro ij hij hne
    have hs := mem_antidiagonal.mp hij
    have hlt : ij.1 < n := by
      by_contra hn
      apply hne
      exact Prod.ext (by lia) (by lia)
    simp [h _ hlt]
  · simp [mem_antidiagonal]

private lemma coeff_mul_of_zero_below_right (p q : PowerSeries A) (n : ℕ)
    (h : ∀ i < n, coeff i q = 0) :
    coeff n (p * q) = coeff 0 p * coeff n q := by
  rw [coeff_mul, sum_eq_single (0, n)]
  · intro ij hij hne
    have hs := mem_antidiagonal.mp hij
    have hlt : ij.2 < n := by
      by_contra hn
      apply hne
      exact Prod.ext (by lia) (by lia)
    simp [h _ hlt]
  · simp [mem_antidiagonal]

private lemma coeff_mul_sub_mul_eq_add (p p' q q' : PowerSeries A) (n : ℕ)
    (hp₀ : coeff 0 p' = 1) (hq₀ : coeff 0 q = 1)
    (hp : ∀ i < n, coeff i p = coeff i p') (hq : ∀ i < n, coeff i q = coeff i q') :
    coeff n (p * q) - coeff n (p' * q') =
      (coeff n p - coeff n p') + (coeff n q - coeff n q') := by
  have hl (i : ℕ) (hi : i < n) : coeff i (p - p') = 0 := by rw [map_sub, hp i hi, sub_self]
  have hr (i : ℕ) (hi : i < n) : coeff i (q - q') = 0 := by rw [map_sub, hq i hi, sub_self]
  rw [← map_sub, show p * q - p' * q' = (p - p') * q + p' * (q - q') by noncomm_ring,
    map_add, coeff_mul_of_zero_below_left _ _ _ hl, coeff_mul_of_zero_below_right _ _ _ hr,
    hp₀, hq₀, mul_one, one_mul, map_sub, map_sub]

private lemma constantCoeff_prod_eq_one (l : List (PowerSeries A))
    (h : ∀ p ∈ l, constantCoeff p = 1) : coeff 0 l.prod = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_list_prod]
  exact List.prod_eq_one (by simpa only [List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] using h)

/-- At the first possibly differing degree, coefficient differences add under multiplication. -/
lemma coeff_prod_sub_eq_sum_of_lt (l : List (PowerSeries A × PowerSeries A)) (n : ℕ)
    (h₀ : ∀ p ∈ l, constantCoeff p.1 = 1 ∧ constantCoeff p.2 = 1)
    (h : ∀ p ∈ l, ∀ j < n, coeff j p.1 = coeff j p.2) :
    coeff n (l.map Prod.fst).prod - coeff n (l.map Prod.snd).prod =
      (l.map fun p => coeff n p.1 - coeff n p.2).sum := by
  induction l generalizing n with
  | nil => simp
  | cons p l ih =>
    have hp₀ := h₀ p (List.mem_cons_self ..)
    have ht₀ (q : PowerSeries A × PowerSeries A) (hq : q ∈ l) :=
      h₀ q (List.mem_cons_of_mem _ hq)
    have ht (q : PowerSeries A × PowerSeries A) (hq : q ∈ l) (j : ℕ) (hj : j < n) :=
      h q (List.mem_cons_of_mem _ hq) j hj
    have htail : ∀ j < n, coeff j (l.map Prod.fst).prod = coeff j (l.map Prod.snd).prod := by
      intro j hj
      apply sub_eq_zero.mp
      rw [ih j ht₀ (fun q hq i hi => ht q hq i (hi.trans hj))]
      exact List.sum_eq_zero (by
        intro x hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        rw [ht q hq j hj, sub_self])
    have htail₀ : coeff 0 (l.map Prod.fst).prod = 1 := by
      apply constantCoeff_prod_eq_one
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact (ht₀ q hq).1
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [coeff_mul_sub_mul_eq_add _ _ _ _ n
      (by simpa only [coeff_zero_eq_constantCoeff_apply] using hp₀.2)
      htail₀ (h p (List.mem_cons_self ..)) htail, ih n ht₀ ht]

variable [Algebra ℚ A]

/-- Two palindromic products that agree below an even degree also agree in that degree. -/
lemma expListTerm_eq_of_palindromic_of_even (l r : List A) (hl : l.reverse = l)
    (hr : r.reverse = r) {n : ℕ} (hn : Even n)
    (h : ∀ i < n, expListTerm l i = expListTerm r i) :
    expListTerm l n = expListTerm r n := by
  rw [← coeff_expListSeries, ← coeff_expListSeries,
    ← formalExp_formalLog (expListSeries l) (by simp [expListSeries]),
    ← formalExp_formalLog (expListSeries r) (by simp [expListSeries])]
  apply coeff_formalExp_congr
  intro i _ hi
  rcases hi.lt_or_eq with hi | rfl
  · exact coeff_formalLog_congr _ _ _ fun j _ hj => by
      simpa only [coeff_expListSeries] using h j (hj.trans_lt hi)
  · rw [coeff_formalLog_expListSeries, coeff_formalLog_expListSeries,
      expListLogCoeff_eq_zero_of_reverse_eq l hl _ hn,
      expListLogCoeff_eq_zero_of_reverse_eq r hr _ hn]

/-- Formal exponentials of commuting generators multiply to the exponential of their sum. -/
lemma exponentialCurve_mul_of_commute {a b : A} (h : Commute a b) :
    exponentialCurve a * exponentialCurve b = exponentialCurve (a + b) := by
  ext n
  rw [coeff_mul, coeff_exponentialCurve, h.add_pow', smul_sum]
  apply sum_congr rfl
  intro ij hij
  have hs := mem_antidiagonal.mp hij
  have hj : ij.1 ≤ n := by lia
  have hsub : n - ij.1 = ij.2 := by lia
  rw [coeff_exponentialCurve, coeff_exponentialCurve, smul_mul_smul_comm,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  rw [Nat.cast_choose ℚ hj, hsub]
  field_simp

variable [Algebra ℝ A]

private lemma prod_exponentialCurve_smul (a : A) (w : List ℝ) :
    (w.map fun c => exponentialCurve (c • a)).prod = exponentialCurve (w.sum • a) := by
  induction w with
  | nil => simp
  | cons c w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, add_smul]
    apply exponentialCurve_mul_of_commute
    change (c • a) * (w.sum • a) = (w.sum • a) * (c • a)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm c]

private lemma expListSeries_flatMap_scale (l : List A) (w : List ℝ) :
    expListSeries (w.flatMap fun c => l.map (c • ·)) =
      (w.map fun c => expListSeries (l.map (c • ·))).prod := by
  induction w with
  | nil => simp [expListSeries_nil]
  | cons c w ih => simp [List.flatMap_cons, expListSeries_append, ih]

private lemma coeff_scaled_difference (l : List A) (a : A) (c : ℝ) (s : ℕ) :
    coeff s (expListSeries (l.map (c • ·))) - coeff s (exponentialCurve (c • a)) =
      c ^ s • (expListTerm l s - (s.factorial : ℚ)⁻¹ • a ^ s) := by
  simp only [coeff_expListSeries, expListTerm_smul, coeff_exponentialCurve, smul_pow, smul_sub]
  rw [smul_comm (c ^ s)]

omit [Algebra ℚ A] in
private lemma sum_map_pow_smul (w : List ℝ) (s : ℕ) (a : A) :
    (w.map fun c => c ^ s • a).sum = (w.map fun c => c ^ s).sum • a := by
  induction w with
  | nil => simp
  | cons c w ih => simp [ih, add_smul]

/-- A palindromic rescaling with normalized linear sum and vanishing odd power sum
raises agreement through degree `d - 1` to agreement through degree `d + 1`. -/
theorem expListTerm_flatMap_scale_eq_of_odd (l : List A) (a : A) (w : List ℝ) {d : ℕ}
    (hd : Odd d) (hl : l.reverse = l) (hw : w.reverse = w)
    (hs : w.sum = 1) (hp : (w.map fun c => c ^ d).sum = 0)
    (h : ∀ i < d, expListTerm l i = (i.factorial : ℚ)⁻¹ • a ^ i) :
    ∀ i ≤ d + 1, expListTerm (w.flatMap fun c => l.map (c • ·)) i =
      (i.factorial : ℚ)⁻¹ • a ^ i := by
  let u := w.flatMap fun c => l.map (c • ·)
  have hu : u.reverse = u := by
    simp [u, List.reverse_flatMap, hw, ← List.map_reverse, hl, Function.comp_def]
  have hdeg (i : ℕ) (hi : i ≤ d) :
      expListTerm u i = (i.factorial : ℚ)⁻¹ • a ^ i := by
    let pairs := w.map fun c => (expListSeries (l.map (c • ·)), exponentialCurve (c • a))
    have hconst : ∀ p ∈ pairs, constantCoeff p.1 = 1 ∧ constantCoeff p.2 = 1 := by
      intro p hpairs
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hpairs
      simp [expListSeries]
    have hagree : ∀ p ∈ pairs, ∀ j < i, coeff j p.1 = coeff j p.2 := by
      intro p hpairs j hj
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hpairs
      apply sub_eq_zero.mp
      rw [coeff_scaled_difference, h j (hj.trans_le hi), sub_self, smul_zero]
    have he := coeff_prod_sub_eq_sum_of_lt pairs i hconst hagree
    simp only [pairs, List.map_map, Function.comp_def, coeff_scaled_difference,
      sum_map_pow_smul] at he
    simp only [← expListSeries_flatMap_scale, prod_exponentialCurve_smul, hs, one_smul,
      coeff_expListSeries, coeff_exponentialCurve] at he
    apply sub_eq_zero.mp
    change expListTerm u i - (i.factorial : ℚ)⁻¹ • a ^ i = 0
    rcases hi.lt_or_eq with hi | rfl
    · rw [he, h i hi, sub_self, smul_zero]
    · rw [he, hp, zero_smul]
  have hsng : expListSeries [a] = exponentialCurve a := by
    rw [expListSeries_cons_eq_exponentialCurve, expListSeries_nil, mul_one]
  intro i hi
  by_cases hid : i ≤ d
  · exact hdeg i hid
  · have hieq : i = d + 1 := by lia
    subst i
    have heven : Even (d + 1) := by simpa using hd.add_odd (by decide : Odd 1)
    have he := expListTerm_eq_of_palindromic_of_even u [a] hu (by simp) heven (by
      intro j hj
      rw [← coeff_expListSeries [a], hsng, coeff_exponentialCurve]
      exact hdeg j (by lia))
    simpa only [← coeff_expListSeries [a], hsng, coeff_exponentialCurve] using he

end FQFP
