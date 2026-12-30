/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/RingTheory/MvPolynomial/Multilinear.lean: IsMultilinear.eq_zero_of_forall_eval_boolean
and IsMultilinear.eq_of_forall_eval_boolean use restrictDegree directly in
eq_zero_of_eval_boolean and eq_of_eval_boolean, without finiteness or domain assumptions.
AxQM/Concrete/OrPolynomial.lean and AxQM/Concrete/PolynomialMethodOR.lean:
orPoly_represents_orFun and totalDegree_orPoly yield eval_or, represents_or and exactDegree_or.
orZeroError_query_lower_bound_of_totalDegree_le becomes card_le_totalDegree_of_vanish.
The squarefree reduction in exists_restrictDegree_eval_boolean also adapts the above
Multilinear.lean and MvPolynomial.exists_mem_restrictDegree_totalDegree_le_eval_bit_eq,
TauCetiProject/TauCeti @ cfcbe3fbcc2f79cbc65825f61a23f7f969c61212
TauCeti/Combinatorics/BooleanFunction/Degree.lean
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import TauCeti.Combinatorics.BooleanFunction.Degree
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Exact degree of disjunction on a finite cube (Nielsen and Chuang, Exercises 6.18–6.19) -/

public section

open MvPolynomial Finset

namespace MvPolynomial

variable {ι R : Type*}

/-- Multilinear polynomials over any commutative semiring are detected on the Boolean cube,
even for infinitely many variables. Evaluate on a minimal monomial's support. -/
theorem eq_zero_of_eval_boolean [CommSemiring R] {p : MvPolynomial ι R}
    (hp : p ∈ restrictDegree ι R 1)
    (h : ∀ x : ι → R, (∀ i, x i = 0 ∨ x i = 1) → eval x p = 0) : p = 0 := by
  classical
  rw [mem_restrictDegree] at hp
  by_contra hn
  obtain ⟨d, hd, hmin⟩ := Finset.exists_minimal (support_nonempty.mpr hn)
  let x (i : ι) : R := if i ∈ d.support then 1 else 0
  have hx : ∀ i, x i = 0 ∨ x i = 1 := fun i => by unfold x; split <;> simp
  apply mem_support_iff.mp hd
  have he := h x hx
  rw [eval_eq, sum_eq_single_of_mem d hd] at he
  · simpa only [mul_one, prod_eq_one (s := d.support) (f := fun i => x i ^ d i)
      (fun i hi => by simp only [x, ite_eq_left hi, one_pow])] using he
  · intro m hm hne
    have hnot : ¬m ≤ d := fun hle => hne (le_antisymm hle (hmin hm hle))
    simp only [Finsupp.le_def, not_forall, not_le] at hnot
    obtain ⟨i, hi⟩ := hnot
    have hi' := hp m hm i
    have hmi : m i ≠ 0 := by lia
    refine mul_eq_zero_of_right _ (prod_eq_zero (Finsupp.mem_support_iff.mpr hmi) ?_)
    simp [x, Finsupp.mem_support_iff, show d i = 0 by lia, hmi]

/-- Boolean evaluations determine a multilinear polynomial over a commutative ring. -/
theorem eq_of_eval_boolean [CommRing R] {p q : MvPolynomial ι R}
    (hp : p ∈ restrictDegree ι R 1) (hq : q ∈ restrictDegree ι R 1)
    (h : ∀ x : ι → R, (∀ i, x i = 0 ∨ x i = 1) → eval x p = eval x q) : p = q :=
  sub_eq_zero.mp (eq_zero_of_eval_boolean (sub_mem hp hq) fun x hx => by
    rw [map_sub, h x hx, sub_self])

/-- Squarefree reduction preserves all Boolean evaluations without increasing total degree. -/
theorem exists_restrictDegree_eval_boolean [CommSemiring R] (p : MvPolynomial ι R) :
    ∃ q ∈ restrictDegree ι R 1, q.totalDegree ≤ p.totalDegree ∧
      ∀ x : ι → R, (∀ i, x i = 0 ∨ x i = 1) → eval x q = eval x p := by
  let clamp (d : ι →₀ ℕ) := d.mapRange (fun n => min n 1) (by simp)
  refine ⟨∑ d ∈ p.support, monomial (clamp d) (p.coeff d), ?_, ?_, ?_⟩
  · apply Submodule.sum_mem
    intro d _
    rw [restrictDegree, monomial_mem_restrictSupport]
    exact .inl fun i => by simp [clamp]
  · refine totalDegree_finsetSum_le fun d hd =>
      (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hd))
    rw [Finsupp.sum_mapRange_index (by simp)]
    exact sum_le_sum fun _ _ => min_le_left _ _
  · intro x hx
    conv_rhs => rw [p.as_sum]
    rw [map_sum, map_sum]
    refine sum_congr rfl fun d _ => ?_
    unfold clamp
    rw [eval_monomial, eval_monomial, Finsupp.prod_mapRange_index (by simp)]
    congr 1
    refine Finsupp.prod_congr fun i hi => ?_
    have h := Finsupp.mem_support_iff.mp hi
    rw [min_eq_right (Nat.one_le_iff_ne_zero.mpr h)]
    rcases hx i with he | he <;> simp [he, h]

variable [Fintype ι] [CommRing R]

/-- The OR formula evaluates correctly over any commutative ring. -/
theorem eval_or (x : ι → Bool) :
    eval (fun i => if x i then (1 : R) else 0) (1 - ∏ i, (1 - X i)) =
      if ∃ i, x i = true then 1 else 0 := by
  rw [map_sub, map_one, map_prod]
  split
  next h =>
    obtain ⟨i, hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (by simp [hi]), sub_zero]
  next h =>
    have hz (i : ι) : x i = false := Bool.eq_false_iff.mpr (fun hi => h ⟨i, hi⟩)
    simp [hz]

/-- The product representing NOR is already multilinear. -/
theorem prod_one_sub_X_mem_restrictDegree (ι R : Type*) [Fintype ι] [CommRing R] :
    (∏ i : ι, (1 - X i : MvPolynomial ι R)) ∈ restrictDegree ι R 1 := by
  classical
  rcases subsingleton_or_nontrivial R with h | h
  · rw [Subsingleton.elim (∏ i : ι, (1 - X i : MvPolynomial ι R)) 0]
    exact Submodule.zero_mem _
  rw [mem_restrictDegree]
  intro d hd i
  apply degreeOf_le_iff.mp _ d hd
  apply (degreeOf_prod_le i univ _).trans
  apply (sum_le_sum (fun j _ => degreeOf_sub_le i (1 : MvPolynomial ι R) (X j))).trans
  simp [degreeOf_X]

/-- The product of negated variables has full degree over any integral domain. -/
theorem totalDegree_prod_one_sub_X (ι R : Type*) [Fintype ι] [CommRing R] [IsDomain R] :
    (∏ i : ι, (1 - X i : MvPolynomial ι R)).totalDegree = Fintype.card ι := by
  classical
  let f (i : ι) : MvPolynomial ι R := 1 - X i
  have hd (i : ι) : (f i).totalDegree = 1 := by
    unfold f
    rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt (by simp), totalDegree_neg,
      totalDegree_X]
  change (∏ i, f i).totalDegree = _
  have hn : 0 ∉ univ.val.map f := by
    intro h
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp h
    have := hd i
    simp [hi] at this
  change (univ.val.map f).prod.totalDegree = _
  rw [totalDegree_multiset_prod_of_ne_zero hn, Multiset.map_map]
  simp [hd]

/-- The disjunction polynomial has full degree, including on an empty register. -/
theorem totalDegree_or (ι R : Type*) [Fintype ι] [CommRing R] [IsDomain R] :
    (1 - ∏ i : ι, (1 - X i) : MvPolynomial ι R).totalDegree = Fintype.card ι := by
  cases isEmpty_or_nonempty ι
  · simp
  rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt, totalDegree_neg,
    totalDegree_prod_one_sub_X]
  rw [totalDegree_one, totalDegree_neg, totalDegree_prod_one_sub_X]
  exact Fintype.card_pos

/-- A polynomial supported at the origin on the Boolean cube must have full degree or
higher, even when it contains repeated powers. -/
theorem card_le_totalDegree_of_vanish [IsDomain R] {p : MvPolynomial ι R}
    (h : ∀ x : ι → Bool, (∃ i, x i = true) → eval (fun i => if x i then 1 else 0) p = 0)
    (h0 : eval (fun _ => 0) p ≠ 0) :
    Fintype.card ι ≤ p.totalDegree := by
  classical
  obtain ⟨q, hq, hd, he⟩ := p.exists_restrictDegree_eval_boolean
  let c := eval (fun _ => 0) p
  have heq : q = c • ∏ i, (1 - X i) := by
    refine eq_of_eval_boolean hq (Submodule.smul_mem _ c
      (prod_one_sub_X_mem_restrictDegree ι R)) ?_
    intro x hx
    rw [he x hx, smul_eq_C_mul, map_mul, eval_C, map_prod]
    by_cases hz : ∃ i, x i = 1
    · obtain ⟨i, hi⟩ := hz
      rw [prod_eq_zero (mem_univ i) (by simp [hi]), mul_zero]
      have hx' : (fun j => if decide (x j = 1) then (1 : R) else 0) = x := by
        funext j
        rcases hx j with hj | hj <;> simp [hj]
      simpa only [hx'] using h (fun j => decide (x j = 1)) ⟨i, by simp [hi]⟩
    · have hx' : x = fun _ => 0 := funext fun i => (hx i).resolve_right (fun hi => hz ⟨i, hi⟩)
      simp [hx', c]
  rw [← totalDegree_prod_one_sub_X ι R]
  apply le_trans _ hd
  apply totalDegree_le_of_dvd_of_isDomain
  · rw [heq, smul_eq_C_mul]
    exact dvd_mul_left _ _
  · intro hz
    have := he (fun _ => 0) (fun _ => Or.inl rfl)
    exact h0 (by rw [← this, hz, map_zero])

end MvPolynomial

namespace TauCeti

variable (ι : Type*) [Fintype ι]

/-- The complement of the product of negated input bits represents OR. -/
theorem represents_or :
    ExactlyRepresents (1 - ∏ i : ι, (1 - X i)) (fun x => decide (∃ i, x i = true)) := by
  apply exactlyRepresents_iff.mpr
  intro x
  have he : bit x = (fun i => if x i then (1 : ℝ) else 0) := funext (bit_def x)
  simp only [he, eval_or, decide_eq_true_eq]

/-- OR needs full degree even if its representing polynomial is not multilinear. -/
theorem exactDegree_or :
    exactDegree (fun x : ι → Bool => decide (∃ i, x i = true)) = Fintype.card ι := by
  have hn := (represents_or ι).one_sub
  rw [sub_sub_cancel] at hn
  rw [← exactDegree_not, ← totalDegree_eq_exactDegree (prod_one_sub_X_mem_restrictDegree ι ℝ) hn,
    totalDegree_prod_one_sub_X]

end TauCeti
