/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Convex.Majorization

/-!
# Majorization after zero padding

Probability vectors on two finite types can be compared on their disjoint union.
At nonnegative thresholds the added zeros contribute nothing to either tail sum.
-/

public section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}

/-- At a nonnegative threshold the bound on the largest sum also holds when
we take all entries and count the remaining positions as zeros. -/
lemma largestKSum_min_le_tailSum_add (x : ι → ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    largestKSum x (min k (Fintype.card ι)) ≤ tailSum x t + k * t :=
  (largestKSum_le_tailSum_add x t (min_le_right k _)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) ht) _)

/-- Compare vectors of different lengths when the upper vector is nonnegative.
Taking more entries than available contributes only the total sum. -/
theorem forall_tailSum_le_iff_largestKSum_min_le (hy : ∀ i, 0 ≤ y i) :
    (∀ t : ℝ, 0 ≤ t → tailSum x t ≤ tailSum y t) ↔
      ∀ k, largestKSum x (min k (Fintype.card ι)) ≤ largestKSum y (min k (Fintype.card κ)) := by
  constructor
  · intro h k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk, largestKSum_zero]
    rcases le_total k (Fintype.card κ) with hk' | hk'
    · obtain ⟨i, hi⟩ := exists_tailSum_apply_add_eq_largestKSum (y := y) hk hk'
      rw [min_eq_left hk', ← hi]
      exact (largestKSum_min_le_tailSum_add x k (hy i)).trans (add_le_add_left (h _ (hy i)) _)
    rw [min_eq_right hk']
    have hs := sum_le_largestKSum y Finset.univ
    rw [Finset.card_univ] at hs
    refine (largestKSum_min_le_tailSum_add x k le_rfl).trans ?_
    rw [mul_zero, add_zero]
    apply (h 0 le_rfl).trans
    simpa [tailSum, hy] using hs
  · intro h t ht
    let s := Finset.univ.filter (fun i => t < x i)
    rw [tailSum_eq_sum_filter, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, sub_le_iff_le_add]
    have hs := h s.card
    rw [min_eq_left s.card_le_univ] at hs
    exact (sum_le_largestKSum x s).trans (hs.trans (largestKSum_min_le_tailSum_add y _ ht))

/-- For normalized vectors on different index types, compare the largest partial sums
after extending both vectors by zero to the disjoint union. -/
theorem majorize_zeroPad_iff_largestKSum (hsx : ∑ i, x i = 1) (hsy : ∑ i, y i = 1) :
    Majorize (Sum.elim x (fun _ : κ => 0)) (Sum.elim (fun _ : ι => 0) y) ↔
      ∀ k, largestKSum (Sum.elim x (fun _ : κ => 0)) k ≤
        largestKSum (Sum.elim (fun _ : ι => 0) y) k := by
  rw [majorize_iff_forall_largestKSum]
  simp [Fintype.sum_sum_type, hsx, hsy]

/-- Zero-padded majorization of probability vectors can be checked on the original
index types by comparing their excesses over each nonnegative threshold. -/
theorem majorize_zeroPad_iff_tailSum_nonneg (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hsx : ∑ i, x i = 1) (hsy : ∑ i, y i = 1) :
    Majorize (Sum.elim x (fun _ : κ => 0)) (Sum.elim (fun _ : ι => 0) y) ↔
      ∀ t : ℝ, 0 ≤ t → tailSum x t ≤ tailSum y t := by
  rw [majorize_iff_forall_tailSum_nonneg (by rintro (i | j) <;> simp [hx])
    (by rintro (i | j) <;> simp [hy])]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hsx, hsy, Finset.sum_const_zero,
    add_zero, zero_add, and_true, eq_self]
  exact forall_congr' fun t => forall_congr' fun ht => by
    simp [tailSum, Fintype.sum_sum_type, ht]
