/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Notation.Lemmas

/-!
# Weighted sums over overlapping supports
-/

public section

namespace Finset

variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [DecidableEq σ]

/-- Summing weights incident to a set costs at most its size times the per-site bound. -/
theorem sum_intersecting_le (s : Finset σ) (X : ι → Finset σ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {g : ℝ} (hg : ∀ a, ∑ i, (if a ∈ X i then w i else 0) ≤ g) :
    ∑ i, (if Disjoint s (X i) then 0 else w i) ≤ s.card * g := by
  classical
  calc
    _ ≤ ∑ i, ∑ a ∈ s, if a ∈ X i then w i else 0 := by
      refine sum_le_sum fun i _ ↦ ?_
      have hnonneg (a : σ) : 0 ≤ (if a ∈ X i then w i else 0) := ite_nonneg (hw i) le_rfl
      split
      · exact sum_nonneg fun a _ ↦ hnonneg a
      · rename_i h
        obtain ⟨a, ha, hi⟩ := not_disjoint_iff.mp h
        simpa [hi] using (single_le_sum (f := fun a ↦ if a ∈ X i then w i else 0)
          (fun a _ ↦ hnonneg a) ha)
    _ = ∑ a ∈ s, ∑ i, if a ∈ X i then w i else 0 := sum_comm
    _ ≤ ∑ _a ∈ s, g := sum_le_sum fun a _ ↦ hg a
    _ = _ := by simp

/-- Sum over overlapping pairs, charging one endpoint and paying the local weight of
the other. The charges may depend on a state or designate a single site. -/
theorem sum_overlap_mul_le (X : ι → Finset σ) (Y : κ → Finset σ) (w : ι → ℝ) (e : κ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (he : ∀ j, 0 ≤ e j) {l : ℕ} (hl : ∀ j, (Y j).card ≤ l)
    {g : ℝ} (hg : 0 ≤ g) (hs : ∀ a, ∑ i, (if a ∈ X i then w i else 0) ≤ g) :
    ∑ i, ∑ j, (if Disjoint (X i) (Y j) then 0 else w i * e j) ≤ l * g * ∑ j, e j := by
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro j _
  have h := (sum_intersecting_le (Y j) X w hw hs).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hl j)) hg)
  simpa only [sum_mul, ite_mul, zero_mul, disjoint_comm] using
    (mul_le_mul_of_nonneg_right h (he j))

/-- Sum of the two ways to place a charge on the endpoints of an overlapping pair. -/
theorem sum_overlap_charges_le (X : ι → Finset σ) (Y : κ → Finset σ)
    (w e : ι → ℝ) (v d : κ → ℝ) (f : ι → κ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 ≤ e i) (hv : ∀ j, 0 ≤ v j) (hd : ∀ j, 0 ≤ d j)
    {k l : ℕ} (hk : ∀ i, (X i).card ≤ k) (hl : ∀ j, (Y j).card ≤ l)
    {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hs : ∀ a, ∑ i, (if a ∈ X i then w i else 0) ≤ g)
    (ht : ∀ a, ∑ j, (if a ∈ Y j then v j else 0) ≤ h)
    (hf : ∀ i j, f i j ≤ if Disjoint (X i) (Y j) then 0 else w i * d j + v j * e i) :
    ∑ i, ∑ j, f i j ≤ l * g * ∑ j, d j + k * h * ∑ i, e i := by
  apply le_trans _ (add_le_add (sum_overlap_mul_le X Y w d hw hd hl hg hs)
    (sum_overlap_mul_le Y X v e hv he hk hh ht))
  rw [sum_comm (f := fun j i ↦ if Disjoint (Y j) (X i) then 0 else v j * e i), ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases hij : Disjoint (X i) (Y j) <;>
    simpa [hij, disjoint_comm (a := Y j) (b := X i)] using hf i j

/-- Bound the product weights of overlapping pairs whose union contains a fixed site. -/
theorem sum_overlap_mul_incident_le (X : ι → Finset σ) (Y : κ → Finset σ)
    (w : ι → ℝ) (v : κ → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    {k l : ℕ} (hk : ∀ i, (X i).card ≤ k) (hl : ∀ j, (Y j).card ≤ l)
    {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hs : ∀ a, ∑ i, (if a ∈ X i then w i else 0) ≤ g)
    (ht : ∀ a, ∑ j, (if a ∈ Y j then v j else 0) ≤ h) (a : σ) :
    ∑ i, ∑ j, (if a ∈ X i ∪ Y j then if Disjoint (X i) (Y j) then 0 else w i * v j else 0) ≤
      (k + l : ℝ) * g * h := by
  let e (i : ι) := if a ∈ X i then w i else 0
  let d (j : κ) := if a ∈ Y j then v j else 0
  have he (i : ι) : 0 ≤ e i := ite_nonneg (hw i) le_rfl
  have hd (j : κ) : 0 ≤ d j := ite_nonneg (hv j) le_rfl
  refine (sum_overlap_charges_le X Y w e v d _ hw he hv hd hk hl hg hh hs ht ?_).trans ?_
  · intro i j
    by_cases hij : Disjoint (X i) (Y j)
    · simp [hij]
    · by_cases hi : a ∈ X i
      · simpa only [ite_eq_left (mem_union_left _ hi), ite_eq_right hij, e, ite_eq_left hi,
          mul_comm (v j) (w i)] using
          le_add_of_nonneg_left (mul_nonneg (hw i) (hd j))
      · simp [e, d, hij, hi, mul_ite]
  · apply (add_le_add (mul_le_mul_of_nonneg_left (ht a) (mul_nonneg (Nat.cast_nonneg _) hg))
      (mul_le_mul_of_nonneg_left (hs a) (mul_nonneg (Nat.cast_nonneg _) hh))).trans_eq
    rw [add_mul, add_mul]
    ac_rfl

end Finset
