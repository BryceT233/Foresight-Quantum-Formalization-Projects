/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/Convex/Majorization.lean: subset sums, permutation mixtures,
separation by a linear functional and the tail-sum characterization.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Majorization of real vectors

`Majorize x y` means that the vectors have the same total sum and each subset sum
of `x` is bounded by the largest sum of that many entries of `y`.

* `majorize_iff_exists_doublyStochastic` and `majorize_iff_exists_sum_perm`
  characterize majorization by mixing coordinates.
* `majorize_iff_forall_tailSum_nonneg` compares nonnegative vectors by the sums
  of their excesses over each nonnegative threshold. These sums ignore zero padding.

For the representation theorem, sort the separating functional and the larger vector.
Summation by parts bounds the functional directly on the smaller vector in the
order chosen by the functional.
-/

@[expose] public section

open Finset Function Matrix

variable {ι : Type*}

/-- `largestKSum x k` is the largest sum of `k` entries of `x`: the supremum of `∑ i ∈ s, x i` over
`k`-element subsets `s` of the index type.  It equals `0` when `k` exceeds the dimension, since then
no such subset exists. -/
noncomputable def largestKSum (x : ι → ℝ) (k : ℕ) : ℝ :=
  ⨆ s : {s : Finset ι // s.card = k}, ∑ i ∈ (s : Finset ι), x i

private lemma bddAbove_range_subtype_sum [Finite ι] (x : ι → ℝ) (k : ℕ) :
    BddAbove (Set.range fun s : {s : Finset ι // s.card = k} => ∑ i ∈ (s : Finset ι), x i) := by
  have : Fintype ι := Fintype.ofFinite ι
  exact Set.Finite.bddAbove (Set.finite_range _)

/-- Any subset sum of `x` is at most the largest sum of that many entries of `x`. -/
lemma sum_le_largestKSum [Finite ι] (x : ι → ℝ) (s : Finset ι) :
    ∑ i ∈ s, x i ≤ largestKSum x s.card :=
  le_ciSup (bddAbove_range_subtype_sum x s.card) (⟨s, rfl⟩ : {t : Finset ι // t.card = s.card})

/-- The largest sum of `k` entries is at most `c` as soon as every `k`-subset sum is at most `c`
(and there is at least one `k`-subset, i.e. `k ≤ card ι`). -/
lemma largestKSum_le [Fintype ι] {x : ι → ℝ} {k : ℕ} {c : ℝ} (hk : k ≤ Fintype.card ι)
    (h : ∀ s : Finset ι, s.card = k → ∑ i ∈ s, x i ≤ c) :
    largestKSum x k ≤ c := by
  obtain ⟨t, _, ht⟩ :=
    Finset.exists_subset_card_eq (show k ≤ (univ : Finset ι).card by simpa using hk)
  have : Nonempty {s : Finset ι // s.card = k} := ⟨t, ht⟩
  exact ciSup_le fun s => h s s.property

/-- Reindexing the entries of `x` along any equivalence `e : κ ≃ ι` leaves the largest sum of `k`
entries unchanged: the `k`-element subsets of the two index types are in bijection via `e`. -/
lemma largestKSum_comp_equiv {κ : Type*} (x : ι → ℝ) (e : κ ≃ ι) (k : ℕ) :
    largestKSum (x ∘ e) k = largestKSum x k := by
  let E : {s : Finset κ // s.card = k} ≃ {s : Finset ι // s.card = k} :=
    (e.finsetCongr).subtypeEquiv (by intro t; simp [Equiv.finsetCongr_apply])
  have key : ∀ s : {s : Finset κ // s.card = k},
      ∑ i ∈ (s : Finset κ), (x ∘ e) i = ∑ i ∈ (E s : Finset ι), x i := by
    intro s
    simp only [E, Equiv.subtypeEquiv_apply, Equiv.finsetCongr_apply, Finset.sum_map,
      Function.comp_apply, Equiv.coe_toEmbedding]
  calc largestKSum (x ∘ e) k
      = ⨆ s : {s : Finset κ // s.card = k}, ∑ i ∈ (E s : Finset ι), x i := iSup_congr key
    _ = largestKSum x k :=
        Equiv.iSup_comp (g := fun t : {s : Finset ι // s.card = k} => ∑ i ∈ (t : Finset ι), x i) E

/-- `x` is *majorized* by `y` (written `x ≺ y` in the literature): the sum of the `k` largest
entries of `x` is at most the sum of the `k` largest entries of `y` for every `k`, and the total
sums agree.  This is recorded compactly by requiring that every subset sum of `x` is bounded by the
largest equal-sized subset sum of `y`, together with equality of the total sums. -/
def Majorize [Fintype ι] (x y : ι → ℝ) : Prop :=
  (∑ i, x i = ∑ i, y i) ∧ ∀ s : Finset ι, ∑ i ∈ s, x i ≤ largestKSum y s.card

variable [Fintype ι]

/-- Majorization preserves the total sum. -/
lemma Majorize.sum_eq {x y : ι → ℝ} (h : Majorize x y) : ∑ i, x i = ∑ i, y i := h.1

/-- Majorization is reflexive. -/
@[refl]
lemma Majorize.refl (x : ι → ℝ) : Majorize x x :=
  ⟨rfl, fun s => sum_le_largestKSum x s⟩

/-- No subset has cardinality greater than the dimension. -/
lemma largestKSum_eq_zero (x : ι → ℝ) {k : ℕ} (h : Fintype.card ι < k) :
    largestKSum x k = 0 := by
  have : IsEmpty {s : Finset ι // s.card = k} :=
    ⟨fun s => h.not_ge (s.property ▸ Finset.card_le_univ s.val)⟩
  exact Real.iSup_of_isEmpty _

/-- Majorization is exactly the textbook condition: the sum of the `k` largest entries of `x` is at
most that of `y` for every `k`, together with equality of the total sums. -/
lemma majorize_iff_forall_largestKSum {x y : ι → ℝ} :
    Majorize x y ↔ (∑ i, x i = ∑ i, y i) ∧ ∀ k, largestKSum x k ≤ largestKSum y k := by
  constructor
  · rintro ⟨hsum, h⟩
    refine ⟨hsum, fun k => ?_⟩
    rcases le_or_gt k (Fintype.card ι) with hk | hk
    · exact largestKSum_le hk fun s hs => hs ▸ h s
    · rw [largestKSum_eq_zero x hk, largestKSum_eq_zero y hk]
  · rintro ⟨hsum, h⟩
    exact ⟨hsum, fun s => (sum_le_largestKSum x s).trans (h s.card)⟩

/-- Majorization is transitive. -/
lemma Majorize.trans {x y z : ι → ℝ} (hxy : Majorize x y) (hyz : Majorize y z) : Majorize x z :=
  ⟨hxy.sum_eq.trans hyz.sum_eq, fun s =>
    (hxy.2 s).trans ((majorize_iff_forall_largestKSum.mp hyz).2 s.card)⟩

/-- Majorization is unchanged when the entries of the smaller vector are permuted. -/
lemma Majorize.comp_perm_left {x y : ι → ℝ} (σ : Equiv.Perm ι) :
    Majorize (x ∘ σ) y ↔ Majorize x y := by
  rw [majorize_iff_forall_largestKSum, majorize_iff_forall_largestKSum]
  simp only [Function.comp_apply, Equiv.sum_comp, largestKSum_comp_equiv]

/-- Majorization is unchanged when the entries of the larger vector are permuted. -/
lemma Majorize.comp_perm_right {x y : ι → ℝ} (σ : Equiv.Perm ι) :
    Majorize x (y ∘ σ) ↔ Majorize x y := by
  rw [majorize_iff_forall_largestKSum, majorize_iff_forall_largestKSum]
  simp only [Function.comp_apply, Equiv.sum_comp, largestKSum_comp_equiv]

/-- Any permutation of `y` is majorized by `y`. -/
lemma majorize_comp_perm_self (y : ι → ℝ) (σ : Equiv.Perm ι) : Majorize (y ∘ σ) y :=
  (Majorize.comp_perm_left σ).2 (Majorize.refl y)

/-- Applying a permutation matrix to `y` produces a vector majorized by `y`. -/
lemma majorize_permMatrix_mulVec_self [DecidableEq ι] (y : ι → ℝ) (σ : Equiv.Perm ι) :
    Majorize (σ.permMatrix ℝ *ᵥ y) y := by
  rw [Matrix.permMatrix_mulVec]
  exact majorize_comp_perm_self y σ

/-- Reindexing both vectors along a single equivalence `e : κ ≃ ι` preserves majorization: the
largest-`k`-sum characterization is invariant under a common bijective reindexing of the entries. -/
lemma Majorize.comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) {x y : ι → ℝ} :
    Majorize (x ∘ e) (y ∘ e) ↔ Majorize x y := by
  rw [majorize_iff_forall_largestKSum, majorize_iff_forall_largestKSum]
  simp only [Function.comp_apply, Equiv.sum_comp, largestKSum_comp_equiv]

/-- The vectors majorized by a fixed vector form a convex set. -/
lemma convex_setOf_majorize (y : ι → ℝ) : Convex ℝ {x | Majorize x y} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  obtain ⟨hs₁, hl₁⟩ := hx₁
  obtain ⟨hs₂, hl₂⟩ := hx₂
  refine ⟨?_, fun s => ?_⟩
  · calc ∑ i, (a • x₁ + b • x₂) i
        = a * ∑ i, x₁ i + b * ∑ i, x₂ i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
      _ = a * ∑ i, y i + b * ∑ i, y i := by rw [hs₁, hs₂]
      _ = ∑ i, y i := by rw [← add_mul, hab, one_mul]
  · calc ∑ i ∈ s, (a • x₁ + b • x₂) i
        = a * ∑ i ∈ s, x₁ i + b * ∑ i ∈ s, x₂ i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
      _ ≤ a * largestKSum y s.card + b * largestKSum y s.card :=
          add_le_add (mul_le_mul_of_nonneg_left (hl₁ s) ha)
            (mul_le_mul_of_nonneg_left (hl₂ s) hb)
      _ = largestKSum y s.card := by rw [← add_mul, hab, one_mul]

/-- Every convex combination of permutations of a vector is majorized by it. -/
lemma majorize_sum_smul_permMatrix_mulVec [DecidableEq ι] (y : ι → ℝ)
    {w : Equiv.Perm ι → ℝ} (hw : ∀ σ, 0 ≤ w σ) (hw1 : ∑ σ, w σ = 1) :
    Majorize (∑ σ : Equiv.Perm ι, w σ • (σ.permMatrix ℝ *ᵥ y)) y :=
  (convex_setOf_majorize y).sum_mem (fun σ _ => hw σ) hw1
    (fun σ _ => majorize_permMatrix_mulVec_self y σ)

/-- Applying a doubly stochastic matrix to `y` produces a vector majorized by `y`. -/
lemma Majorize.of_mem_doublyStochastic [DecidableEq ι] {D : Matrix ι ι ℝ}
    (hD : D ∈ doublyStochastic ℝ ι) (y : ι → ℝ) : Majorize (D *ᵥ y) y := by
  obtain ⟨w, hw, hw1, hwD⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
  rw [← hwD, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]
  exact majorize_sum_smul_permMatrix_mulVec y hw hw1

/-- When `k ≤ n`, exactly `k` of the indices in `Fin n` satisfy `(i : ℕ) < k`: the leading `k`
indices form the prefix `{0, …, k-1}`. -/
private lemma card_filter_lt {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (univ.filter (fun i : Fin n => (i : ℕ) < k)).card = k := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if i < k then 1 else 0) n,
    ← Finset.card_filter]
  have : {i ∈ range n | i < k} = range k := by ext x; simp only [mem_filter, mem_range]; lia
  rw [this, card_range]

/-- For an antitone `z : Fin n → ℝ`, any `k`-element subset sum is at most the sum over the first
`k` indices.  Since `z` is decreasing, its `k` largest entries are the leading ones; the pinch
below bounds the entries of `z` outside the prefix by those inside it. -/
private lemma sum_le_sum_prefix_of_antitone {n : ℕ} {z : Fin n → ℝ} (hz : Antitone z) {k : ℕ}
    (hk : k ≤ n) (s : Finset (Fin n)) (hs : s.card = k) :
    ∑ i ∈ s, z i ≤ ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k), z i := by
  set P : Finset (Fin n) := univ.filter (fun i : Fin n => (i : ℕ) < k) with hP
  have hPcard : P.card = k := by rw [hP]; exact card_filter_lt k hk
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0; rw [Finset.card_eq_zero] at hs; subst hs; simp [Finset.card_eq_zero.mp hPcard]
  rw [← Finset.sum_inter_add_sum_sdiff s P z, ← Finset.sum_inter_add_sum_sdiff P s z,
    Finset.inter_comm P s]
  have hcard : (s \ P).card = (P \ s).card := Finset.card_sdiff_comm (by rw [hs, hPcard])
  have hb : (k - 1) < n := by lia
  set b : ℝ := z ⟨k - 1, hb⟩ with hbdef
  have hBC : ∑ i ∈ s \ P, z i ≤ ∑ i ∈ P \ s, z i := by
    calc ∑ i ∈ s \ P, z i ≤ (s \ P).card • b := by
            apply Finset.sum_le_card_nsmul
            intro i hi
            simp only [Finset.mem_sdiff, hP, mem_filter, Finset.mem_univ, true_and, not_lt] at hi
            exact hz (by simp only [Fin.le_def]; lia)
      _ = (P \ s).card • b := by rw [hcard]
      _ ≤ ∑ i ∈ P \ s, z i := by
            apply Finset.card_nsmul_le_sum
            intro j hj
            simp only [Finset.mem_sdiff, hP, mem_filter, Finset.mem_univ, true_and] at hj
            exact hz (by simp only [Fin.le_def]; lia)
  exact add_le_add_right hBC _

/-- The largest sum of `k` entries of an antitone `z : Fin n → ℝ` (with `k ≤ n`) is realised by its
first `k` entries: for a decreasing vector the `k` largest entries are exactly the leading ones. -/
lemma largestKSum_eq_sum_prefix_of_antitone {n : ℕ} {z : Fin n → ℝ} (hz : Antitone z) (k : ℕ)
    (hk : k ≤ n) :
    largestKSum z k = ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k), z i := by
  refine le_antisymm (largestKSum_le (by rw [Fintype.card_fin]; exact hk)
    fun s hs => sum_le_sum_prefix_of_antitone hz hk s hs) ?_
  have hPcard : (univ.filter (fun i : Fin n => (i : ℕ) < k)).card = k := card_filter_lt k hk
  have hle := sum_le_largestKSum z (univ.filter (fun i : Fin n => (i : ℕ) < k))
  rwa [hPcard] at hle

/-- Pairing with nonincreasing weights is maximized by the larger vector in decreasing order. -/
lemma Majorize.sum_mul_le_of_antitone {n : ℕ} {x y c : Fin n → ℝ} (h : Majorize x y)
    (hy : Antitone y) (hc : Antitone c) :
    ∑ i, c i * x i ≤ ∑ i, c i * y i := by
  let P (k : ℕ) := univ.filter (fun j : Fin n => (j : ℕ) < k)
  let M (k : ℕ) := ∑ i ∈ P k, (y i - x i)
  let C (i : ℕ) := if hi : i < n then c ⟨i, hi⟩ else 0
  have inc (i : Fin n) : M (i.val + 1) - M i.val = y i - x i := by
    have hins : P (i.val + 1) = insert i (P i.val) := by
      ext j
      simp only [P, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      lia
    rw [show M (i.val + 1) = (y i - x i) + M i.val from by
      simp only [M, hins, Finset.sum_insert (show i ∉ P i.val by simp [P])], add_sub_cancel_right]
  have hM (k : ℕ) (hk : k ≤ n) : 0 ≤ M k := by
    rw [show M k = _ from Finset.sum_sub_distrib (s := P k) (f := y) (g := x), sub_nonneg]
    have hle := h.2 (P k)
    rwa [show (P k).card = k from card_filter_lt k hk,
      largestKSum_eq_sum_prefix_of_antitone hy k hk] at hle
  have hM0 : M 0 = 0 := by simp [M, P]
  have hMn : M n = 0 := by
    have hfull : P n = univ := by ext j; simp [P]
    simp only [M, hfull, Finset.sum_sub_distrib, h.sum_eq, sub_self]
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  have hconv : ∑ i, (c i * y i - c i * x i) =
      ∑ i ∈ range n, C i • (M (i + 1) - M i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => C j • (M (j + 1) - M j)) n]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inc, smul_eq_mul, ← mul_sub]
    simp [C]
  rw [hconv, Finset.sum_range_by_parts C (fun j => M (j + 1) - M j) n]
  simp only [Finset.sum_range_sub M, hM0, hMn, sub_zero, smul_zero, zero_sub, neg_nonneg]
  refine Finset.sum_nonpos fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hi1 : i + 1 < n := by lia
  have hi0 : i < n := by lia
  rw [smul_eq_mul]
  refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (hM _ hi1.le)
  simp only [C, hi1, hi0, dite_true]
  exact hc (by simp only [Fin.le_def]; lia)

private lemma exists_perm_sum_mul_le_fin {n : ℕ} {x y c : Fin n → ℝ} (h : Majorize x y) :
    ∃ τ : Equiv.Perm (Fin n), ∑ i, c i * x i ≤ ∑ i, c i * y (τ i) := by
  have hanti : ∀ (z : Fin n → ℝ), Antitone (z ∘ (Tuple.sort (fun i => - z i))) := by
    intro z a b hab
    have h2 := Tuple.monotone_sort (fun i => - z i) hab
    simp only [Function.comp_apply] at h2 ⊢; linarith
  set σc := Tuple.sort (fun i => - c i)
  set σy := Tuple.sort (fun i => - y i)
  have hcA : Antitone (c ∘ σc) := hanti c
  have hyA : Antitone (y ∘ σy) := hanti y
  have hm : Majorize (x ∘ σc) (y ∘ σy) :=
    (Majorize.comp_perm_left σc).mpr ((Majorize.comp_perm_right σy).mpr h)
  refine ⟨σc.symm.trans σy, ?_⟩
  rw [← Equiv.sum_comp σc (fun j => c j * x j)]
  refine (hm.sum_mul_le_of_antitone hyA hcA).trans_eq ?_
  rw [← Equiv.sum_comp σc (fun j => c j * y ((σc.symm.trans σy) j))]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- A permutation of the larger vector achieves at least the same linear objective. -/
lemma Majorize.exists_perm_sum_mul_le {x y : ι → ℝ} (h : Majorize x y) (c : ι → ℝ) :
    ∃ σ : Equiv.Perm ι, ∑ i, c i * x i ≤ ∑ i, c i * y (σ i) := by
  let e := Fintype.equivFin ι
  have hM' := (Majorize.comp_equiv e.symm).mpr h
  obtain ⟨τ, hτ⟩ := exists_perm_sum_mul_le_fin (c := c ∘ e.symm) hM'
  refine ⟨e.trans (τ.trans e.symm), ?_⟩
  have hLHS : ∑ j, c j * x j = ∑ i, (c ∘ e.symm) i * (x ∘ e.symm) i :=
    (Equiv.sum_comp e.symm (fun j => c j * x j)).symm
  have hRHS : ∑ j, c j * y ((e.trans (τ.trans e.symm)) j)
      = ∑ i, (c ∘ e.symm) i * (y ∘ e.symm) (τ i) := by
    rw [← Equiv.sum_comp e.symm (fun j => c j * y ((e.trans (τ.trans e.symm)) j))]
    apply Finset.sum_congr rfl; intro i _
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [hLHS, hRHS]; exact hτ

/-- The image of the doubly stochastic matrices under evaluation at `y` is a closed convex
set containing every permutation of `y`. A separating functional would contradict
`Majorize.exists_perm_sum_mul_le`. -/
lemma Majorize.exists_doublyStochastic_mulVec [DecidableEq ι] {x y : ι → ℝ} (h : Majorize x y) :
    ∃ D ∈ doublyStochastic ℝ ι, D *ᵥ y = x := by
  classical
  -- the linear map `D ↦ D *ᵥ y`, and the image `S` of the doubly stochastic matrices under it
  let L : Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun D => D *ᵥ y
      map_add' := fun A B => Matrix.add_mulVec A B y
      map_smul' := fun a A => Matrix.smul_mulVec a A y }
  set S : Set (ι → ℝ) := ⇑L '' ↑(doublyStochastic ℝ ι) with hSdef
  suffices hxS : x ∈ S from hxS
  by_contra hx
  -- `S` is convex and closed
  have hSconv : Convex ℝ S := convex_doublyStochastic.linear_image L
  have hSclosed : IsClosed S := by
    rw [hSdef, doublyStochastic_eq_convexHull_permMatrix, LinearMap.image_convexHull]
    exact Set.Finite.isClosed_convexHull ℝ
      (Set.Finite.image _ (Set.finite_range fun σ : Equiv.Perm ι => σ.permMatrix ℝ))
  -- separate `x` from `S`
  obtain ⟨f, u, hfs, hfx⟩ := geometric_hahn_banach_closed_point hSconv hSclosed hx
  -- represent `f` as a weighted coordinate sum with weights `c`
  let c : ι → ℝ := fun i => f (Pi.single i 1 : ι → ℝ)
  have hfrepr : ∀ v : ι → ℝ, f v = ∑ i, c i * v i := by
    intro v
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsingle : Pi.single i (v i) = v i • (Pi.single i 1 : ι → ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [hsingle, map_smul, smul_eq_mul, mul_comm]
  -- the analytic obstruction contradicts the strict separation
  obtain ⟨σ, hσ⟩ := h.exists_perm_sum_mul_le c
  have hmem : (σ.permMatrix ℝ *ᵥ y) ∈ S := by
    rw [hSdef]; exact ⟨σ.permMatrix ℝ, permMatrix_mem_doublyStochastic, rfl⟩
  have h1 : f (σ.permMatrix ℝ *ᵥ y) < u := hfs _ hmem
  rw [hfrepr] at h1 hfx
  simp only [Matrix.permMatrix_mulVec, Function.comp_apply] at h1
  exact hfx.not_ge (hσ.trans h1.le)

/-- A vector is majorized by another iff a doubly stochastic matrix maps the latter to it. -/
theorem majorize_iff_exists_doublyStochastic [DecidableEq ι] {x y : ι → ℝ} :
    Majorize x y ↔ ∃ D ∈ doublyStochastic ℝ ι, D *ᵥ y = x := by
  refine ⟨fun h => h.exists_doublyStochastic_mulVec, ?_⟩
  rintro ⟨D, hD, rfl⟩
  exact Majorize.of_mem_doublyStochastic hD y

/-- A vector is majorized by another iff it is a convex combination of its permutations. -/
theorem majorize_iff_exists_sum_perm [DecidableEq ι] {x y : ι → ℝ} :
    Majorize x y ↔ ∃ w : Equiv.Perm ι → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
      x = ∑ σ : Equiv.Perm ι, w σ • (σ.permMatrix ℝ *ᵥ y) := by
  constructor
  · intro h
    obtain ⟨D, hD, hDx⟩ := h.exists_doublyStochastic_mulVec
    obtain ⟨w, hw, hw1, hwD⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
    refine ⟨w, hw, hw1, ?_⟩
    rw [← hDx, ← hwD, Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec]
  · rintro ⟨w, hw, hw1, rfl⟩
    exact majorize_sum_smul_permMatrix_mulVec y hw hw1

/-- Total excess over a threshold. -/
noncomputable def tailSum (x : ι → ℝ) (t : ℝ) : ℝ := ∑ i, max (x i - t) 0

/-- The tail function is the sum, over the entries strictly above the threshold, of the shifted
entries `x i - t`: the entries at or below `t` contribute a zero positive part. -/
lemma tailSum_eq_sum_filter (x : ι → ℝ) (t : ℝ) :
    tailSum x t = ∑ i ∈ univ.filter (fun i => t < x i), (x i - t) := by
  rw [tailSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : t < x i
  · rw [ite_eq_left h, max_eq_left (by linarith)]
  · rw [ite_eq_right h, max_eq_right (by linarith [not_lt.mp h])]

/-- The largest sum of `k` entries never exceeds `tailSum x t + k · t`: every `k`-subset sum
`∑ i ∈ s, x i = ∑ i ∈ s, (x i - t) + k · t` is bounded by `tailSum x t + k · t`, since each shifted
entry `x i - t` is at most its positive part `max (x i - t) 0` and these are nonnegative.  This is
the "easy" half of the conjugacy between `largestKSum` and `tailSum`. -/
lemma largestKSum_le_tailSum_add (x : ι → ℝ) (t : ℝ) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    largestKSum x k ≤ tailSum x t + k * t := by
  refine largestKSum_le hk fun s hs => ?_
  have hle : ∑ i ∈ s, (x i - t) ≤ tailSum x t := by
    rw [tailSum]
    exact (Finset.sum_le_sum fun i _ => le_max_left _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => le_max_right _ _)
  have hsplit : ∑ i ∈ s, x i = ∑ i ∈ s, (x i - t) + s.card * t := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsplit, hs]
  linarith

omit [Fintype ι] in
/-- The largest sum of `0` entries is `0`: the empty subset is the only `0`-element subset. -/
lemma largestKSum_zero [Finite ι] (x : ι → ℝ) : largestKSum x 0 = 0 := by
  have : Nonempty {s : Finset ι // s.card = 0} := ⟨⟨∅, Finset.card_empty⟩⟩
  refine le_antisymm (ciSup_le fun s => ?_) ?_
  · rw [Finset.card_eq_zero.mp s.property]; simp
  · simpa using sum_le_largestKSum x (∅ : Finset ι)

/-- The largest sum of `k` entries is *attained*: when `k ≤ card ι` there is an actual
`k`-element subset whose entry-sum equals `largestKSum x k`. -/
lemma largestKSum_attained (x : ι → ℝ) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∃ s : Finset ι, s.card = k ∧ largestKSum x k = ∑ i ∈ s, x i := by
  classical
  obtain ⟨t0, -, ht0⟩ :=
    Finset.exists_subset_card_eq (show k ≤ (univ : Finset ι).card by simpa using hk)
  have : Nonempty {s : Finset ι // s.card = k} := ⟨t0, ht0⟩
  obtain ⟨s0, hs0max⟩ :=
    Finite.exists_max (fun s : {s : Finset ι // s.card = k} => ∑ i ∈ (s : Finset ι), x i)
  exact ⟨s0, s0.property, le_antisymm (ciSup_le fun s => hs0max s)
    (le_ciSup (bddAbove_range_subtype_sum x k) s0)⟩

/-- The smallest entry of a maximizing subset gives a threshold attaining the upper bound. -/
lemma exists_tailSum_apply_add_eq_largestKSum {y : ι → ℝ} {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    ∃ i : ι, tailSum y (y i) + k * y i = largestKSum y k := by
  classical
  obtain ⟨S, hScard, hSsum⟩ := largestKSum_attained y hk
  have hSne : S.Nonempty := by rw [← Finset.card_pos, hScard]; lia
  obtain ⟨i0, hi0S, hi0min⟩ := S.exists_min_image y hSne
  refine ⟨i0, ?_⟩
  -- exchange: every entry outside the maximising set is at most the set's smallest entry `y i₀`
  have hout : ∀ j, j ∉ S → y j ≤ y i0 := by
    intro j hj
    have hjE : j ∉ S.erase i0 := fun h => hj (Finset.mem_of_mem_erase h)
    have hcard' : (insert j (S.erase i0)).card = k := by
      rw [Finset.card_insert_of_notMem hjE, Finset.card_erase_of_mem hi0S, hScard]; lia
    have hle : ∑ i ∈ insert j (S.erase i0), y i ≤ ∑ i ∈ S, y i := by
      have hb := sum_le_largestKSum y (insert j (S.erase i0))
      rw [hcard', hSsum] at hb; exact hb
    rw [Finset.sum_insert hjE] at hle
    have hea := S.sum_erase_add y hi0S
    linarith
  -- evaluate the tail function at the threshold `t = y i₀`
  have hzero : ∀ i ∈ (univ : Finset ι), i ∉ S → max (y i - y i0) 0 = 0 :=
    fun i _ hiS => max_eq_right (by linarith [hout i hiS])
  have htail : tailSum y (y i0) = ∑ i ∈ S, (y i - y i0) := by
    rw [tailSum, ← Finset.sum_subset (Finset.subset_univ S) hzero]
    exact Finset.sum_congr rfl fun i hi => max_eq_left (by linarith [hi0min i hi])
  rw [htail, hSsum, Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul]; ring

/-- Majorization bounds the total excess over every threshold. -/
theorem Majorize.tailSum_le {x y : ι → ℝ} (h : Majorize x y) (t : ℝ) :
    tailSum x t ≤ tailSum y t := by
  let s := univ.filter (fun i => t < x i)
  rw [tailSum_eq_sum_filter, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, sub_le_iff_le_add]
  exact (h.2 s).trans (largestKSum_le_tailSum_add y t s.card_le_univ)

/-- It suffices to check thresholds that occur among the entries of the larger vector. -/
theorem majorize_iff_tailSum_at_right {x y : ι → ℝ} :
    Majorize x y ↔ (∀ i, tailSum x (y i) ≤ tailSum y (y i)) ∧ ∑ i, x i = ∑ i, y i := by
  refine ⟨fun h => ⟨fun i => h.tailSum_le (y i), h.sum_eq⟩, ?_⟩
  rintro ⟨htail, hsum⟩
  refine ⟨hsum, fun s => ?_⟩
  rcases Nat.eq_zero_or_pos s.card with hs | hs
  · simp [Finset.card_eq_zero.mp hs, largestKSum_zero]
  obtain ⟨i, hi⟩ := exists_tailSum_apply_add_eq_largestKSum (y := y) hs s.card_le_univ
  refine (sum_le_largestKSum x s).trans ?_
  exact (largestKSum_le_tailSum_add x (y i) s.card_le_univ).trans
    ((add_le_add_left (htail i) _).trans_eq hi)

/-- Majorization is equivalent to comparison at all thresholds and equality of totals. -/
theorem majorize_iff_forall_tailSum {x y : ι → ℝ} :
    Majorize x y ↔ (∀ t : ℝ, tailSum x t ≤ tailSum y t) ∧ ∑ i, x i = ∑ i, y i :=
  ⟨fun h => ⟨h.tailSum_le, h.sum_eq⟩, fun h =>
    majorize_iff_tailSum_at_right.mpr ⟨fun i => h.1 (y i), h.2⟩⟩

/-- Majorization depends only on the two multisets of values, with multiplicities. -/
theorem majorize_congr_multiset {κ : Type*} [Fintype κ] {x y : ι → ℝ} {x' y' : κ → ℝ}
    (hx : univ.val.map x = univ.val.map x') (hy : univ.val.map y = univ.val.map y') :
    Majorize x y ↔ Majorize x' y' := by
  have eq {u : ι → ℝ} {v : κ → ℝ} (h : univ.val.map u = univ.val.map v) (t : ℝ) :
      tailSum u t = tailSum v t := by
    simpa only [tailSum, Finset.sum, Multiset.map_map, Function.comp_def] using
      congrArg (fun s : Multiset ℝ => (s.map (fun x => max (x - t) 0)).sum) h
  simp only [majorize_iff_forall_tailSum, eq hx, eq hy, Finset.sum, hx, hy]

/-- Nonnegative vectors need only be compared at nonnegative thresholds. Extra zeros then
contribute nothing, which makes the criterion suitable for spectra padded to a common length. -/
theorem majorize_iff_forall_tailSum_nonneg {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    Majorize x y ↔ (∀ t : ℝ, 0 ≤ t → tailSum x t ≤ tailSum y t) ∧ ∑ i, x i = ∑ i, y i := by
  rw [majorize_iff_forall_tailSum]
  refine ⟨fun h => ⟨fun t _ => h.1 t, h.2⟩, fun h => ⟨fun t => ?_, h.2⟩⟩
  rcases le_total 0 t with ht | ht
  · exact h.1 t ht
  have eq (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) : tailSum z t = ∑ i, z i - ∑ _i : ι, t := by
    rw [tailSum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => max_eq_left (sub_nonneg.mpr (ht.trans (hz i)))
  rw [eq x hx, eq y hy, h.2]
