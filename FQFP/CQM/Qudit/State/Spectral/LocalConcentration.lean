/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Spectral.EnergyProjection
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Local.Interaction
public import FQFP.Combinatorics.IntersectingWords
public import FQFP.CQM.Qudit.State.UnitState
import Mathlib.Data.List.FinRange
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Energy concentration for states which factor across disjoint supports

The even-moment argument uses ordered words. A centered term on a support disjoint from
all other positions gives zero expectation, even when the remaining terms do not commute.
For the product-state concentration result see Anshu, arXiv:1508.07873, Theorem 5.3.
-/

@[expose] public noncomputable section

open Finset TrotterError

namespace Qudit

variable {S : Qudit} {N : ℕ} {D : LocalAlgebras N (Operator S)}

/-- Factorization of expectations across disjoint site algebras. -/
def FactorsOnDisjoint (D : LocalAlgebras N (Operator S)) (v : S.state) : Prop :=
  ∀ {s t} {A B : Operator S}, Disjoint s t → A ∈ D.onSites s → B ∈ D.onSites t →
    inner ℂ v ((A * B) v) = inner ℂ v (A v) * inner ℂ v (B v)

private theorem sum_pow_words {ι : Type*} [Fintype ι] (A : ι → Operator S) (n : ℕ) :
    (∑ i, A i) ^ n = ∑ w : Fin n → ι, (List.ofFn (A ∘ w)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, sum_mul]
    simp_rw [mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ι)).sum_comp]
    simp [Fintype.sum_prod_type, List.ofFn_succ, Function.comp_def]

private theorem isolated_word {ι : Type*} (A : ι → Operator S) (s : ι → Finset (Fin N))
    (hA : ∀ i, A i ∈ D.onSites (s i)) {v : S.state} (hv : FactorsOnDisjoint D v)
    (hz : ∀ i, inner ℂ v (A i v) = 0) {n : ℕ} (w : Fin n → ι) (i : Fin n)
    (hi : ∀ j, j ≠ i → Disjoint (s (w i)) (s (w j))) :
    inner ℂ v ((List.ofFn (A ∘ w)).prod v) = 0 := by
  classical
  obtain ⟨l, r, he⟩ := List.mem_iff_append.mp (List.mem_finRange i)
  have hn := List.nodup_finRange n
  rw [he, List.nodup_append', List.nodup_cons] at hn
  have hout (l' : List (Fin n)) (h : i ∉ l') : (l'.map (A ∘ w)).prod ∈ D.onSites (s (w i))ᶜ := by
    apply Subalgebra.list_prod_mem
    intro X hX
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hX
    apply D.mono _ (hA (w j))
    exact fun a ha ↦ mem_compl.mpr (fun hb ↦ disjoint_left.mp (hi j (fun e ↦ h (e ▸ hj))) hb ha)
  have hl := hout l (fun h ↦ hn.2.2 h (by simp))
  have hr := hout r hn.2.1.1
  have hcomm := D.commute disjoint_compl_right (hA (w i)) hl
  rw [List.ofFn_eq_map, he, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  change inner ℂ v (((l.map (A ∘ w)).prod * (A (w i) * (r.map (A ∘ w)).prod)) v) = 0
  rw [← mul_assoc, ← hcomm.eq, mul_assoc, hv disjoint_compl_right (hA _) (mul_mem hl hr),
    hz, zero_mul]

private theorem norm_expectation_le (v : UnitState S) (A : Operator S) :
    ‖inner ℂ v.val (A v.val)‖ ≤ ‖A‖ := by
  apply (norm_inner_le_norm ..).trans
  rw [v.norm_eq_one, one_mul]
  simpa only [LinearMap.coe_toContinuousLinearMap', Operator.norm_toContinuousLinearMap,
    v.norm_eq_one, mul_one] using (LinearMap.toContinuousLinearMap A).le_opNorm v.val

/-- Count the terms (including the term itself for a nonempty support) that touch a given atom. -/
def overlapNeighborhood (H : Interaction D) (i : H.Label) : Finset H.Label := by
  classical exact univ.filter (fun j ↦ ¬ Disjoint (H.support j) (H.support i))

/-- With nonempty supports and bounded overlap, the number of atoms is extensive. -/
theorem card_le_sites_mul_overlap (H : Interaction D) (hne : ∀ i, (H.support i).Nonempty)
    {d : ℕ} (hd : ∀ i, (overlapNeighborhood H i).card ≤ d) :
    Fintype.card H.Label ≤ N * d := by
  classical
  let site (i : H.Label) := (hne i).choose
  have hsite (i) : site i ∈ H.support i := (hne i).choose_spec
  let fiber (a : Fin N) := univ.filter (fun i ↦ site i = a)
  have hc (a) : (fiber a).card ≤ d := by
    rcases (fiber a).eq_empty_or_nonempty with h | ⟨i, hi⟩
    · simp [h]
    · apply (card_le_card (t := overlapNeighborhood H i) _).trans (hd i)
      intro j hj
      have he := ((mem_filter.mp hj).2 : site j = a).trans ((mem_filter.mp hi).2).symm
      exact mem_filter.mpr ⟨mem_univ _, not_disjoint_iff.mpr ⟨site j, hsite j, he ▸ hsite i⟩⟩
  let encode (a : Fin N) : ↥(fiber a) ↪ Fin d :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc a) |>.some
  let f (i : H.Label) : Fin N × Fin d :=
    (site i, encode (site i) ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)
  have hinj : Function.Injective f := by
    intro i j h
    have decode {a b} (e : a = b) (x : ↥(fiber a)) (y : ↥(fiber b))
        (hxy : encode a x = encode b y) : x.val = y.val := by
      subst b
      exact congrArg Subtype.val ((encode a).injective hxy)
    exact decode (congrArg Prod.fst h) _ _ (congrArg Prod.snd h)
  simpa using Fintype.card_le_of_injective f hinj

/-- The order-`2m` moment of a sum of centered local observables on a factorizing input. -/
theorem centered_moment_le (H : Interaction D) (v : UnitState S) (hv : FactorsOnDisjoint D v.val)
    {A : H.Label → Operator S} (ha : ∀ i, A i ∈ D.onSites (H.support i))
    (hz : ∀ i, inner ℂ v.val (A i v.val) = 0) {J : ℝ} (hJ : 0 ≤ J) (hn : ∀ i, ‖A i‖ ≤ J)
    {d : ℕ} (hd : ∀ i, (overlapNeighborhood H i).card ≤ d) (m : ℕ) :
    (inner ℂ v.val (((∑ i, A i) ^ (2 * m)) v.val)).re ≤
      (4 * Fintype.card H.Label * d * J ^ 2 * m) ^ m := by
  classical
  let near := overlapNeighborhood H
  let word (w : Fin (2 * m) → H.Label) := (List.ofFn (A ∘ w)).prod
  let good (w : Fin (2 * m) → H.Label) := ∀ i, ∃ j, j ≠ i ∧ w i ∈ near (w j)
  have hcard := card_words_without_isolated_le near (fun a b h ↦ by
    simpa [near, overlapNeighborhood, disjoint_comm] using h) hd m
  have hword (w) : ‖word w‖ ≤ J ^ (2 * m) := by
    have h1 : ‖(1 : Operator S)‖ ≤ 1 := by
      rcases subsingleton_or_nontrivial (Operator S) with h | h
      · simp [Subsingleton.elim (1 : Operator S) 0]
      · exact norm_one.le
    have aux (l : List H.Label) : ‖(l.map A).prod‖ ≤ J ^ l.length := by
      induction l with
      | nil => simpa using h1
      | cons a l ih =>
        simpa [pow_succ'] using (norm_mul_le (A a) (l.map A).prod).trans
          (mul_le_mul (hn a) ih (norm_nonneg _) hJ)
    simpa [word, List.map_ofFn, Function.comp_def] using aux (List.ofFn w)
  rw [sum_pow_words, LinearMap.sum_apply, inner_sum, Complex.re_sum, ← sum_filter_add_sum_filter_not
    univ good]
  have hbad : ∑ w ∈ univ.filter (fun w ↦ ¬ good w), (inner ℂ v.val (word w v.val)).re = 0 := by
    apply sum_eq_zero
    intro w hw
    have h := (mem_filter.mp hw).2
    dsimp [good] at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hdis (j) (hne : j ≠ i) : Disjoint (H.support (w i)) (H.support (w j)) := by
      simpa [near, overlapNeighborhood] using hi j hne
    dsimp only [word]
    rw [isolated_word A H.support ha hv hz w i hdis, Complex.zero_re]
  change (∑ w ∈ univ.filter good, (inner ℂ v.val (word w v.val)).re) + _ ≤ _
  rw [hbad, add_zero]
  calc
    _ ≤ ∑ _w ∈ univ.filter good, J ^ (2 * m) := sum_le_sum fun w _ ↦
      (Complex.re_le_norm _).trans ((norm_expectation_le v _).trans (hword w))
    _ = ((univ.filter good).card : ℝ) * J ^ (2 * m) := by simp
    _ ≤ ((4 * Fintype.card H.Label * m * d : ℕ) : ℝ) ^ m * J ^ (2 * m) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by push_cast; rw [pow_mul]; simp only [← mul_pow]; ring
/-- Even moments bound the upper tail of the spectral measure about any real center. -/
theorem energy_tail_mul_pow_le_moment (H : Operator S) (hH : H.IsSymmetric) (v : S.state)
    (μ : ℝ) {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    let Q := Operator.energyProjection H hH (μ + x)
    x ^ (2 * m) * (inner ℂ v ((1 - Q) v)).re ≤
      (inner ℂ v (((H - (μ : ℂ) • 1) ^ (2 * m)) v)).re := by
  intro Q
  let b := hH.eigenvectorBasis rfl
  let energy := hH.eigenvalues rfl
  let tail i : ℝ := if energy i ≤ μ + x then 0 else 1
  have he (i) : H (b i) = (energy i : ℂ) • b i := hH.apply_eigenvectorBasis ..
  have hQ (i) : (1 - Q) (b i) = (tail i : ℂ) • b i := by
    change b i - Operator.energyProjection _ _ _ (b i) = _
    rw [Operator.energyProjection_apply_of_eigenvector hH (he i)]
    by_cases h : energy i ≤ μ + x <;> simp [tail, h]
  have hpow (i) (n : ℕ) : ((H - (μ : ℂ) • 1) ^ n) (b i) =
      (((energy i - μ) ^ n : ℝ) : ℂ) • b i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply, he,
        LinearMap.smul_apply, one_apply_eq_self, ← sub_smul, smul_smul, pow_succ]
      push_cast
      rfl
  rw [Operator.re_inner_apply_eq_sum_of_eigenbasis b _ tail hQ,
    Operator.re_inner_apply_eq_sum_of_eigenbasis b _ _ (fun i ↦ hpow i (2 * m)), mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases hi : energy i ≤ μ + x
  · simp only [tail, ite_eq_left hi, mul_zero]
    rw [pow_mul]
    positivity
  · simp only [tail, ite_eq_right hi, mul_one]
    exact pow_le_pow_left₀ hx (by linarith) _

/-- Gaussian tail for bounded local Hamiltonians on a factorizing input. The variance scale
uses the number of terms, maximum overlap count (including self), and squared norm cap. -/
theorem energy_tail_le_gaussian (H : Interaction D) (v : UnitState S)
    (hv : FactorsOnDisjoint D v.val) {J : ℝ} (hJ : 0 < J) (hn : ∀ i, ‖H.term i‖ ≤ J)
    {d : ℕ} (hd : ∀ i, (overlapNeighborhood H i).card ≤ d)
    (hcount : 0 < Fintype.card H.Label) (hd' : 0 < d) {x : ℝ} (hx : 0 ≤ x)
    (hmin : 8 * (16 * Fintype.card H.Label * d * J ^ 2) ≤ x ^ 2) :
    let μ := (inner ℂ v.val (H.total v.val)).re
    let Q := Operator.energyProjection H.total
      ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr H.star_total) (μ + x)
    (inner ℂ v.val ((1 - Q) v.val)).re ≤ Real.exp (-(x ^ 2 /
      (8 * (16 * Fintype.card H.Label * d * J ^ 2)))) := by
  intro μ Q
  classical
  let V : ℝ := 16 * Fintype.card H.Label * d * J ^ 2
  have hV : 0 < V := by dsimp [V]; positivity
  change 8 * V ≤ x ^ 2 at hmin
  have hx' : 0 < x := lt_of_le_of_ne hx (by rintro rfl; norm_num at hmin; linarith)
  let a (i : H.Label) := inner ℂ v.val (H.term i v.val)
  let A (i : H.Label) := H.term i - a i • 1
  have hA (i) : A i ∈ D.onSites (H.support i) :=
    sub_mem (H.supported i) ((D.onSites _).smul_mem (one_mem _) _)
  have hz (i) : inner ℂ v.val (A i v.val) = 0 := by
    simp [A, a, inner_sub_right, inner_smul_right]
  have ha (i) : ‖A i‖ ≤ 2 * J := by
    have hc : ‖a i‖ ≤ J := (norm_expectation_le v _).trans (hn i)
    have h1 : ‖(1 : Operator S)‖ ≤ 1 := by
      rcases subsingleton_or_nontrivial (Operator S) with h | h
      · simp [Subsingleton.elim (1 : Operator S) 0]
      · exact norm_one.le
    apply (norm_sub_le ..).trans
    rw [norm_smul]
    linarith [hn i, mul_le_of_le_one_right (norm_nonneg (a i)) h1]
  have hsym := (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr H.star_total
  have hμ : ∑ i, a i = (μ : ℂ) := by
    change _ = ((inner ℂ v.val (H.total v.val)).re : ℂ)
    rw [show ((inner ℂ v.val (H.total v.val)).re : ℂ) = _ from hsym.coe_re_inner_self_apply v.val]
    simp [Interaction.total, LinearMap.sum_apply, inner_sum, a]
  have hsum : ∑ i, A i = H.total - (μ : ℂ) • 1 := by
    simp only [A, sum_sub_distrib, ← sum_smul, hμ, Interaction.total]
  let m := ⌊x ^ 2 / (4 * V)⌋₊
  have hfl : (m : ℝ) ≤ x ^ 2 / (4 * V) := Nat.floor_le (by positivity)
  have hfl' : x ^ 2 / (4 * V) < m + 1 := Nat.lt_floor_add_one _
  have hm : x ^ 2 / (8 * V) ≤ m := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hfl'
    nlinarith
  have hmom := centered_moment_le H v hv hA hz (J := 2 * J) (by positivity) ha hd m
  rw [hsum] at hmom
  have htail := (energy_tail_mul_pow_le_moment H.total hsym v.val μ hx m).trans hmom
  have he : x ^ (2 * m) * (inner ℂ v.val ((1 - Q) v.val)).re ≤ (V * m) ^ m := by
    apply htail.trans_eq
    congr 1
    dsimp [V]
    ring
  have hratio : V * m / x ^ 2 ≤ Real.exp (-1) := by
    rw [div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hfl
    nlinarith [mul_le_mul_of_nonneg_right Real.exp_neg_one_gt_d9.le (sq_nonneg x)]
  rw [pow_mul] at he
  calc
    _ ≤ (V * m / x ^ 2) ^ m := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      linarith only [he]
    _ ≤ Real.exp (-1) ^ m := pow_le_pow_left₀ (by positivity) hratio _
    _ = Real.exp (-(m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hm)

end Qudit
