/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Commutator.Scaling
import FQFP.Analysis.Normed.Algebra.ProductFormula.Estimates

/-!
# Word estimates for conjugation coefficients

Each observation is made before summing the commutators. The identity observation
also controls the integral remainder, where the conjugations are unitary.
-/

@[expose] public noncomputable section

open Finset NormedSpace
open scoped RealScalar

namespace TrotterError

variable {B V : Type*} [NormedRing B] [NormedAlgebra ℝ B] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Absolute Taylor weights of the adjoint words after applying a linear observation. -/
def wordMass {s : ℕ} (f : B →ₗ[ℝ] V) (Z : Fin s → B) (Y : B) (q : ℕ) : ℝ :=
  ∑ n : Antidiag s q, (∏ i, (n.val i).factorial : ℝ)⁻¹ * ‖f (adSequence Z n.val Y)‖

theorem norm_map_conjCoeff_le {s : ℕ} (f : B →ₗ[ℝ] V) (Z : Fin s → B) (Y : B) (q : ℕ) :
    ‖f (conjCoeff Z Y q)‖ ≤ wordMass f Z Y q := by
  rw [conjCoeff, ← sum_coe_sort, wordMass, map_sum]
  simp only [map_smul]
  apply (norm_sum_le ..).trans_eq
  apply sum_congr rfl
  intro n _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

private lemma mass_weight {s q : ℕ} (n : Antidiag s q) :
    (∏ i, (n.val i).factorial : ℝ)⁻¹ =
      (Nat.multinomial univ n.val : ℝ) / q.factorial := by
  have hn := Nat.multinomial_spec (s := univ) (f := n.val)
  rw [mem_finAntidiagonal.mp n.property] at hn
  have he : (Nat.multinomial univ n.val : ℝ) * (∏ i, (n.val i).factorial : ℝ) = q.factorial := by
    rw [mul_comm]
    exact_mod_cast hn
  field_simp
  linarith

theorem norm_commutatorRemainder_le_wordMass [CompleteSpace B] [StarRing B] [CStarRing B]
    [StarModule ℝ B] {s : ℕ} (Z : Fin s → B) (Y : B) (q : ℕ) (u : ℝ)
    (hz : ∀ i, star (Z i) = -Z i) :
    ‖commutatorRemainder Z Y q u‖ ≤ |u| ^ q * wordMass LinearMap.id Z Y q := by
  cases ‹NormedAlgebra ℝ B› using NormedAlgebra.real_induction
  apply (norm_commutatorRemainder_le_of_skewAdjoint Z Y q u hz).trans_eq
  rw [αCommConj, ← sum_coe_sort, wordMass]
  simp only [mass_weight, LinearMap.id_apply,
    sum_mul, sum_div, mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

private lemma wordMass_sum_le {ι : Type*} [Fintype ι] {s} (f : B →ₗ[ℝ] V)
    (Z : Fin s → B) (Y : ι → B) (q : ℕ) :
    wordMass f Z (∑ i, Y i) q ≤ ∑ i, wordMass f Z (Y i) q := by
  unfold wordMass
  rw [sum_comm (s := (univ : Finset ι))]
  apply sum_le_sum
  intro n _
  rw [adSequence_sum, map_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)

variable {Υ Γ : ℕ} (P : ProductFormulaData Υ Γ)

/-- Suffix and full-word contributions to the product-formula defect. -/
def defectWordMass (f : B →ₗ[ℝ] V) (A : Fin Γ → B) (q : ℕ) : ℝ :=
  (∑ i, wordMass f (suffixGenerators P A i) (P.generator A i) q) +
    ∑ j, wordMass f (orderedGenerators P A) (A j) q

theorem norm_map_additiveKernelCoeff_le (f : B →ₗ[ℝ] V) (A : Fin Γ → B) (q : ℕ) :
    ‖f (additiveKernelCoeff P A q)‖ ≤ defectWordMass P f A q := by
  rw [additiveKernelCoeff, map_sub, map_sum]
  exact (norm_sub_le ..).trans (add_le_add ((norm_sum_le ..).trans (sum_le_sum
    fun _ _ ↦ norm_map_conjCoeff_le ..)) ((norm_map_conjCoeff_le ..).trans (wordMass_sum_le ..)))

theorem norm_additiveKernelRemainder_le [CompleteSpace B] [StarRing B] [CStarRing B]
    [StarModule ℝ B] (A : Fin Γ → B) (ha : ∀ j, star (A j) = -A j) (q : ℕ) (u : ℝ) :
    ‖additiveKernelRemainder P A q u‖ ≤ |u| ^ q * defectWordMass P LinearMap.id A q := by
  rw [additiveKernelRemainder, defectWordMass, mul_add, mul_sum]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro i _
    simpa only [abs_neg] using norm_commutatorRemainder_le_wordMass (suffixGenerators P A i) _
      q (-u) fun _ ↦ star_generator_of_skew P A ha _
  · apply (norm_commutatorRemainder_le_wordMass (orderedGenerators P A) _ q (-u)
        (fun _ ↦ star_generator_of_skew P A ha _)).trans
    rw [abs_neg]
    exact mul_le_mul_of_nonneg_left (wordMass_sum_le ..) (by positivity)

open ProductFormulaData

private def word {s q : ℕ} (l : Fin s → Fin Υ × Fin Γ) (j : Fin Γ)
    (n : Antidiag s q) : Fin (q + 1) → Fin Γ :=
  Fin.cons j fun i ↦ P.perm (l (layerAt q n i)).1 (l (layerAt q n i)).2

private lemma adSequence_word {s q : ℕ} (A : Fin Γ → B) (l : Fin s → Fin Υ × Fin Γ) (j : Fin Γ)
    (n : Antidiag s q) :
    adSequence (fun i ↦ A (P.perm (l i).1 (l i).2)) n.val (A j) =
      nestedComm (A ∘ word P l j n) := by
  let z (i : Fin s) := P.perm (l i).1 (l i).2
  change adSequence (A ∘ z) n.val (A j) = _
  rw [adSequence_eq_nestedComm_expandTuple, expandTuple_nat]
  have h := mem_finAntidiagonal.mp n.property
  rw [← nestedComm_cast h.symm]
  congr 1
  funext i
  refine Fin.cases ?_ (fun r ↦ ?_) i
  · simp [word, expandTuple, Function.comp_def]
  · simp [word, expandTuple, layerAt, z, Function.comp_def, Fin.cast_succ_eq]

private lemma observed_word_le {s q : ℕ} (hP : P.CoeffAbsLeOne) (f : B →ₗ[ℝ] V)
    (A : Fin Γ → B) (l : Fin s → Fin Υ × Fin Γ) (j : Fin Γ) {d : ℝ} (hd : |d| ≤ 1)
    (n : Antidiag s q) :
    ‖f (adSequence (fun i ↦ P.generator A (l i)) n.val (d • A j))‖ ≤
      ‖f (nestedComm (A ∘ word P l j n))‖ := by
  simp only [generator, adSequence_smul, adSequence_smul_fun, map_smul, norm_smul,
    Real.norm_eq_abs, abs_prod, abs_pow, adSequence_word]
  apply (mul_le_of_le_one_left (by positivity) hd).trans
  exact mul_le_of_le_one_left (norm_nonneg _) (prod_le_one₀ (fun _ _ ↦ by positivity)
    (fun i _ ↦ pow_le_one₀ (abs_nonneg _) (hP (l i))))

private lemma sum_weight (s q : ℕ) :
    ∑ n : Antidiag s q, (∏ i, (n.val i).factorial : ℝ)⁻¹ = s ^ q / q.factorial := by
  simp_rw [mass_weight]
  rw [← sum_div]
  congr 1
  change (∑ n : ↥(finAntidiagonal s q), (Nat.multinomial univ n.val : ℝ)) = _
  rw [sum_coe_sort (finAntidiagonal s q) (fun n ↦ (Nat.multinomial univ n : ℝ))]
  simpa [finAntidiagonal_eq_piAntidiag_univ] using
    (sum_pow_eq_sum_piAntidiag (univ : Finset (Fin s)) (fun _ ↦ (1 : ℝ)) q).symm

/-- Uniform per-word estimates keep the factorial denominator in the Taylor weights. -/
theorem defectWordMass_le_of_forall (hP : P.CoeffAbsLeOne) (hΥ : 1 ≤ Υ)
    (f : B →ₗ[ℝ] V) (A : Fin Γ → B) {q : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ w : Fin (q + 1) → Fin Γ, ‖f (nestedComm (A ∘ w))‖ ≤ M) :
    defectWordMass P f A q ≤ 2 * (Υ * Γ : ℝ) * ((Υ * Γ : ℝ) ^ q / q.factorial) * M := by
  let b : ℝ := Υ * Γ
  have h (l : List (Fin Υ × Fin Γ)) (hl : l.length ≤ Υ * Γ) (j : Fin Γ) (d : ℝ) (hd : |d| ≤ 1) :
      wordMass f (fun i ↦ P.generator A (l.get i)) (d • A j) q ≤ b ^ q / q.factorial * M := by
    unfold wordMass
    calc
      _ ≤ ∑ n : Antidiag l.length q, (∏ i, (n.val i).factorial : ℝ)⁻¹ * M :=
        sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
          ((observed_word_le P hP f A l.get j hd n).trans (hw _)) (by positivity)
      _ = _ := by rw [← sum_mul, sum_weight]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hM
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hbl : (l.length : ℝ) ≤ b := by dsimp [b]; exact_mod_cast hl
        exact pow_le_pow_left₀ (by positivity) hbl _
  let M' := b ^ q / q.factorial * M
  have hmain j : wordMass f (orderedGenerators P A) (A j) q ≤ M' := by
    have hh := h (evalIndexList Υ Γ) evalIndexList_length.le j 1 (by norm_num)
    rw [one_smul] at hh
    exact hh
  have hsuf i : wordMass f (suffixGenerators P A i) (P.generator A i) q ≤ M' :=
    h ((evalIndexList Υ Γ).drop _) (by simp [evalIndexList_length]) _ _ (hP i)
  apply (add_le_add (sum_le_sum fun i _ ↦ hsuf i) (sum_le_sum fun j _ ↦ hmain j)).trans
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hc : (Γ : ℝ) ≤ b := by
    dsimp [b]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hΥ)
  dsimp [M', b] at *
  have hpos : 0 ≤ (Υ * Γ : ℝ) ^ q / q.factorial * M := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hc hpos]

private def groupAt (i : Fin Υ × Fin Γ) := P.perm i.1 i.2

private lemma sum_slot_words (n : ℕ) (W : (Fin n → Fin Γ) → ℝ) :
    ∑ a : Fin n → Fin Υ × Fin Γ, W (groupAt P ∘ a) = Υ ^ n * ∑ w, W w := by
  induction n with
  | zero =>
    simp only [Fintype.sum_unique, pow_zero, one_mul]
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin Υ × Fin Γ)).sum_comp,
      ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin Γ)).sum_comp W]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.comp_cons]
    have he (i : Fin Υ × Fin Γ) := ih (fun w ↦ W (Fin.cons (groupAt P i) w))
    simp_rw [he]
    rw [← mul_sum, show (∑ i, ∑ w : Fin n → Fin Γ, W (Fin.cons (groupAt P i) w)) =
        Υ • ∑ j, ∑ w : Fin n → Fin Γ, W (Fin.cons j w) from
          P.sum_perm (fun j ↦ ∑ w, W (Fin.cons j w))]
    rw [nsmul_eq_mul, pow_succ, mul_assoc]

/-- Counting stage placements bounds the mass by a sum over all group words.
Only the number of stages remains in the multiplier. -/
theorem defectWordMass_le_sum_words (hP : P.CoeffAbsLeOne) (hΥ : 1 ≤ Υ)
    (f : B →ₗ[ℝ] V) (A : Fin Γ → B) (q : ℕ) :
    defectWordMass P f A q ≤
      2 * (Υ : ℝ) ^ (q + 1) * ∑ w : Fin (q + 1) → Fin Γ, ‖f (nestedComm (A ∘ w))‖ := by
  classical
  let W (w : Fin (q + 1) → Fin Γ) := ‖f (nestedComm (A ∘ w))‖
  let G (j : Fin Γ) := ∑ w : Fin q → Fin Γ, W (Fin.cons j w)
  have h (l : List (Fin Υ × Fin Γ)) (hl : l.Nodup) (j : Fin Γ) (d : ℝ) (hd : |d| ≤ 1) :
      wordMass f (fun i ↦ P.generator A (l.get i)) (d • A j) q ≤ Υ ^ q * G j := by
    let e (n : Antidiag l.length q) := l.get ∘ layerAt q n
    have hinj : Function.Injective e := by
      intro a b hab
      apply layerAt_injective l.length q
      funext i
      exact (List.nodup_iff_injective_get.mp hl) (congrFun hab i)
    unfold wordMass
    calc
      _ ≤ ∑ t : Fin q → Fin Υ × Fin Γ, W (Fin.cons j (groupAt P ∘ t)) := by
        apply sum_le_sum_of_injOn e hinj.injOn (subset_univ _)
        · intro n _
          apply (mul_le_of_le_one_left (norm_nonneg _) _).trans
            (observed_word_le P hP f A l.get j hd n)
          apply inv_le_one_of_one_le₀
          exact_mod_cast (show 1 ≤ ∏ i, (n.val i).factorial from
            Nat.succ_le_of_lt (prod_pos (fun i _ ↦ Nat.factorial_pos _)))
        · exact fun _ _ _ ↦ norm_nonneg _
      _ = _ := sum_slot_words P q (fun w ↦ W (Fin.cons j w))
  have hsuf i : wordMass f (suffixGenerators P A i) (P.generator A i) q ≤
      Υ ^ q * G (groupAt P i) :=
    h _ (List.Pairwise.drop evalIndexList_nodup) _ _ (hP i)
  have hmain j : wordMass f (orderedGenerators P A) (A j) q ≤ Υ ^ q * G j := by
    have hh := h (evalIndexList Υ Γ) evalIndexList_nodup j 1 (by norm_num)
    rw [one_smul] at hh
    exact hh
  apply (add_le_add (sum_le_sum fun i _ ↦ hsuf i) (sum_le_sum fun j _ ↦ hmain j)).trans
  rw [← mul_sum, ← mul_sum, show ∑ i, G (groupAt P i) = Υ • ∑ j, G j from P.sum_perm G,
    nsmul_eq_mul]
  have hs : ∑ j, G j = ∑ w, W w := by
    rw [← (Fin.consEquiv (fun _ : Fin (q + 1) ↦ Fin Γ)).sum_comp W, Fintype.sum_prod_type]
    rfl
  rw [hs, pow_succ]
  have hsum : 0 ≤ ∑ w, W w := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hone : (1 : ℝ) ≤ Υ := by exact_mod_cast hΥ
  nlinarith [mul_le_mul_of_nonneg_right hone (mul_nonneg (pow_nonneg (Nat.cast_nonneg Υ) q) hsum)]

end TrotterError
