/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Commutator.Growth
public import FQFP.Analysis.ODE.TimeOrderedConjugation
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Conjugation bounds from commutator growth

For a continuous finite word expansion, the commutator Dyson series is controlled by the
integrated exponentially weighted coefficient sum. This proves the conjugation bound of
Murota, Dai and Koczor (Appendix on commutator growth, `lem:comparison-conjugation`).
-/

@[expose] public section

namespace TrotterError

open Finset MeasureTheory ContinuousLinearMap NormedSpace
open scoped Interval
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

/-- The exponentially weighted growth bound for the action of a word. -/
def CommutatorWord.growthWeight {ι : Type*} (w : CommutatorWord ι) (K c : ℝ) : ℝ :=
  Real.exp (c * w.degree) * w.degree.factorial * (2 * K) ^ w.degree

/-- The weighted sum of the coefficient norms for a chosen finite word expansion. -/
def commutatorExpansionWeight {ι β : Type*} [Fintype β]
    (w : β → CommutatorWord ι) (γ : β → ℂ) (K c : ℝ) : ℝ :=
  ∑ i, ‖γ i‖ * (w i).growthWeight K c

variable {ι β A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The action of a finite expansion is bounded by the degree of the input times the
unweighted coefficient sum. The argument enters only through its whole norm. -/
lemma norm_lie_expansion_le_of_growthBound [Fintype β] {H : ι → A} {K : ℝ}
    (hK : IsCommutatorGrowthBound H K) (w : β → CommutatorWord ι) (γ : β → ℂ)
    {ν : ℕ} {X : A} (hX : X ∈ commutatorFiltration (𝕜 := ℂ) H ν) :
    ‖⁅∑ i, γ i • (w i).eval H, X⁆‖ ≤
      (ν : ℝ) * commutatorExpansionWeight w γ K 0 * ‖X‖ := by
  rw [sum_lie]
  refine (norm_sum_le _ _).trans ?_
  unfold commutatorExpansionWeight
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro i _
  rw [smul_lie, norm_smul]
  refine (mul_le_mul_of_nonneg_left (hK.norm_lie_eval_le (w i) hX) (norm_nonneg _)).trans_eq ?_
  simp only [CommutatorWord.growthWeight, zero_mul, Real.exp_zero, one_mul]
  ring

private lemma sum_fin_cons [Fintype β] {B : Type*} [AddCommMonoid B] {n : ℕ}
    (f : (Fin (n + 1) → β) → B) :
    ∑ p, f p = ∑ i, ∑ p : Fin n → β, f (Fin.cons i p) := by
  calc
    _ = ∑ q : β × (Fin n → β), f (Fin.cons q.1 q.2) :=
      ((Fin.consEquiv (fun _ : Fin (n + 1) => β)).sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

/-- Apply a tuple of commutator actions, with index zero acting last. -/
private def wordActions (H : ι → A) (w : β → CommutatorWord ι) (X : A) :
    (n : ℕ) → (Fin n → β) → A
  | 0, _ => X
  | n + 1, p => ⁅(w (p 0)).eval H, wordActions H w X n (p ∘ Fin.succ)⁆

private lemma wordActions_mem (H : ι → A) (w : β → CommutatorWord ι)
    {X : A} {ν : ℕ} (hX : X ∈ commutatorFiltration (𝕜 := ℂ) H ν) {n : ℕ} (p : Fin n → β) :
    wordActions H w X n p ∈ commutatorFiltration (𝕜 := ℂ) H (ν + ∑ j, (w (p j)).degree) := by
  induction n with
  | zero => simpa [wordActions] using hX
  | succ n ih =>
      rw [wordActions, Fin.sum_univ_succ, ← Nat.add_assoc, add_right_comm ν]
      exact (w (p 0)).lie_eval_mem_commutatorFiltration (ih (p ∘ Fin.succ))

private lemma norm_wordActions_le {H : ι → A} {K : ℝ} (hK : IsCommutatorGrowthBound H K)
    (w : β → CommutatorWord ι) {X : A} {ν : ℕ}
    (hX : X ∈ commutatorFiltration (𝕜 := ℂ) H ν) {n : ℕ} (p : Fin n → β)
    {D : ℕ} (hD : ν + ∑ j, (w (p j)).degree ≤ D) :
    ‖wordActions H w X n p‖ ≤ (D : ℝ) ^ n *
      (∏ j, ((w (p j)).degree.factorial : ℝ) * (2 * K) ^ (w (p j)).degree) * ‖X‖ := by
  induction n with
  | zero => simp [wordActions]
  | succ n ih =>
      rw [Fin.sum_univ_succ] at hD
      have ht : ν + ∑ j : Fin n, (w (p j.succ)).degree ≤ D := by lia
      have hb := hK.norm_lie_eval_le (w (p 0)) (wordActions_mem H w hX (p ∘ Fin.succ))
      rw [wordActions, Fin.prod_univ_succ, pow_succ]
      refine hb.trans ?_
      calc
        _ ≤ (D : ℝ) * ((w (p 0)).degree.factorial : ℝ) * (2 * K) ^ (w (p 0)).degree *
            ((D : ℝ) ^ n *
              (∏ j : Fin n, ((w (p j.succ)).degree.factorial : ℝ) *
                (2 * K) ^ (w (p j.succ)).degree) * ‖X‖) := by
          have ht' : ((ν + ∑ j : Fin n, (w (p j.succ)).degree : ℕ) : ℝ) ≤ D := by
            exact_mod_cast ht
          have hp : 0 ≤ (2 * K) ^ (w (p 0)).degree := by positivity [hK.1]
          apply mul_le_mul _ (ih (p ∘ Fin.succ) ht) (norm_nonneg _) (by positivity [hK.1])
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg _)) hp
        _ = _ := by ring

private lemma norm_wordActions_le_weight {H : ι → A} {K : ℝ} (hK : IsCommutatorGrowthBound H K)
    (w : β → CommutatorWord ι) {X : A} {ν : ℕ}
    (hX : X ∈ commutatorFiltration (𝕜 := ℂ) H ν) {n : ℕ} (p : Fin n → β) :
    ‖wordActions H w X n p‖ ≤ n.factorial * Real.exp ν * ‖X‖ *
      ∏ j, (w (p j)).growthWeight K 1 := by
  let D := ν + ∑ j, (w (p j)).degree
  have he := (div_le_iff₀ (show 0 < (n.factorial : ℝ) by positivity)).mp
    (Real.pow_div_factorial_le_exp (x := (D : ℝ)) (by positivity) n)
  refine (norm_wordActions_le hK w hX p (D := D) le_rfl).trans ?_
  calc
    _ ≤ (Real.exp D * n.factorial) *
        (∏ j, ((w (p j)).degree.factorial : ℝ) * (2 * K) ^ (w (p j)).degree) * ‖X‖ := by
      gcongr
      exact prod_nonneg fun _ _ => by positivity [hK.1]
    _ = _ := by
      simp only [D, Nat.cast_add, Nat.cast_sum, Real.exp_add, Real.exp_sum,
        CommutatorWord.growthWeight, one_mul, prod_mul_distrib]
      ring

section Coefficients

variable {R : Type*} [RCLike R]

private def orderedCoefficient (γ : β → ℝ → R) (a : ℝ) :
    (n : ℕ) → (Fin n → β) → ℝ → R
  | 0, _, _ => 1
  | n + 1, p, t => ∫ s in a..t, γ (p 0) s * orderedCoefficient γ a n (p ∘ Fin.succ) s

private lemma continuous_orderedCoefficient {γ : β → ℝ → R} (hγ : ∀ i, Continuous (γ i))
    (a : ℝ) {n : ℕ} (p : Fin n → β) :
    Continuous (orderedCoefficient γ a n p) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      exact (intervalIntegral.differentiable_integral_of_continuous
        ((hγ (p 0)).mul (ih (p ∘ Fin.succ)))).continuous

private lemma sum_orderedCoefficient [Fintype β] {γ : β → ℝ → ℝ}
    (hγ : ∀ i, Continuous (γ i)) (a t : ℝ) (n : ℕ) :
    ∑ p : Fin n → β, orderedCoefficient γ a n p t =
      dysonTerm (fun s => ∑ i, γ i s) a n t := by
  induction n generalizing t with
  | zero => simp [orderedCoefficient, dysonTerm_zero]
  | succ n ih =>
      rw [sum_fin_cons, dysonTerm_succ]
      simp only [orderedCoefficient, Fin.cons_zero, Fin.cons_comp_succ]
      have hc (i : β) (p : Fin n → β) :
          Continuous (fun s => γ i s * orderedCoefficient γ a n p s) :=
        (hγ i).mul (continuous_orderedCoefficient hγ a p)
      simp_rw [← ih, sum_mul, mul_sum]
      rw [intervalIntegral.integral_finsetSum (f := fun i s =>
        ∑ p : Fin n → β, γ i s * orderedCoefficient γ a n p s)
        (fun i _ => (continuous_finsetSum _ (fun p _ => hc i p)).intervalIntegrable a t)]
      exact sum_congr rfl fun i _ =>
        (intervalIntegral.integral_finsetSum (fun p _ => (hc i p).intervalIntegrable a t)).symm

end Coefficients

private lemma norm_orderedCoefficient_mul_weight_le {γ : β → ℝ → ℂ}
    (hγ : ∀ i, Continuous (γ i)) {a t : ℝ} (hat : a ≤ t)
    {W : β → ℝ} (hW : ∀ i, 0 ≤ W i) {n : ℕ} (p : Fin n → β) :
    ‖orderedCoefficient γ a n p t‖ * (∏ j, W (p j)) ≤
      orderedCoefficient (fun i s => ‖γ i s‖ * W i) a n p t := by
  induction n generalizing t with
  | zero => simp [orderedCoefficient]
  | succ n ih =>
      rw [orderedCoefficient, orderedCoefficient, Fin.prod_univ_succ]
      let g (s : ℝ) := ‖γ (p 0) s‖ * W (p 0) *
        orderedCoefficient (fun i s => ‖γ i s‖ * W i) a n (p ∘ Fin.succ) s
      let f (s : ℝ) := γ (p 0) s * orderedCoefficient γ a n (p ∘ Fin.succ) s
      have hg : Continuous g := ((hγ _).norm.mul continuous_const).mul
        (continuous_orderedCoefficient (fun i => (hγ i).norm.mul continuous_const) ..)
      let c := W (p 0) * ∏ j : Fin n, W (p j.succ)
      have hc : 0 ≤ c := mul_nonneg (hW _) (prod_nonneg fun _ _ => hW _)
      change ‖∫ s in a..t, f s‖ * c ≤ ∫ s in a..t, g s
      rw [mul_comm, ← norm_smul_of_nonneg hc, ← intervalIntegral.integral_smul]
      apply intervalIntegral.norm_integral_le_of_norm_le hat
        (Filter.Eventually.of_forall fun s hs => ?_) (hg.intervalIntegrable a t)
      rw [norm_smul_of_nonneg hc]
      dsimp [f, g, c]
      rw [norm_mul, show W (p 0) * (∏ j : Fin n, W (p j.succ)) *
          (‖γ (p 0) s‖ * ‖orderedCoefficient γ a n (p ∘ Fin.succ) s‖) =
          (‖γ (p 0) s‖ * W (p 0)) *
            (‖orderedCoefficient γ a n (p ∘ Fin.succ) s‖ * ∏ j : Fin n, W (p j.succ)) by ring]
      exact mul_le_mul_of_nonneg_left (ih hs.1.le (p ∘ Fin.succ)) (by positivity [hW (p 0)])

section Evolution

variable [CompleteSpace A] [Fintype β]

private lemma dysonTerm_commutatorAction_eq_sum (H : ι → A) (w : β → CommutatorWord ι)
    {γ : β → ℝ → ℂ} (hγ : ∀ i, Continuous (γ i)) (a t : ℝ) (n : ℕ) (X : A) :
    dysonTerm (fun s => commutatorAction (∑ i, γ i s • (w i).eval H)) a n t X =
      ∑ p : Fin n → β, orderedCoefficient γ a n p t • wordActions H w X n p := by
  have hG : Continuous (fun s => commutatorAction (∑ i, γ i s • (w i).eval H)) :=
    commutatorAction.continuous.comp (continuous_finsetSum _ (fun i _ =>
      (hγ i).smul continuous_const))
  induction n generalizing t with
  | zero => simp [dysonTerm_zero, orderedCoefficient, wordActions]
  | succ n ih =>
      rw [dysonTerm_succ_apply _ hG, sum_fin_cons]
      simp only [commutatorAction_apply, ih, sum_lie, lie_sum, smul_lie, lie_smul,
        smul_sum, smul_smul, orderedCoefficient, wordActions, Fin.cons_zero, Fin.cons_comp_succ]
      let f (p : Fin n → β) (i : β) (s : ℝ) :=
        (orderedCoefficient γ a n p s * γ i s) • ⁅(w i).eval H, wordActions H w X n p⁆
      have hc (p : Fin n → β) (i : β) : Continuous (f p i) :=
        ((continuous_orderedCoefficient hγ a p).mul (hγ i)).smul continuous_const
      rw [intervalIntegral.integral_finsetSum (f := fun p s => ∑ i, f p i s)
        (fun p _ => (continuous_finsetSum _ (fun i _ => hc p i)).intervalIntegrable a t),
        sum_comm]
      apply sum_congr rfl
      intro p _
      rw [intervalIntegral.integral_finsetSum (fun i _ => (hc p i).intervalIntegrable a t)]
      dsimp only [f]
      simp only [intervalIntegral.integral_smul_const, mul_comm]

/-- The conjugation estimate for a finite continuous word expansion. The bound involves the
norm of the whole input, and is independent of the norms of the generator words. -/
theorem norm_timeOrderedExp_conj_le_of_growthBound (H : ι → A)
    {K : ℝ} (hK : IsCommutatorGrowthBound H K) (w : β → CommutatorWord ι)
    (γ : β → ℝ → ℂ) (hγ : ∀ i, Continuous (γ i)) {a b : ℝ} (hab : a ≤ b)
    (hL : (∫ s in a..b, commutatorExpansionWeight w (fun i => γ i s) K 1) < 1)
    {ν : ℕ} {X : A} (hX : X ∈ commutatorFiltration (𝕜 := ℂ) H ν) :
    ‖timeOrderedExp (fun s => ∑ i, γ i s • (w i).eval H) a b * X *
        timeOrderedExp (fun s => ∑ i, γ i s • (w i).eval H) b a‖ ≤
      Real.exp ν * ‖X‖ / (1 - ∫ s in a..b, commutatorExpansionWeight w (fun i => γ i s) K 1) := by
  let G (s : ℝ) := ∑ i, γ i s • (w i).eval H
  let W (i : β) := (w i).growthWeight K 1
  let g (s : ℝ) := commutatorExpansionWeight w (fun i => γ i s) K 1
  let L : ℝ := ∫ s in a..b, g s
  have hG : Continuous G := continuous_finsetSum _ fun i _ => (hγ i).smul continuous_const
  have hW (i : β) : 0 ≤ W i := by
    unfold W CommutatorWord.growthWeight
    positivity [hK.1]
  have hg (s : ℝ) : 0 ≤ g s := sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hW i)
  have hL₀ : 0 ≤ L := intervalIntegral.integral_nonneg hab fun s _ => hg s
  have hgc : Continuous g := continuous_finsetSum _ fun i _ =>
    (hγ i).norm.mul continuous_const
  have hs := hasSum_dysonTerm_commutatorAction G hG a b X
  apply hs.norm_le_of_bounded
    (g := fun n => (Real.exp ν * ‖X‖) * L ^ n)
    (by simpa only [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hL₀ hL).mul_left (Real.exp ν * ‖X‖))
  intro n
  rw [dysonTerm_commutatorAction_eq_sum H w hγ]
  let C := (n.factorial : ℝ) * Real.exp ν * ‖X‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∑ p : Fin n → β,
        ‖orderedCoefficient γ a n p b • wordActions H w X n p‖ := norm_sum_le _ _
    _ ≤ ∑ p : Fin n → β,
        C * orderedCoefficient (fun i s => ‖γ i s‖ * W i) a n p b := by
      apply sum_le_sum
      intro p _
      rw [norm_smul]
      calc
        _ ≤ ‖orderedCoefficient γ a n p b‖ * (C * ∏ j, W (p j)) :=
          mul_le_mul_of_nonneg_left (norm_wordActions_le_weight hK w hX p) (norm_nonneg _)
        _ = C * (‖orderedCoefficient γ a n p b‖ * ∏ j, W (p j)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (norm_orderedCoefficient_mul_weight_le hγ hab hW p) hC
    _ = C * dysonTerm g a n b := by
      rw [← mul_sum, sum_orderedCoefficient (γ := fun i s => ‖γ i s‖ * W i)
        (fun i => (hγ i).norm.mul continuous_const)]
      rfl
    _ ≤ C * ‖dysonTerm g a n b‖ := mul_le_mul_of_nonneg_left (le_abs_self _) hC
    _ ≤ C * (L ^ n / n.factorial) := by
      apply mul_le_mul_of_nonneg_left _ hC
      have h := norm_dysonTerm_le_abs g hgc a n b
      have heq : (fun s => ‖g s‖) = g := funext fun s => Real.norm_of_nonneg (hg s)
      rw [heq] at h
      change ‖dysonTerm g a n b‖ ≤ ‖(1 : ℝ)‖ * |L| ^ n / n.factorial at h
      simpa only [norm_one, one_mul, abs_of_nonneg hL₀] using h
    _ = _ := by
      dsimp [C]
      field_simp

/-- A cubic-or-higher insertion retains the pairwise commutator prefactor after conjugation
by a finite continuous word expansion. -/
theorem norm_timeOrderedExp_conj_cubic_le_of_growthBound {m : ℕ} (H : Fin m → A)
    {K : ℝ} (hK : IsCommutatorGrowthBound H K) (hK₀ : 0 < K) (w : β → CommutatorWord (Fin m))
    (γ : β → ℝ → ℂ) (hγ : ∀ i, Continuous (γ i)) {a b : ℝ} (hab : a ≤ b)
    (hL : (∫ s in a..b, commutatorExpansionWeight w (fun i => γ i s) K 1) < 1)
    {κ : Type*} [Fintype κ] (v : κ → CommutatorWord (Fin m)) (x : κ → ℂ)
    (hv : ∀ i, 3 ≤ (v i).degree) :
    let G (s : ℝ) := ∑ i, γ i s • (w i).eval H
    let L := ∫ s in a..b, commutatorExpansionWeight w (fun i => γ i s) K 1
    ‖timeOrderedExp G a b * (∑ i, x i • (v i).eval H) * timeOrderedExp G b a‖ ≤
      pairCommutatorNormSum H / (12 * K ^ 2 * (1 - L)) * commutatorExpansionWeight v x K 1 := by
  let G (s : ℝ) := ∑ i, γ i s • (w i).eval H
  let L := ∫ s in a..b, commutatorExpansionWeight w (fun i => γ i s) K 1
  have hL₁ : 0 < 1 - L := sub_pos.mpr hL
  have hK₂ : 0 < 12 * K ^ 2 := by positivity
  change ‖timeOrderedExp G a b * (∑ i, x i • (v i).eval H) * timeOrderedExp G b a‖ ≤
    pairCommutatorNormSum H / (12 * K ^ 2 * (1 - L)) * commutatorExpansionWeight v x K 1
  rw [mul_sum, sum_mul, commutatorExpansionWeight, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_smul_comm, smul_mul_assoc, norm_smul]
  have h := norm_timeOrderedExp_conj_le_of_growthBound H hK w γ hγ hab hL
    ((v i).eval_mem_commutatorFiltration H le_rfl)
  have hc : ‖(v i).eval H‖ ≤
      (pairCommutatorNormSum H * (v i).degree.factorial * (2 * K) ^ (v i).degree) /
        (12 * K ^ 2) := by
    apply (le_div_iff₀ hK₂).mpr
    rw [mul_comm]
    exact hK.mul_norm_eval_le_of_three_le (v i) (hv i)
  calc
    _ ≤ ‖x i‖ * (Real.exp (v i).degree * ‖(v i).eval H‖ / (1 - L)) :=
      mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le) hL₁.le) (norm_nonneg _)).trans_eq ?_
      dsimp [CommutatorWord.growthWeight]
      rw [one_mul]
      field_simp

end Evolution

section Exact

variable {m : ℕ}

/-- Append the generators from a tuple of adjoint actions to a word, with tuple index zero
acting outermost. These are the words occurring in exact exponential conjugation. -/
def CommutatorWord.appendActions (w : CommutatorWord ι) :
    (n : ℕ) → (Fin n → ι) → CommutatorWord ι
  | 0, _ => w
  | n + 1, p => (w.appendActions n (p ∘ Fin.succ)).snoc (p 0)

/-- Each appended adjoint action adds one to the word degree. -/
@[simp] lemma CommutatorWord.degree_appendActions (w : CommutatorWord ι)
    {n : ℕ} (p : Fin n → ι) : (w.appendActions n p).degree = w.degree + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [CommutatorWord.appendActions, ih, Nat.add_assoc]

/-- The order-`n` coefficient for one word in exponential conjugation with parameter `z`. -/
def conjugationCoefficient (z γ : ℂ) (n : ℕ) : ℂ := z ^ n * γ / n.factorial

omit [NormedAlgebra ℂ A] in
private lemma norm_appendActions_eval_le (H : Fin m → A)
    (w : CommutatorWord (Fin m)) {n : ℕ} (p : Fin n → Fin m) :
    ‖(w.appendActions n p).eval H‖ ≤ (2 * maxGeneratorNorm H) ^ n * ‖w.eval H‖ := by
  induction n with
  | zero => simp [CommutatorWord.appendActions]
  | succ n ih =>
      rw [CommutatorWord.appendActions, CommutatorWord.eval_snoc, pow_succ']
      refine (norm_commutator_le _ _).trans ?_
      calc
        _ ≤ (2 * maxGeneratorNorm H) * ((2 * maxGeneratorNorm H) ^ n * ‖w.eval H‖) := by
          have hM : 0 ≤ maxGeneratorNorm H := NNReal.coe_nonneg _
          gcongr
          · exact norm_le_maxGeneratorNorm H _
          · exact ih _
        _ = _ := by ring

private lemma commutatorAction_pow_apply_sum (H : Fin m → A) (z : ℂ) (X : A) (n : ℕ) :
    (commutatorAction (z • ∑ i, H i) ^ n) X =
      ∑ p : Fin n → Fin m, z ^ n • wordActions H (fun i => ⟨i, []⟩) X n p := by
  induction n with
  | zero => simp [wordActions]
  | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, sum_fin_cons]
      simp only [commutatorAction_apply, wordActions, Fin.cons_zero, Fin.cons_comp_succ,
        CommutatorWord.eval_singleton, smul_lie, sum_lie, lie_sum, lie_smul, smul_sum,
        smul_smul, pow_succ', mul_comm (z ^ n) z]
      exact sum_comm

omit [NormedAlgebra ℂ A] in
private lemma wordActions_singleton_eq_eval (H : Fin m → A) (w : CommutatorWord (Fin m))
    {n : ℕ} (p : Fin n → Fin m) :
    wordActions H (fun i => ⟨i, []⟩) (w.eval H) n p = (w.appendActions n p).eval H := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordActions, CommutatorWord.appendActions, ih]

variable [CompleteSpace A]

/-- The Taylor series for exact conjugation, grouped by the number of appended generators. -/
theorem hasSum_exp_conj_word (H : Fin m → A) (z γ : ℂ) (w : CommutatorWord (Fin m)) :
    HasSum (fun n => ∑ p : Fin n → Fin m,
      conjugationCoefficient z γ n • (w.appendActions n p).eval H)
      (exp (z • ∑ i, H i) * (γ • w.eval H) * exp (-(z • ∑ i, H i))) := by
  let G := z • ∑ i, H i
  have hs := hasSum_dysonTerm_commutatorAction (fun _ => G) continuous_const 0 1 (γ • w.eval H)
  simp only [timeOrderedExp_const, sub_zero, one_smul, zero_sub, neg_smul] at hs
  convert hs using 1
  funext n
  rw [dysonTerm_const_real, sub_zero, one_pow, smul_apply, commutatorAction_pow_apply_sum,
    one_div, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_sum]
  apply sum_congr rfl
  intro p _
  rw [smul_smul]
  have hscale : ∀ {k} (q : Fin k → Fin m),
      wordActions H (fun i => ⟨i, []⟩) (γ • w.eval H) k q =
        γ • wordActions H (fun i => ⟨i, []⟩) (w.eval H) k q := by
    intro k q
    induction k with
    | zero => rfl
    | succ k ih => simp [wordActions, ih, lie_smul]
  rw [hscale, wordActions_singleton_eq_eval, smul_smul]
  congr 1
  simp only [conjugationCoefficient, RCLike.ofReal_inv, RCLike.ofReal_natCast, div_eq_mul_inv]
  ring

private lemma sum_growthWeight_appendActions (w : CommutatorWord (Fin m)) (z γ : ℂ)
    (K : ℝ) (n : ℕ) :
    ∑ p : Fin n → Fin m,
        ‖conjugationCoefficient z γ n‖ * (w.appendActions n p).growthWeight K 1 =
      (‖γ‖ * w.growthWeight K 1) * ((n + w.degree).choose w.degree : ℝ) *
        (2 * Real.exp 1 * m * K * ‖z‖) ^ n := by
  have hf : ((n + w.degree).choose w.degree : ℝ) * n.factorial * w.degree.factorial =
      (w.degree + n).factorial := by
    exact_mod_cast (by
      rw [Nat.add_choose_mul_factorial_mul_factorial, Nat.add_comm] :
        (n + w.degree).choose w.degree * n.factorial * w.degree.factorial =
          (w.degree + n).factorial)
  simp only [CommutatorWord.degree_appendActions, CommutatorWord.growthWeight, one_mul,
    conjugationCoefficient, norm_div, norm_mul, norm_pow, Complex.norm_natCast, sum_const,
    card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_add,
    Real.exp_add, mul_pow, pow_add, ← hf]
  rw [← mul_one (n : ℝ), Real.exp_natCast_mul]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The sum of the order-by-order weights of exact conjugation is at most twice the
input word's weight with exponent parameter four. -/
theorem hasSum_growthWeight_exp_conj_word (w : CommutatorWord (Fin m)) (z γ : ℂ)
    {K : ℝ} (hK : 0 ≤ K) (hz : 2 * Real.exp 1 * m * K * ‖z‖ ≤ 1 / 2) :
    ∃ B, HasSum (fun n => ∑ p : Fin n → Fin m,
      ‖conjugationCoefficient z γ n‖ * (w.appendActions n p).growthWeight K 1) B ∧
        B ≤ 2 * (‖γ‖ * w.growthWeight K 4) := by
  let r := 2 * Real.exp 1 * m * K * ‖z‖
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr : r ≤ 1 / 2 := hz
  have hr₁ : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr₀]; linarith
  let C := ‖γ‖ * w.growthWeight K 1
  have hC : 0 ≤ C := by dsimp [C, CommutatorWord.growthWeight]; positivity
  refine ⟨C * (1 / (1 - r) ^ (w.degree + 1)), ?_, ?_⟩
  · simpa only [sum_growthWeight_appendActions, C, r, mul_assoc] using
      (hasSum_choose_mul_geometric_of_norm_lt_one w.degree hr₁).mul_left C
  have hrsub : 0 < 1 - r := by linarith
  have hbase : 1 / (1 - r) ≤ 2 := by
    rw [div_le_iff₀ hrsub]
    linarith
  have hpow : (2 : ℝ) ^ w.degree ≤ Real.exp (3 * w.degree) := by
    rw [Real.exp_mul_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 3]) _
  calc
    _ = C * (1 / (1 - r)) ^ (w.degree + 1) := by rw [div_pow, one_pow]
    _ ≤ C * 2 ^ (w.degree + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_div_nonneg.mpr hrsub.le) hbase _) hC
    _ ≤ C * (Real.exp (3 * w.degree) * 2) := by rw [pow_succ]; gcongr
    _ = _ := by
      dsimp [C, CommutatorWord.growthWeight]
      rw [one_mul, show (4 : ℝ) * w.degree = w.degree + 3 * w.degree by ring, Real.exp_add]
      ring

omit [CompleteSpace A] in
private lemma summable_norm_exp_conj_word (H : Fin m → A) (z γ : ℂ)
    (w : CommutatorWord (Fin m)) :
    let f (p : Σ n : ℕ, Fin n → Fin m) :=
      ‖conjugationCoefficient z γ p.1 • (w.appendActions p.1 p.2).eval H‖
    Summable f ∧ (∑' p, f p) ≤
      ‖γ • w.eval H‖ * Real.exp (2 * maxGeneratorNorm H * m * ‖z‖) := by
  let f (p : Σ n : ℕ, Fin n → Fin m) :=
    ‖conjugationCoefficient z γ p.1 • (w.appendActions p.1 p.2).eval H‖
  let M := 2 * maxGeneratorNorm H
  let r := M * m * ‖z‖
  let U := ‖γ • w.eval H‖
  have hb (n : ℕ) : ∑ p : Fin n → Fin m, f ⟨n, p⟩ ≤ U * r ^ n / n.factorial := by
    calc
      _ ≤ ∑ _ : Fin n → Fin m, ‖conjugationCoefficient z γ n‖ * (M ^ n * ‖w.eval H‖) := by
        apply sum_le_sum
        intro p _
        dsimp only [f]
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (norm_appendActions_eval_le H w p) (norm_nonneg _)
      _ = _ := by
        simp only [U, r, conjugationCoefficient, norm_div, norm_mul, norm_pow,
          Complex.norm_natCast, norm_smul, sum_const, card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_pow]
        ring
  have hs : HasSum (fun n : ℕ => U * r ^ n / n.factorial) (U * Real.exp r) := by
    simpa only [Real.exp_eq_exp_ℝ, mul_div_assoc] using (expSeries_div_hasSum_exp r).mul_left U
  have hsum : Summable (fun n : ℕ => ∑ p : Fin n → Fin m, f ⟨n, p⟩) :=
    hs.summable.of_nonneg_of_le (fun _ => sum_nonneg fun _ _ => norm_nonneg _) hb
  have hf : Summable f := (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr
    ⟨fun _ => Summable.of_finite, by simpa only [tsum_fintype] using hsum⟩
  refine ⟨hf, ?_⟩
  rw [hf.tsum_sigma' (fun _ => Summable.of_finite), hs.tsum_eq.symm]
  simp only [tsum_fintype]
  exact hsum.tsum_le_tsum hb hs.summable

/-- Exact conjugation transports an absolutely convergent word expansion. The new indices
choose an original term and a finite tuple of appended generators. -/
theorem hasSum_exp_conj_wordExpansion (H : Fin m → A) (z : ℂ)
    (w : β → CommutatorWord (Fin m)) (γ : β → ℂ) {X : A}
    (hX : HasSum (fun i => γ i • (w i).eval H) X)
    (habs : Summable (fun i => ‖γ i • (w i).eval H‖)) :
    HasSum (fun p : Σ _ : β, Σ n : ℕ, Fin n → Fin m =>
      conjugationCoefficient z (γ p.1) p.2.1 • ((w p.1).appendActions _ p.2.2).eval H)
      (exp (z • ∑ i, H i) * X * exp (-(z • ∑ i, H i))) := by
  let F (i : β) (p : Σ n : ℕ, Fin n → Fin m) :=
    conjugationCoefficient z (γ i) p.1 • ((w i).appendActions _ p.2).eval H
  let G := z • ∑ i, H i
  have hb (i : β) := summable_norm_exp_conj_word H z (γ i) (w i)
  have hfold (i : β) : HasSum (F i) (exp G * (γ i • (w i).eval H) * exp (-G)) :=
    (hasSum_exp_conj_word H z (γ i) (w i)).sigma_of_hasSum
      (fun _ => hasSum_fintype _) (hb i).1.of_norm
  have hfull : Summable (fun p : Σ _ : β, Σ n : ℕ, Fin n → Fin m => ‖F p.1 p.2‖) := by
    apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
    exact ⟨fun i => (hb i).1, (habs.mul_right _).of_nonneg_of_le
      (fun i => tsum_nonneg fun _ => norm_nonneg _) (fun i => (hb i).2)⟩
  exact ((hX.mul_left (exp G)).mul_right (exp (-G))).sigma_of_hasSum hfold hfull.of_norm

/-- The transported expansion has total weight at parameter one bounded by twice the
original total weight at parameter four. -/
theorem hasSum_growthWeight_exp_conj_wordExpansion (w : β → CommutatorWord (Fin m))
    (γ : β → ℂ) (z : ℂ) {K : ℝ} (hK : 0 ≤ K) (hz : 2 * Real.exp 1 * m * K * ‖z‖ ≤ 1 / 2)
    (hγ : Summable (fun i => ‖γ i‖ * (w i).growthWeight K 4)) :
    ∃ B, HasSum (fun p : Σ _ : β, Σ n : ℕ, Fin n → Fin m =>
      ‖conjugationCoefficient z (γ p.1) p.2.1‖ *
        ((w p.1).appendActions _ p.2.2).growthWeight K 1) B ∧
        B ≤ 2 * ∑' i, ‖γ i‖ * (w i).growthWeight K 4 := by
  let F (i : β) (p : Σ n : ℕ, Fin n → Fin m) :=
    ‖conjugationCoefficient z (γ i) p.1‖ * ((w i).appendActions _ p.2).growthWeight K 1
  have hF (i : β) (p : Σ n : ℕ, Fin n → Fin m) : 0 ≤ F i p := by
    dsimp [F, CommutatorWord.growthWeight]
    positivity
  have hb (i : β) := hasSum_growthWeight_exp_conj_word (w i) z (γ i) hK hz
  have hsum (i : β) : Summable (F i) :=
    (summable_sigma_of_nonneg (hF i)).mpr ⟨fun _ => Summable.of_finite, by
      obtain ⟨B, hB, _⟩ := hb i
      simpa only [tsum_fintype] using hB.summable⟩
  have hle (i : β) : (∑' p, F i p) ≤ 2 * (‖γ i‖ * (w i).growthWeight K 4) := by
    obtain ⟨B, hB, hle⟩ := hb i
    rw [(hsum i).tsum_sigma' (fun _ => Summable.of_finite)]
    simp only [tsum_fintype]
    exact hB.tsum_eq.trans_le hle
  have hsum' := (hγ.mul_left 2).of_nonneg_of_le
    (fun i => tsum_nonneg (hF i)) hle
  have hσ := (summable_sigma_of_nonneg (fun p : Σ i : β, Σ n : ℕ, Fin n → Fin m =>
    hF p.1 p.2)).mpr ⟨hsum, hsum'⟩
  refine ⟨_, hσ.hasSum, ?_⟩
  rw [hσ.tsum_sigma' hsum, ← hγ.tsum_mul_left]
  exact hsum'.tsum_le_tsum hle (hγ.mul_left 2)

end Exact

end

end TrotterError
