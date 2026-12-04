/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.PermutationCoefficients
public import FQFP.Algebra.Word.Collisions
public import Mathlib.Analysis.Normed.Algebra.Basic

/-!
# Norm bounds for repeated words in permutation averages

The majorant replaces each stage weight by one before evaluating any of the
repeated words. Its mass is computed in the commutative monoid algebra, since
repeated labels are detectable from the multiplicities alone.
-/

@[expose] public noncomputable section

open Finset

namespace FQFP.WordCoefficient

variable {α B : Type*}

open scoped Classical in
/-- Evaluate only the words in which at least one label occurs more than once. -/
def repeatedEval [Ring B] [Algebra ℝ B] (H : α → B) :
    MonoidAlgebra ℝ (FreeMonoid α) →ₗ[ℝ] B :=
  (Finsupp.linearCombination ℝ fun w : FreeMonoid α =>
    if w.toList.Nodup then 0 else (w.toList.map H).prod).comp
      (MonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

/-- A word coefficient supported on repeated words is evaluated by the repeated part alone. -/
lemma eval_eq_repeatedEval_of_nodup_coeff_eq_zero [Ring B] [Algebra ℝ B] (H : α → B)
    (p : MonoidAlgebra ℝ (FreeMonoid α)) (hp : ∀ w, w.toList.Nodup → p.coeff w = 0) :
    MonoidAlgebra.lift ℝ B (FreeMonoid α) (FreeMonoid.lift H) p = repeatedEval H p := by
  classical
  rw [MonoidAlgebra.lift_apply]
  change p.coeff.sum (fun w c => c • (FreeMonoid.lift H w)) =
    p.coeff.sum (fun w c => c • (if w.toList.Nodup then 0 else (w.toList.map H).prod))
  apply sum_congr rfl
  intro w hw
  have hn : ¬w.toList.Nodup := fun h => (Finsupp.mem_support_iff.mp hw) (hp w h)
  dsimp only
  rw [ite_eq_right hn, FreeMonoid.lift_apply]

open scoped Classical in
private def repeatedMass (b : ℝ) :
    MonoidAlgebra ℝ (Multiplicative (Multiset α)) →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ fun m : Multiplicative (Multiset α) =>
    if m.toAdd.Nodup then 0 else b ^ m.toAdd.card).comp
      (MonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

open scoped Classical in
private lemma repeatedMass_forgetOrder (b : ℝ) (p : MonoidAlgebra ℝ (FreeMonoid α)) :
    repeatedMass b (forgetOrder p) =
      p.coeff.sum fun w r => r * (if w.toList.Nodup then 0 else b ^ w.toList.length) := by
  classical
  change ((p.coeff.mapDomain multiplicities).sum fun m r =>
    r * (if m.toAdd.Nodup then 0 else b ^ m.toAdd.card)) = _
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul ..)]
  change p.coeff.sum (fun w r => r * (if (w.toList : Multiset α).Nodup then 0
    else b ^ (w.toList : Multiset α).card)) = _
  simp only [Multiset.coe_nodup, Multiset.coe_card]

variable [NormedRing B] [NormOneClass B] [NormedAlgebra ℝ B]

omit [NormedAlgebra ℝ B] in
private lemma norm_word_le (H : α → B) {b : ℝ} (hH : ∀ a, ‖H a‖ ≤ b)
    (l : List α) : ‖(l.map H).prod‖ ≤ b ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact norm_mul_le_of_le (hH a) ih

private lemma norm_repeatedEval_le (H : α → B) {b : ℝ} (hb : 0 ≤ b) (hH : ∀ a, ‖H a‖ ≤ b)
    (p q : MonoidAlgebra ℝ (FreeMonoid α)) (hq : ∀ w, |p.coeff w| ≤ q.coeff w) :
    ‖repeatedEval H p‖ ≤ repeatedMass b (forgetOrder q) := by
  classical
  have hsub : p.coeff.support ⊆ q.coeff.support := by
    intro w hw
    exact Finsupp.mem_support_iff.mpr
      (lt_of_lt_of_le (abs_pos.mpr (Finsupp.mem_support_iff.mp hw)) (hq w)).ne'
  rw [repeatedMass_forgetOrder]
  change ‖∑ w ∈ p.coeff.support,
    p.coeff w • (if w.toList.Nodup then 0 else (w.toList.map H).prod)‖ ≤ _
  refine (norm_sum_le _ _).trans ((sum_le_sum fun w _ => ?_).trans
    (sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => ?_))
  · by_cases hw : w.toList.Nodup
    · simp [hw]
    · simp only [ite_eq_right hw, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hq w) (norm_word_le H hH _) (norm_nonneg _)
        ((abs_nonneg _).trans (hq w))
  · exact mul_nonneg ((abs_nonneg _).trans (hq w))
      (by split_ifs <;> positivity)

variable [Fintype α]

private lemma repeatedMass_uniformTerm (b q : ℝ) (s : ℕ) :
    repeatedMass b (forgetOrder (uniformTerm (α := α) q s)) =
      (q * b) ^ s / s.factorial * (repeatedWords α s).card := by
  classical
  rw [uniformTerm_eq_sum, map_sum, map_sum]
  have hsingle (w : Fin s → α) :
      repeatedMass b (forgetOrder (MonoidAlgebra.single (FreeMonoid.ofList (List.ofFn w))
        (q ^ s / s.factorial))) =
        if ¬Function.Injective w then (q ^ s / s.factorial) * b ^ s else 0 := by
    rw [repeatedMass_forgetOrder, MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
    · simp [List.nodup_ofFn, mul_ite]
    · exact zero_mul _
  simp_rw [hsingle]
  rw [← sum_filter]
  simp only [repeatedWords, sum_const, nsmul_eq_mul, mul_pow]
  ring

/-- The repeated part of a word coefficient is bounded by the mass of its commutative majorant. -/
lemma norm_repeatedEval_le_of_forgetOrder_eq (H : α → B) {b : ℝ} (hb : 0 ≤ b)
    (hH : ∀ a, ‖H a‖ ≤ b) (p Q : MonoidAlgebra ℝ (FreeMonoid α))
    (hQ : ∀ w, |p.coeff w| ≤ Q.coeff w) (q : ℝ) (s : ℕ)
    (h : forgetOrder Q = forgetOrder (uniformTerm q s)) :
    ‖repeatedEval H p‖ ≤ (q * b) ^ s / s.factorial * (repeatedWords α s).card := by
  calc
    _ ≤ repeatedMass b (forgetOrder Q) := norm_repeatedEval_le H hb hH p Q hQ
    _ = _ := by rw [h, repeatedMass_uniformTerm]

/-- The repeated part of the ideal exponential coefficient, including every multiplicity profile. -/
theorem norm_repeatedEval_uniformTerm_le (H : α → B) {b : ℝ} (hb : 0 ≤ b)
    (hH : ∀ a, ‖H a‖ ≤ b) (s : ℕ) :
    ‖repeatedEval H (uniformTerm 1 s)‖ ≤
      b ^ s / s.factorial * (Fintype.card α ^ s - (Fintype.card α).descFactorial s : ℕ) := by
  classical
  have h (w : FreeMonoid α) : 0 ≤ (uniformTerm (α := α) 1 s).coeff w := by
    rw [uniformTerm_eq_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply sum_nonneg
    intro i _
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> positivity
  simpa only [one_mul, card_repeatedWords] using norm_repeatedEval_le_of_forgetOrder_eq H hb hH _ _
    (fun w => (abs_of_nonneg (h w)).le) 1 s rfl

end FQFP.WordCoefficient

namespace TrotterError.ProductFormulaData

open FQFP FQFP.WordCoefficient

variable {Υ Γ : ℕ} {B : Type*} [NormedRing B] [NormOneClass B] [NormedAlgebra ℝ B]

/-- Repeated labels contribute the falling-factorial deficit to the operator-norm bound. -/
theorem norm_repeatedEval_permutationAverage_wordTerm_le
    (P : ProductFormulaData Υ Γ) (hP : P.CoeffAbsLeOne) (H : Fin Γ → B) {b : ℝ}
    (hb : 0 ≤ b) (hH : ∀ j, ‖H j‖ ≤ b) (s : ℕ) :
    ‖repeatedEval H (permutationAverage (P.wordTerm s))‖ ≤
      ((Υ : ℝ) * b) ^ s / s.factorial * (Γ ^ s - Γ.descFactorial s : ℕ) := by
  classical
  let unitWeights : ProductFormulaData Υ Γ := ⟨fun _ => 1, P.perm⟩
  have hσ (σ : Equiv.Perm (Fin Γ)) :
      ‖repeatedEval H (relabel σ (P.wordTerm s))‖ ≤
        ((Υ : ℝ) * b) ^ s / s.factorial * (Γ ^ s - Γ.descFactorial s : ℕ) := by
    have hmajorant (w : FreeMonoid (Fin Γ)) :
        |(relabel σ (P.wordTerm s)).coeff w| ≤ (relabel σ (unitWeights.wordTerm s)).coeff w := by
      let l := (evalIndexList Υ Γ).map fun i => (σ (P.perm i.1 i.2), P.coeff i)
      have hl (a : Fin Γ × ℝ) (ha : a ∈ l) : |a.2| ≤ 1 := by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
        exact hP i
      simpa only [wordTerm, relabel_expTerm, labeledFactors, l, List.map_map, Function.comp_def,
        unitWeights] using abs_coeff_expTerm_le l hl s w
    have hcomm := unitWeights.forgetOrder_relabel_wordTerm (fun _ => 1) (fun _ => rfl) σ s
    simpa [card_repeatedWords] using
      norm_repeatedEval_le_of_forgetOrder_eq H hb hH _ _ hmajorant _ s hcomm
  let c := ((Υ : ℝ) * b) ^ s / s.factorial * (Γ ^ s - Γ.descFactorial s : ℕ)
  have hc : 0 < (Fintype.card (Equiv.Perm (Fin Γ)) : ℝ) := by
    rw [Fintype.card_perm]
    positivity
  rw [permutationAverage, map_smul, map_sum, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hc.le)]
  calc
    _ ≤ (Fintype.card (Equiv.Perm (Fin Γ)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin Γ), c :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun σ _ => hσ σ))
        (inv_nonneg.mpr hc.le)
    _ = c := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

end TrotterError.ProductFormulaData
