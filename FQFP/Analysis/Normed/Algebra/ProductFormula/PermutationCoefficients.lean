/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Basic
public import FQFP.RingTheory.PowerSeries.Noncommutative.PermutationAverage

/-!
# Coefficients of uniformly permuted product formulas

Each stage visits every label once. After forgetting word order, its contribution
depends only on its common weight. Relabeling invariance of the uniform average
then identifies the coefficient of every distinct-letter word, as in the
randomization lemma of Childs, Ostrander and Su (Quantum 3, 182, 2019).
-/

@[expose] public noncomputable section

open Finset
open FQFP FQFP.WordCoefficient

namespace TrotterError

namespace ProductFormulaData

variable {Υ Γ : ℕ}

/-- The homogeneous coefficient, retaining the ordered words in the generator labels. -/
def wordTerm (P : ProductFormulaData Υ Γ) (s : ℕ) : MonoidAlgebra ℝ (FreeMonoid (Fin Γ)) :=
  expTerm P.labeledFactors s

/-- Evaluating the labeled words recovers the coefficient used in the operator series. -/
lemma eval_wordTerm {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [NormedAlgebra ℚ B]
    [IsScalarTower ℚ ℝ B] (P : ProductFormulaData Υ Γ) (H : Fin Γ → B) (s : ℕ) :
    MonoidAlgebra.lift ℝ B (FreeMonoid (Fin Γ)) (FreeMonoid.lift H) (P.wordTerm s) =
      expListTerm ((evalIndexList Υ Γ).map (P.generator H)) s := by
  rw [wordTerm, eval_expTerm, labeledFactors, List.map_map]
  rfl

/-- Evaluating the uniform word average gives the average of the permuted operator coefficients. -/
lemma eval_permutationAverage_wordTerm {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [NormedAlgebra ℚ B] [IsScalarTower ℚ ℝ B]
    (P : ProductFormulaData Υ Γ) (H : Fin Γ → B) (s : ℕ) :
    MonoidAlgebra.lift ℝ B (FreeMonoid (Fin Γ)) (FreeMonoid.lift H)
        (permutationAverage (P.wordTerm s)) =
      (Γ.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin Γ),
        expListTerm ((evalIndexList Υ Γ).map (P.generator (H ∘ σ))) s := by
  simp only [permutationAverage, map_smul, map_sum, Fintype.card_perm, Fintype.card_fin,
    wordTerm, relabel_expTerm, eval_expTerm, labeledFactors, List.map_map]
  rfl

/-- Forgetting order gives the coefficient of the uniform sum with the total stage weight. -/
lemma forgetOrder_relabel_wordTerm (P : ProductFormulaData Υ Γ) (q : Fin Υ → ℝ)
    (hq : ∀ i, P.coeff i = q i.1) (σ : Equiv.Perm (Fin Γ)) (s : ℕ) :
    forgetOrder (relabel σ (P.wordTerm s)) = forgetOrder (uniformTerm (∑ i, q i) s) := by
  rw [wordTerm, relabel_expTerm, forgetOrder_expTerm, labeledFactors]
  simp only [List.map_map, Function.comp_def, hq]
  rw [sum_evalIndexList, Fintype.sum_prod_type]
  have hsum (i : Fin Υ) :
      (∑ j : Fin Γ, forgetOrder (letter (σ (P.perm i j)))) = ∑ j, forgetOrder (letter j) :=
    Equiv.sum_comp ((P.perm i).trans σ) (fun j => forgetOrder (letter j))
  simp_rw [← smul_sum, hsum]
  rw [← sum_smul, uniformTerm, map_smul, map_pow, map_sum, smul_pow, smul_smul]
  congr 1
  rw [div_eq_inv_mul]

/-- On every distinct-letter word, the average agrees with the ideal uniform coefficient. -/
lemma coeff_permutationAverage_wordTerm_of_nodup (P : ProductFormulaData Υ Γ) (q : Fin Υ → ℝ)
    (hq : ∀ i, P.coeff i = q i.1) (s : ℕ) (w : FreeMonoid (Fin Γ)) (hw : w.toList.Nodup) :
    (permutationAverage (P.wordTerm s)).coeff w = (uniformTerm (∑ i, q i) s).coeff w := by
  have h (σ : Equiv.Perm (Fin Γ)) := forgetOrder_relabel_wordTerm P q hq σ s
  have hid : forgetOrder (P.wordTerm s) = forgetOrder (uniformTerm (∑ i, q i) s) := by
    simpa [relabel, FreeMonoid.map_id, MonoidAlgebra.mapDomainAlgHom_id] using h (Equiv.refl _)
  have havg := forgetOrder_permutationAverage (P.wordTerm s) (fun σ => (h σ).trans hid.symm)
  exact coeff_eq_of_forgetOrder_eq _ _ (havg.trans hid)
    (fun σ => relabel_permutationAverage σ _) (fun σ => relabel_uniformTerm σ _ _) w hw

/-- In degree `s`, the uniform permutation average has factorial coefficients on distinct words. -/
theorem coeff_permutationAverage_wordTerm (P : ProductFormulaData Υ Γ) (q : Fin Υ → ℝ)
    (hq : ∀ i, P.coeff i = q i.1) {s : ℕ} (w : Fin s → Fin Γ) (hw : Function.Injective w) :
    (permutationAverage (P.wordTerm s)).coeff (FreeMonoid.ofList (List.ofFn w)) =
      (∑ i, q i) ^ s / s.factorial :=
  (P.coeff_permutationAverage_wordTerm_of_nodup q hq s _ (List.nodup_ofFn_ofInjective hw)).trans
    (coeff_uniformTerm _ _ _)

end ProductFormulaData

variable {Γ : ℕ}

private def HasStageWeightSum {Υ : ℕ} (P : ProductFormulaData Υ Γ) (c : ℝ) : Prop :=
  ∃ q : Fin Υ → ℝ, (∀ i, P.coeff i = q i.1) ∧ ∑ i, q i = c

private lemma HasStageWeightSum.scale {Υ : ℕ} {P : ProductFormulaData Υ Γ} {c : ℝ}
    (h : HasStageWeightSum P c) (a : ℝ) : HasStageWeightSum (P.scale a) (a * c) := by
  obtain ⟨q, hq, hc⟩ := h
  exact ⟨fun i => a * q i, fun i => congrArg (a * ·) (hq i), by rw [← mul_sum, hc]⟩

private lemma HasStageWeightSum.concat {Υ₁ Υ₂ : ℕ}
    {P : ProductFormulaData Υ₁ Γ} {Q : ProductFormulaData Υ₂ Γ} {a b : ℝ}
    (hP : HasStageWeightSum P a) (hQ : HasStageWeightSum Q b) :
    HasStageWeightSum (P.concat Q) (a + b) := by
  obtain ⟨p, hp, ha⟩ := hP
  obtain ⟨q, hq, hb⟩ := hQ
  refine ⟨Fin.addCases q p, ?_, ?_⟩
  · rintro ⟨i, j⟩
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp [hq]
    · simp [hp]
  · rw [Fin.sum_univ_add]
    simp [ha, hb, add_comm]

private lemma HasStageWeightSum.castStages {Υ Υ' : ℕ} {P : ProductFormulaData Υ Γ} {c : ℝ}
    (h : HasStageWeightSum P c) (e : Υ = Υ') :
    HasStageWeightSum (P.castStages e) c := by
  subst Υ'
  exact h

/-- Every Suzuki stage has a common row weight, and the sum of those weights is one. -/
lemma suzukiData_stageWeights (k : ℕ+) (Γ : ℕ) :
    ∃ q : Fin (suzukiStages k) → ℝ, (∀ i, (suzukiData k Γ).coeff i = q i.1) ∧
      ∑ i, q i = 1 := by
  change HasStageWeightSum (suzukiData k Γ) 1
  induction k with
  | one =>
    refine ⟨fun _ => 1 / 2, fun _ => rfl, ?_⟩
    change (∑ _ : Fin 2, (1 / 2 : ℝ)) = 1
    norm_num
  | succ k ih =>
    rw [suzukiData_add_one, ProductFormulaData.suzukiStep]
    let a := suzukiU ((k : ℕ) + 1)
    have hA := ih.scale a
    have hB := ih.scale (1 - 4 * a)
    have h := (hA.concat (hA.concat (hB.concat (hA.concat hA)))).castStages (suzukiStages_five k)
    convert h using 1
    ring

/-- The distinct-letter coefficient of a uniformly permuted Suzuki formula equals the ideal one. -/
lemma coeff_permutationAverage_suzukiData_of_nodup (k : ℕ+) (s : ℕ)
    (w : FreeMonoid (Fin Γ)) (hw : w.toList.Nodup) :
    (permutationAverage ((suzukiData k Γ).wordTerm s)).coeff w = (uniformTerm 1 s).coeff w := by
  obtain ⟨q, hq, hsum⟩ := suzukiData_stageWeights k Γ
  rw [ProductFormulaData.coeff_permutationAverage_wordTerm_of_nodup _ q hq s w hw, hsum]

/-- The degree-`s` coefficient of a distinct-letter word in the Suzuki average is `1 / s!`. -/
theorem coeff_permutationAverage_suzukiData (k : ℕ+) {s : ℕ}
    (w : Fin s → Fin Γ) (hw : Function.Injective w) :
    (permutationAverage ((suzukiData k Γ).wordTerm s)).coeff (FreeMonoid.ofList (List.ofFn w)) =
      (s.factorial : ℝ)⁻¹ := by
  rw [coeff_permutationAverage_suzukiData_of_nodup k s (FreeMonoid.ofList (List.ofFn w))
    (List.nodup_ofFn_ofInjective hw),
    coeff_uniformTerm, one_pow, one_div]

end TrotterError
