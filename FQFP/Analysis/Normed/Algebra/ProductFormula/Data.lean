/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.BigOperators.Group.List.Fin
public import FQFP.Analysis.Normed.Algebra.ExponentialList
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Product-formula data and evaluation order

A product formula in §2.3 of arXiv:1912.08854 specifies one coefficient per factor
and a permutation of the summands at each stage. Following §2.1, increasing indices
run from right to left. Evaluation takes the ordered product of the exponentials. The paper's
convention and coefficient bound are recorded in `artifacts/trotter/refs/TrotterError/prelim.tex`.

## Main definitions

* `TrotterError.ProductFormulaData` records the coefficients and stage permutations.
* `TrotterError.ProductFormulaData.eval` evaluates the formula in its specified order.
* `TrotterError.ProductFormulaData.IsOrderOf` states its approximation order at time zero.

## Main results

* `TrotterError.ProductFormulaData.scale_eval` identifies coefficient scaling with time scaling.
* `TrotterError.ProductFormulaData.concat_eval` evaluates concatenation as an ordered product.
* `TrotterError.eval_eq_prod_orderedGenerators` expresses evaluation in flattened index order.
-/

@[expose] public section

namespace TrotterError

open NormedSpace Finset
open TrotterError.List
open scoped Topology

variable {Υ Γ : ℕ}
variable {𝔸 : Type*} [NormedRing 𝔸]

/-- The order of the summands in each stage, independently of their weights. -/
abbrev StageOrder (Υ Γ : ℕ) := Fin Υ → Equiv.Perm (Fin Γ)

/-- The data of a general product formula `𝒮(t) = ∏_{υ=1}^{Υ} ∏_{γ=1}^{Γ}
e^{t a_{(υ,γ)} H_{π_υ(γ)}}` (`eq:pf`): `Υ` stages, `Γ` summands, real coefficients
`a_{(υ,γ)}` and per-stage permutations
`π_υ`. -/
structure ProductFormulaData (Υ Γ : ℕ) where
  /-- Real coefficients `a_{(υ,γ)}`. -/
  coeff : Fin Υ × Fin Γ → ℝ
  /-- Permutation `π_υ` of the summands within stage `υ`. -/
  perm : StageOrder Υ Γ

namespace ProductFormulaData

variable (P : ProductFormulaData Υ Γ)

/-- The coefficient hypothesis used in error estimates for the staged formula. -/
def CoeffAbsLeOne : Prop := ∀ i, |P.coeff i| ≤ 1

/-- The flattened list of factor indices `(υ, γ)`, in `eval`'s product order: the outer `Υ`-layer
runs right-to-left and, within each stage, the inner `Γ`-layer runs right-to-left. -/
def evalIndexList (Υ Γ : ℕ) : List (Fin Υ × Fin Γ) :=
  List.product (List.finRange Υ).reverse (List.finRange Γ).reverse

/-- Generator labels and weights in the actual multiplication order of a staged formula. -/
def labeledFactors (P : ProductFormulaData Υ Γ) : List (Fin Γ × ℝ) :=
  (evalIndexList Υ Γ).map fun i => (P.perm i.1 i.2, P.coeff i)

/-- The `(υ,γ)`-th generator `a_{(υ,γ)} H_{π_υ(γ)}`: the coefficient-scaled, permuted summand. -/
noncomputable def generator {Υ Γ : ℕ} (P : ProductFormulaData Υ Γ)
    {𝔸 : Type*} [NormedRing 𝔸]
    [NormedSpace ℝ 𝔸] (H : Fin Γ → 𝔸) (i : Fin Υ × Fin Γ) : 𝔸 :=
  P.coeff i • H (P.perm i.1 i.2)

/-- The norm of the `(υ,γ)`-th generator `a_{(υ,γ)} H_{π_υ(γ)}` is bounded by the norm of the
permuted summand `H_{π_υ(γ)}` (the coefficient has `|a| ≤ 1`). -/
lemma norm_generator_le [NormedSpace ℝ 𝔸] (hP : P.CoeffAbsLeOne)
    (H : Fin Γ → 𝔸) (i : Fin Υ × Fin Γ) :
    ‖P.generator H i‖ ≤ ‖H (P.perm i.1 i.2)‖ := by
  unfold ProductFormulaData.generator
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hP i)

/-- The weighted generators in the multiplication order of `eval`. -/
noncomputable def generatorList (P : ProductFormulaData Υ Γ) [NormedSpace ℝ 𝔸]
    (H : Fin Γ → 𝔸) : List 𝔸 :=
  FQFP.weightedGenerators H P.labeledFactors

/-- Substitution in the labeled list agrees with mapping the staged generator. -/
theorem generatorList_eq_map [NormedSpace ℝ 𝔸] (H : Fin Γ → 𝔸) :
    P.generatorList H = (evalIndexList Υ Γ).map (P.generator H) := by
  rw [generatorList, FQFP.weightedGenerators, labeledFactors, List.map_map]
  rfl

/-- The `(υ, γ)`-th factor `e^{t a_{(υ,γ)} H_{π_υ(γ)}}` of the product formula. -/
noncomputable def evalFactor {Υ Γ : ℕ} (P : ProductFormulaData Υ Γ)
    {𝔸 : Type*} [NormedRing 𝔸]
    [NormedSpace ℝ 𝔸]
    (H : Fin Γ → 𝔸) (i : Fin Υ × Fin Γ) (t : ℝ) : 𝔸 :=
  exp (t • P.generator H i)

/-- The product formula `𝒮(t)` evaluated on summands `H` at time `t`. The product
is taken in the paper's right-to-left order `∏_{γ=1}^{Γ} A_γ = A_Γ ⋯ A_1`. -/
noncomputable def eval {Υ Γ : ℕ} (P : ProductFormulaData Υ Γ)
    {𝔸 : Type*} [NormedRing 𝔸]
    [NormedSpace ℝ 𝔸] (H : Fin Γ → 𝔸) (t : ℝ) : 𝔸 :=
  ((evalIndexList Υ Γ).map (fun i => P.evalFactor H i t)).prod

/-- The staged formula evaluates by its flattened list of weighted generators. -/
theorem eval_eq_expListProduct [NormedSpace ℝ 𝔸] (H : Fin Γ → 𝔸) (t : ℝ) :
    P.eval H t = FQFP.expListProduct ((evalIndexList Υ Γ).map (P.generator H)) t := by
  rw [eval, FQFP.expListProduct, List.map_map]
  rfl

/-- The staged formula evaluates by substituting its weighted generator list. -/
theorem eval_eq_expListProduct_generatorList [NormedSpace ℝ 𝔸] (H : Fin Γ → 𝔸) (t : ℝ) :
    P.eval H t = FQFP.expListProduct (P.generatorList H) t := by
  rw [generatorList_eq_map, eval_eq_expListProduct]

/-- The product formula at time `0` is the identity: `𝒮(0) = I`. -/
@[simp]
theorem eval_zero [NormedSpace ℝ 𝔸] (H : Fin Γ → 𝔸) : P.eval H 0 = 1 := by simp [eval, evalFactor]

/-- The product over the flattened index list equals the nested product in `eval`'s order. -/
lemma evalIndexList_map_prod {M : Type*} [Monoid M]
    (g : Fin Υ × Fin Γ → M) : ((evalIndexList Υ Γ).map g).prod =
      (((List.finRange Υ).reverse).map (fun υ =>
        (((List.finRange Γ).reverse).map (fun γ => g (υ, γ))).prod)).prod := by
  unfold evalIndexList List.product
  rw [List.flatMap_def, List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
  congr; funext a
  simp only [Function.comp_apply, List.map_map]
  rfl

/-- Summing a per-summand observable over all permuted stages repeats its sum `Υ` times. -/
lemma sum_perm {M : Type*} [AddCommMonoid M] (f : Fin Γ → M) :
    (∑ i : Fin Υ × Fin Γ, f (P.perm i.1 i.2)) = Υ • ∑ γ, f γ := by
  rw [← Finset.univ_product_univ, Finset.sum_product,
    Finset.sum_congr rfl (fun υ _ => Equiv.sum_comp (P.perm υ) f)]
  simp

/-! ### Operations on product-formula data -/

/-- Scale every coefficient, without changing the order of factors. -/
@[reducible] def scale {Υ Γ : ℕ} (P : ProductFormulaData Υ Γ) (c : ℝ) :
    ProductFormulaData Υ Γ where
  coeff := fun i => c * P.coeff i
  perm := P.perm

/-- Scaling by a scalar of absolute value at most one preserves the coefficient bound. -/
theorem CoeffAbsLeOne.scale {P : ProductFormulaData Υ Γ} (hP : P.CoeffAbsLeOne)
    {c : ℝ} (hc : |c| ≤ 1) : (P.scale c).CoeffAbsLeOne := fun i => by
  change |c * P.coeff i| ≤ 1
  rw [abs_mul]
  simpa using mul_le_mul hc (hP i) (abs_nonneg (P.coeff i)) zero_le_one

/-- Scaling a schedule scales each generator of its ordered list. -/
lemma scale_generatorList (c : ℝ) [NormedSpace ℝ 𝔸] (H : Fin Γ → 𝔸) :
    (P.scale c).generatorList H = (P.generatorList H).map (c • ·) := by
  simp only [generatorList_eq_map, List.map_map]
  apply congrArg (fun f => (evalIndexList Υ Γ).map f)
  funext i
  exact mul_smul c (P.coeff i) (H (P.perm i.1 i.2))

/-- Scaling all coefficients by `c` is evaluation at time `c * t`. -/
lemma scale_eval (c : ℝ) [NormedSpace ℝ 𝔸] (H : Fin Γ → 𝔸) (t : ℝ) :
    (scale P c).eval H t = P.eval H (c * t) := by
  simp only [eval_eq_expListProduct_generatorList]
  rw [scale_generatorList, FQFP.expListProduct_map_smul]

/-- Concatenate `P` (outer/left) and `Q` (inner/right) into one product formula. -/
@[reducible] def concat {Υ₁ Υ₂ Γ : ℕ} (P : ProductFormulaData Υ₁ Γ)
    (Q : ProductFormulaData Υ₂ Γ) : ProductFormulaData (Υ₂ + Υ₁) Γ where
  coeff := fun i =>
    if h : (i.1 : ℕ) < Υ₂ then
      Q.coeff (⟨i.1.val, h⟩, i.2)
    else
      P.coeff (⟨i.1.val - Υ₂, by
        have hle : Υ₂ ≤ i.1.val := Nat.le_of_not_gt h
        have hlt : i.1.val < Υ₂ + Υ₁ := i.1.isLt
        lia⟩, i.2)
  perm := fun υ =>
    if h : (υ : ℕ) < Υ₂ then
      Q.perm ⟨υ.val, h⟩
    else
      P.perm ⟨υ.val - Υ₂, by
        have hle : Υ₂ ≤ υ.val := Nat.le_of_not_gt h
        have hlt : υ.val < Υ₂ + Υ₁ := υ.isLt
        lia⟩

/-- Concatenation preserves the coefficient bound of its two parts. -/
theorem CoeffAbsLeOne.concat {Υ₁ Υ₂ : ℕ} {P : ProductFormulaData Υ₁ Γ}
    {Q : ProductFormulaData Υ₂ Γ} (hP : P.CoeffAbsLeOne) (hQ : Q.CoeffAbsLeOne) :
    (P.concat Q).CoeffAbsLeOne := fun i => by
    dsimp only [concat]
    by_cases h : (i.1 : ℕ) < Υ₂
    · rw [dite_eq_left h]
      exact hQ (⟨i.1.val, h⟩, i.2)
    · have hle : Υ₂ ≤ i.1.val := Nat.le_of_not_gt h
      have hlt : i.1.val - Υ₂ < Υ₁ := by
        have hlt' : i.1.val < Υ₂ + Υ₁ := i.1.isLt
        lia
      rw [dite_eq_right h]
      exact hP (⟨i.1.val - Υ₂, hlt⟩, i.2)

/-- For a `Q`-stage, the `concat` generator is the `Q` generator. -/
private lemma concat_generator_castAdd {Υ₁ Υ₂ : ℕ} (P : ProductFormulaData Υ₁ Γ)
    (Q : ProductFormulaData Υ₂ Γ) [NormedSpace ℝ 𝔸]
    (H : Fin Γ → 𝔸) (i : Fin Υ₂ × Fin Γ) :
    (concat P Q).generator H (Fin.castAdd Υ₁ i.1, i.2) = Q.generator H i := by
  simp [ProductFormulaData.generator, Fin.castAdd]

/-- For a `P`-stage, the `concat` generator is the `P` generator. -/
private lemma concat_generator_natAdd {Υ₁ Υ₂ : ℕ} (P : ProductFormulaData Υ₁ Γ)
    (Q : ProductFormulaData Υ₂ Γ) [NormedSpace ℝ 𝔸]
    (H : Fin Γ → 𝔸) (υ : Fin Υ₁) (γ : Fin Γ) :
    (concat P Q).generator H (Fin.natAdd Υ₂ υ, γ) = P.generator H (υ, γ) := by
  simp [ProductFormulaData.generator, Fin.natAdd]

private lemma evalIndexList_map {B : Type*} (g : Fin Υ × Fin Γ → B) :
    (evalIndexList Υ Γ).map g = (List.finRange Υ).reverse.flatMap fun i =>
      (List.finRange Γ).reverse.map fun j => g (i, j) := by
  simp [evalIndexList, List.product, List.map_flatMap, List.map_map, Function.comp_def]

/-- A concatenated formula's generator list is the append of the two ordered lists. -/
lemma concat_generatorList {Υ₁ Υ₂ : ℕ} (P : ProductFormulaData Υ₁ Γ)
    (Q : ProductFormulaData Υ₂ Γ) [NormedSpace ℝ 𝔸] (H : Fin Γ → 𝔸) :
    (P.concat Q).generatorList H = P.generatorList H ++ Q.generatorList H := by
  simp only [generatorList_eq_map, evalIndexList_map]
  rw [finRange_reverse_add (n := Υ₂) (m := Υ₁), List.flatMap_append]
  simp only [List.flatMap_map]
  congr 1
  · apply congrArg (fun f => (List.finRange Υ₁).reverse.flatMap f)
    funext υ
    simp only [concat_generator_natAdd]
  · apply congrArg (fun f => (List.finRange Υ₂).reverse.flatMap f)
    funext υ
    apply congrArg (fun f => (List.finRange Γ).reverse.map f)
    funext γ
    exact concat_generator_castAdd P Q H (υ, γ)

/-- `concat P Q` evaluates as `P.eval` times `Q.eval`. -/
lemma concat_eval {Υ₁ Υ₂ : ℕ} (P : ProductFormulaData Υ₁ Γ) (Q : ProductFormulaData Υ₂ Γ)
    [NormedSpace ℝ 𝔸] (H : Fin Γ → 𝔸) (t : ℝ) :
    (concat P Q).eval H t = P.eval H t * Q.eval H t := by
  simp only [eval_eq_expListProduct_generatorList]
  simp [concat_generatorList, FQFP.expListProduct]

/-- Transport a product formula along a proof that the stage counts agree (the summand count
`Γ` is unchanged). This is the internal coercion that lets a recursion whose stage count has a
closed form (e.g. `5 · s`) compose with `concat`, which unfolds to a `+`-sum. -/
@[reducible] def castStages {n m Γ : ℕ} (h : n = m) (P : ProductFormulaData n Γ) :
    ProductFormulaData m Γ where
  coeff := fun i => P.coeff (Fin.cast h.symm i.1, i.2)
  perm := fun υ => P.perm (Fin.cast h.symm υ)

/-- Reindexing the number of stages preserves the coefficient bound. -/
theorem CoeffAbsLeOne.castStages {n m : ℕ} {P : ProductFormulaData n Γ}
    (hP : P.CoeffAbsLeOne) (h : n = m) : (P.castStages h).CoeffAbsLeOne :=
  fun i => hP (Fin.cast h.symm i.1, i.2)

/-- Transporting a stage count preserves the ordered list of generators. -/
@[simp] lemma castStages_generatorList {n m : ℕ} (h : n = m) (P : ProductFormulaData n Γ)
    [NormedSpace ℝ 𝔸] (H : Fin Γ → 𝔸) :
    (P.castStages h).generatorList H = P.generatorList H := by
  subst h
  rfl

/-- Transporting along a stage-count equality does not change evaluation. -/
@[simp] lemma castStages_eval {n m : ℕ} (h : n = m) (P : ProductFormulaData n Γ)
    [NormedSpace ℝ 𝔸] (H : Fin Γ → 𝔸) (t : ℝ) :
    (castStages h P).eval H t = P.eval H t := by
  subst h
  rfl

end ProductFormulaData

open ProductFormulaData

variable (P : ProductFormulaData Υ Γ)

/-! ### The ordered summands and generators -/

/-- Read a family of summands in stage-major order. -/
def StageOrder.summands (perm : StageOrder Υ Γ) {A : Type*} (H : Fin Γ → A)
    (i : Fin (Υ * Γ)) : A := H (perm i.divNat i.modNat)

/-- Stage permutations in multiplication order, reversing both levels of enumeration. -/
def StageOrder.inEvalOrder (perm : StageOrder Υ Γ) : StageOrder Υ Γ :=
  fun i => Fin.revPerm.trans (perm (Fin.revPerm i))

/-- The permuted summands in canonical stage-major order: index `i = υ * Γ + γ`
carries `H_{π_υ(γ)}`. Use `orderedSummandsEval` for the reversed order of `evalIndexList`.
Here `i.divNat` is the stage and `i.modNat` is the summand index within that stage. -/
noncomputable def orderedSummands {Υ Γ : ℕ} (P : ProductFormulaData Υ Γ)
    {𝔸 : Type*} (H : Fin Γ → 𝔸) :
    Fin (Υ * Γ) → 𝔸 :=
  StageOrder.summands P.perm H

/-- The generators of the product formula in `evalIndexList` order (each carrying its coefficient
`a_{(υ,γ)}`). -/
noncomputable def orderedGenerators {Υ Γ : ℕ} (P : ProductFormulaData Υ Γ)
    {𝔸 : Type*} [NormedRing 𝔸]
    [NormedSpace ℝ 𝔸] (H : Fin Γ → 𝔸) : Fin (evalIndexList Υ Γ).length → 𝔸 :=
  fun k => P.generator H ((evalIndexList Υ Γ).get k)

/-- The generators strictly after `i` in `evalIndexList` order (each carrying its coefficient). -/
noncomputable def suffixGenerators {Υ Γ : ℕ} (P : ProductFormulaData Υ Γ)
    {𝔸 : Type*} [NormedRing 𝔸]
    [NormedSpace ℝ 𝔸] (H : Fin Γ → 𝔸) (i : Fin Υ × Fin Γ) :
    Fin ((evalIndexList Υ Γ).drop ((evalIndexList Υ Γ).idxOf i + 1)).length → 𝔸 :=
  fun k => P.generator H (((evalIndexList Υ Γ).drop ((evalIndexList Υ Γ).idxOf i + 1)).get k)

/-- `evalIndexList` is the reversed canonical enumeration. -/
lemma evalIndexList_eq_ofFn :
    evalIndexList Υ Γ = List.ofFn (fun k : Fin (Υ * Γ) =>
      (Fin.revPerm k.divNat, Fin.revPerm k.modNat)) := by
  unfold ProductFormulaData.evalIndexList
  rw [List.finRange_reverse, List.finRange_reverse, List.finRange, List.finRange,
    List.map_ofFn, List.map_ofFn, product_ofFn]
  rfl

/-- Reindex the permutations so that coefficient-free summands match `evalIndexList` order.
Coefficients are unchanged; this is not a reversal of the full weighted product formula. -/
def reverseStages {Υ Γ : ℕ} (P : ProductFormulaData Υ Γ) : ProductFormulaData Υ Γ where
  coeff := P.coeff
  perm := StageOrder.inEvalOrder P.perm

/-- Reversing the stage permutations preserves the bound on the unchanged coefficients. -/
theorem ProductFormulaData.CoeffAbsLeOne.reverseStages {P : ProductFormulaData Υ Γ}
    (hP : P.CoeffAbsLeOne) : (reverseStages P).CoeffAbsLeOne :=
  hP

/-- The summands (coefficient dropped) in `evalIndexList` order, canonically indexed. -/
noncomputable def orderedSummandsEval {Υ Γ : ℕ} (P : ProductFormulaData Υ Γ)
    {𝔸 : Type*} (H : Fin Γ → 𝔸) :
    Fin (Υ * Γ) → 𝔸 :=
  StageOrder.summands (StageOrder.inEvalOrder P.perm) H

/-- `orderedSummands (reverseStages P) H = orderedSummandsEval P H`. -/
lemma orderedSummands_reverseStages {𝔸 : Type*} (H : Fin Γ → 𝔸) :
    orderedSummands (reverseStages P) H = orderedSummandsEval P H := rfl

/-- The coefficient-free generators in `evalIndexList` order (each `H_{π_υ(γ)}` without its
coefficient `a_{(υ,γ)}`). -/
noncomputable def fullGenerators {Υ Γ : ℕ} (P : ProductFormulaData Υ Γ)
    {𝔸 : Type*} (H : Fin Γ → 𝔸) :
    Fin (evalIndexList Υ Γ).length → 𝔸 :=
  fun k => H (P.perm ((evalIndexList Υ Γ).get k).1 ((evalIndexList Υ Γ).get k).2)

/-- Erasing the weights gives the list of summands in multiplication order. -/
theorem ofFn_fullGenerators {A : Type*} (H : Fin Γ → A) :
    List.ofFn (fullGenerators P H) = P.labeledFactors.map (fun x => H x.1) := by
  rw [ProductFormulaData.labeledFactors, List.map_map]
  exact List.ofFn_getElem_eq_map (evalIndexList Υ Γ) (fun i => H (P.perm i.1 i.2))

/-- The numerical index visits the same labels in multiplication order. -/
theorem ofFn_orderedSummandsEval {A : Type*} (H : Fin Γ → A) :
    List.ofFn (orderedSummandsEval P H) = P.labeledFactors.map (fun x => H x.1) := by
  simp only [ProductFormulaData.labeledFactors, evalIndexList_eq_ofFn, List.map_ofFn]
  rfl

/-- `evalIndexList` has length `Υ * Γ`. -/
lemma evalIndexList_length : (evalIndexList Υ Γ).length = Υ * Γ := by
  rw [evalIndexList_eq_ofFn]
  simp

/-- The `fullGenerators` are a `Fin.cast` reindexing of `orderedSummandsEval`. -/
lemma fullGenerators_eq_orderedSummandsEval {𝔸 : Type*} (H : Fin Γ → 𝔸) :
    (fun i : Fin (Υ * Γ) => fullGenerators P H (Fin.cast (evalIndexList_length).symm i)) =
      orderedSummandsEval P H := by
  funext i
  simp [fullGenerators, orderedSummandsEval, StageOrder.summands, StageOrder.inEvalOrder,
    evalIndexList_eq_ofFn]

/-- `evalIndexList` has no duplicates. -/
lemma evalIndexList_nodup : (evalIndexList Υ Γ).Nodup :=
  (List.nodup_reverse.mpr (List.nodup_finRange Υ)).product
    (List.nodup_reverse.mpr (List.nodup_finRange Γ))

/-- Every factor index occurs in `evalIndexList`. -/
lemma evalIndexList_mem (i : Fin Υ × Fin Γ) : i ∈ evalIndexList Υ Γ := by
  rcases i with ⟨a, b⟩
  simp [ProductFormulaData.evalIndexList]

/-- Identify a position in the evaluation list with its stage and summand indices. -/
def evalIndexEquiv (Υ Γ : ℕ) : Fin (evalIndexList Υ Γ).length ≃ Fin Υ × Fin Γ :=
  List.Nodup.getEquivOfForallMemList (evalIndexList Υ Γ) evalIndexList_nodup evalIndexList_mem

/-- Summing along the evaluation list visits every stage/summand index once. -/
lemma sum_evalIndexList {M : Type*} [AddCommMonoid M] (f : Fin Υ × Fin Γ → M) :
    ((evalIndexList Υ Γ).map f).sum = ∑ i : Fin Υ × Fin Γ, f i := by
  rw [← List.ofFn_getElem_eq_map (evalIndexList Υ Γ) f, List.sum_ofFn]
  exact (evalIndexEquiv Υ Γ).sum_comp f

/-- Sum any observable of the coefficient-free generators by summand, with stage multiplicity. -/
lemma sum_fullGenerators {𝔸 M : Type*} [AddCommMonoid M] (H : Fin Γ → 𝔸) (f : 𝔸 → M) :
    (∑ k, f (fullGenerators P H k)) = Υ • ∑ γ, f (H γ) := by
  change (∑ k, (fun i : Fin Υ × Fin Γ => f (H (P.perm i.1 i.2)))
    (evalIndexEquiv Υ Γ k)) = _
  rw [(evalIndexEquiv Υ Γ).sum_comp (fun i => f (H (P.perm i.1 i.2)))]
  exact P.sum_perm (fun γ => f (H γ))

/-- Evaluate the product formula as an ordered `Fin`-indexed product of generator exponentials. -/
lemma eval_eq_prod_orderedGenerators [NormedSpace ℝ 𝔸] (H : Fin Γ → 𝔸) (t : ℝ) :
    P.eval H t = (List.ofFn (fun k => exp (t • orderedGenerators P H k))).prod := by
  unfold orderedGenerators
  simp only [List.get_eq_getElem]
  rw [List.ofFn_getElem_eq_map (evalIndexList Υ Γ) (fun i => exp (t • P.generator H i))]
  rfl

end TrotterError

namespace TrotterError

open Asymptotics
open scoped Topology

/-! ### The `p`-th order condition (`P.IsOrderOf`) -/

namespace ProductFormulaData

open NormedSpace

/-- `P` is a `p`-th order formula on summands `H` if `‖𝒮(t) − e^{tH}‖ = O(t^{p+1})`
as `t → 0` (`prelim.tex:150`). -/
def IsOrderOf {Υ Γ : ℕ} (P : ProductFormulaData Υ Γ) (p : ℕ) {𝔸 : Type*} [NormedRing 𝔸]
    [NormedSpace ℝ 𝔸] (H : Fin Γ → 𝔸) : Prop :=
  (fun t : ℝ => ‖P.eval H t - exp (t • ∑ γ : Fin Γ, H γ)‖)
    =O[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ (p + 1))

end ProductFormulaData

end TrotterError
