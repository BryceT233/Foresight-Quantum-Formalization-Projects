/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.StepSelection
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Suzuki.Palindromic
public import FQFP.CQM.Qudit.Error.RandomizedLieTrotter
public import FQFP.CQM.Qudit.Error.RandomizedSuzuki

/-!
# Precision and native exponential cost of product-formula simulation

The selected slice count certifies the diamond error of the averaged channel.
The cost counts one native exponential for each weighted generator on the
realized path. The path is indexed in left-to-right multiplication order.
-/

@[expose] public noncomputable section

open NormedSpace TrotterError

namespace Qudit

variable {H : Qudit} {K L r : ℕ}

/-- The realized factors of a path, in multiplication order, with fresh labels per slice. -/
def productFormulaFactorPath (factors : List (Fin L × ℝ)) (A : Fin L → Operator H)
    (σ : Fin r → Equiv.Perm (Fin L)) : List (Operator H) :=
  (List.ofFn fun i => FQFP.weightedGenerators (A ∘ σ i) factors).flatten

/-- The path counts the factors of the chosen sequence once per slice. -/
lemma length_productFormulaFactorPath (factors : List (Fin L × ℝ)) (A : Fin L → Operator H)
    (σ : Fin r → Equiv.Perm (Fin L)) :
    (productFormulaFactorPath factors A σ).length = r * factors.length := by
  simp [productFormulaFactorPath, FQFP.weightedGenerators, List.sum_ofFn]

/-- Evaluation composes the selected slices in the path's multiplication order. -/
lemma expListProduct_productFormulaFactorPath (factors : List (Fin L × ℝ))
    (A : Fin L → Operator H) (σ : Fin r → Equiv.Perm (Fin L)) (τ : ℝ) :
    FQFP.expListProduct (productFormulaFactorPath factors A σ) τ =
      (List.ofFn fun i =>
        FQFP.expListProduct (FQFP.weightedGenerators (A ∘ σ i) factors) τ).prod := by
  simp only [productFormulaFactorPath, FQFP.expListProduct, List.map_flatten, List.prod_flatten,
    List.map_ofFn]
  rfl

/-- Weighted generators on a path through a staged formula. -/
def productFormulaPath (P : ProductFormulaData K L) (A : Fin L → Operator H)
    (σ : Fin r → Equiv.Perm (Fin L)) : List (Operator H) :=
  productFormulaFactorPath P.labeledFactors A σ

/-- Each staged path contains exactly `K * L` native exponentials per slice. -/
lemma length_productFormulaPath (P : ProductFormulaData K L) (A : Fin L → Operator H)
    (σ : Fin r → Equiv.Perm (Fin L)) : (productFormulaPath P A σ).length = r * (K * L) := by
  simp [productFormulaPath, length_productFormulaFactorPath, ProductFormulaData.labeledFactors,
    evalIndexList_length]

/-- Evaluating the staged path is the product of the evaluations of its selected slices. -/
lemma expListProduct_productFormulaPath (P : ProductFormulaData K L) (A : Fin L → Operator H)
    (σ : Fin r → Equiv.Perm (Fin L)) (τ : ℝ) :
    FQFP.expListProduct (productFormulaPath P A σ) τ =
      (List.ofFn fun i => P.eval (A ∘ σ i) τ).prod := by
  simp only [productFormulaPath, expListProduct_productFormulaFactorPath,
    ProductFormulaData.eval_eq_expListProduct_generatorList, ProductFormulaData.generatorList]

/-- The two-generator Suzuki path with the neighboring half steps fused within each slice. -/
def fiveStageStrangPath (A : Fin 2 → Operator H) (p : ℝ)
    (σ : Fin r → Equiv.Perm (Fin 2)) : List (Operator H) :=
  productFormulaFactorPath (FQFP.BCH.fiveStageStrangFactors p) A σ

/-- Each fused slice costs eleven native exponentials. -/
theorem length_fiveStageStrangPath (A : Fin 2 → Operator H) (p : ℝ)
    (σ : Fin r → Equiv.Perm (Fin 2)) : (fiveStageStrangPath A p σ).length = r * 11 := by
  rw [fiveStageStrangPath, length_productFormulaFactorPath]
  rfl

/-- The fused path evaluates to the chosen eleven-factor Suzuki products. -/
theorem expListProduct_fiveStageStrangPath (A : Fin 2 → Operator H) (p τ : ℝ)
    (σ : Fin r → Equiv.Perm (Fin 2)) :
    FQFP.expListProduct (fiveStageStrangPath A p σ) τ =
      (List.ofFn fun i => FQFP.BCH.fiveStageStrangProduct (A (σ i 0)) (A (σ i 1)) p τ).prod := by
  simp only [fiveStageStrangPath, expListProduct_productFormulaFactorPath,
    FQFP.BCH.expListProduct_fiveStageStrangFactors, Function.comp_apply]

private theorem suzukiData_two_eval (A : Fin 2 → Operator H) (τ : ℝ) :
    (suzukiData 2 2).eval A τ = FQFP.BCH.fiveStageStrangProduct (A 0) (A 1) FQFP.BCH.suzukiP τ := by
  let : NormedAlgebra ℚ (Operator H) := .restrictScalars ℚ ℝ _
  have h (c : ℝ) : (suzukiData 1 2).eval A (c * τ) = FQFP.BCH.strangBlock (A 0) (A 1) c τ := by
    rw [← suzuki_eq_eval, suzuki_one, FQFP.BCH.strangBlock]
    change exp ((c * τ / 2) • A 0) *
        (exp ((c * τ / 2) • A 1) * 1 * exp ((c * τ / 2) • A 1)) * exp ((c * τ / 2) • A 0) = _
    rw [mul_one, ← exp_add_of_commute (Commute.refl _), ← add_smul,
      show c * τ / 2 + c * τ / 2 = c * τ by ring]
  rw [show (2 : ℕ+) = 1 + 1 from rfl, suzukiData_succ_eval,
    FQFP.BCH.fiveStageStrangProduct_eq_strangBlock_prod]
  simp only [show ((1 : ℕ+) : ℕ) + 1 = 2 from rfl, FQFP.BCH.suzukiP, h, pow_two, mul_assoc]

/-- At the Suzuki parameter, the fused path evaluates to the same branches as the staged path. -/
theorem expListProduct_fiveStageStrangPath_eq_suzuki (A : Fin 2 → Operator H) (τ : ℝ)
    (σ : Fin r → Equiv.Perm (Fin 2)) :
    FQFP.expListProduct (fiveStageStrangPath A FQFP.BCH.suzukiP σ) τ =
      FQFP.expListProduct (productFormulaPath (suzukiData 2 2) A σ) τ := by
  rw [expListProduct_fiveStageStrangPath, expListProduct_productFormulaPath]
  simp only [suzukiData_two_eval, Function.comp_apply]

/-- The native exponential list for a path of forward/reverse choices. -/
def lieTrotterPath (A : Fin L → Operator H) (branch : Fin r → Fin 2) : List (Operator H) :=
  productFormulaPath (lieTrotterData L) A (fun i =>
    if branch i = 0 then Fin.revPerm else Equiv.refl _)

/-- Every forward/reverse path uses one exponential per generator per slice. -/
lemma length_lieTrotterPath (A : Fin L → Operator H) (branch : Fin r → Fin 2) :
    (lieTrotterPath A branch).length = r * L := by
  rw [lieTrotterPath, length_productFormulaPath, one_mul]

/-- A forward/reverse path evaluates to the chosen unitary branches. -/
lemma expListProduct_lieTrotterPath (A : Fin L → Operator H) (hA : ∀ i, star (A i) = -(A i))
    (branch : Fin r → Fin 2) (τ : ℝ) :
    FQFP.expListProduct (lieTrotterPath A branch) τ =
      (List.ofFn fun i => (lieTrotterBranch A hA τ (branch i)).val).prod := by
  rw [lieTrotterPath, expListProduct_productFormulaPath]
  congr 1
  congr 1
  funext i
  by_cases h : branch i = 0
  · simp only [h, ite_true, lieTrotterBranch, productFormulaEvolution]
  · simp only [h, ite_false, lieTrotterBranch, productFormulaEvolution, Equiv.coe_refl,
      Function.comp_id]

/-- An arbitrary permutation path evaluates to the selected Suzuki unitary branches. -/
lemma expListProduct_suzukiPath (k : ℕ+) (A : Fin L → Operator H)
    (hA : ∀ i, star (A i) = -(A i)) (σ : Fin r → Equiv.Perm (Fin L)) (τ : ℝ) :
    FQFP.expListProduct (productFormulaPath (suzukiData k L) A σ) τ =
      (List.ofFn fun i => (permutedSuzukiEvolution k A hA τ (σ i)).val).prod :=
  expListProduct_productFormulaPath _ A σ τ

/-- The selected first-order simulation attains precision `ε` and every path
uses exactly `r * L` native exponentials. -/
theorem randomizedLieTrotter_precision_and_cost (A : Fin L → Operator H)
    (hA : ∀ i, star (A i) = -(A i)) (t Λ ε : ℝ) (hΛ : 0 ≤ Λ) (hε : 0 < ε)
    (hbound : ∀ i, ‖A i‖ ≤ Λ) :
    let r := randomizedLieTrotterSlices L |t| Λ ε
    (((QuantumChannel.ofUnitary (exactEvolution A hA t)).toSuperoperator -
      (randomizedLieTrotterStep A hA (t / r)).toSuperoperator ^ r) :
        Superoperator H H).diamondNorm ≤ ε ∧
    ∀ branch : Fin r → Fin 2, (lieTrotterPath A branch).length = r * L := by
  exact ⟨(diamondNorm_randomizedLieTrotter_le A hA t Λ hΛ hbound
    (randomizedLieTrotterSlices_pos L |t| Λ ε)).trans
      (randomizedLieTrotterSlices_spec L (abs_nonneg t) hΛ hε), length_lieTrotterPath A⟩

/-- The selected randomized Suzuki simulation attains precision `ε` and every path
uses exactly `r * (suzukiStages k * L)` native exponentials. -/
theorem randomizedSuzuki_precision_and_cost (k : ℕ+) (A : Fin L → Operator H)
    (hA : ∀ i, star (A i) = -(A i)) (t Λ ε : ℝ) (hΛ : 0 ≤ Λ) (hε : 0 < ε)
    (hbound : ∀ i, ‖A i‖ ≤ Λ) :
    let r := randomizedSuzukiSlices k L |t| Λ ε
    (((QuantumChannel.ofUnitary (exactEvolution A hA t)).toSuperoperator -
      (randomizedSuzukiStep k A hA (t / r)).toSuperoperator ^ r) :
        Superoperator H H).diamondNorm ≤ ε ∧
    ∀ σ : Fin r → Equiv.Perm (Fin L),
      (productFormulaPath (suzukiData k L) A σ).length = r * (suzukiStages k * L) := by
  have h := randomizedSuzukiSlices_spec k L (abs_nonneg t) hΛ hε
  dsimp only at h
  rw [mul_assoc (suzukiStages k : ℝ) Λ |t|] at h
  exact ⟨(diamondNorm_randomizedSuzuki_le k A hA t Λ hΛ hbound
    (randomizedSuzukiSlices_pos k L |t| Λ ε)).trans h, length_productFormulaPath _ A⟩

private lemma diamondNorm_deterministicSuzuki_le (k : ℕ+) (A : Fin L → Operator H)
    (hA : ∀ i, star (A i) = -(A i)) (t Λ : ℝ) (hΛ : 0 ≤ Λ) (hbound : ∀ i, ‖A i‖ ≤ Λ)
    (hr : 0 < r) :
    let n := 2 * (k : ℕ)
    let y := (suzukiStages k : ℝ) * (Λ * |t / (r : ℝ)|) * L
    ((QuantumChannel.ofUnitary (exactEvolution A hA t)).toSuperoperator -
      (QuantumChannel.ofUnitary
        (productFormulaEvolution (suzukiData k L) A hA (t / r))).toSuperoperator ^ r).diamondNorm ≤
        r * (2 * (2 * (y ^ (n + 1) / (n + 1).factorial *
          Real.exp y))) := by
  let τ : ℝ := t / r
  let U := exactEvolution A hA τ
  let V := productFormulaEvolution (suzukiData k L) A hA τ
  let y := (suzukiStages k : ℝ) * (Λ * |τ|) * (L : ℝ)
  let d := 2 * (k : ℕ) + 1
  have herror : ‖U.val - V.val‖ ≤ 2 * (y ^ d / d.factorial * Real.exp y) := by
    rw [norm_sub_rev]
    rcases subsingleton_or_nontrivial (Operator H) with hs | hn
    · rw [Subsingleton.elim V.val U.val, sub_self, norm_zero]
      positivity
    let : NormedAlgebra ℚ (Operator H) := .restrictScalars ℚ ℝ _
    exact norm_suzuki_eval_sub_exp_le k A τ hΛ hbound
  rw [toSuperoperator_exactEvolution_eq_pow_of_div A hA t hr]
  exact (Superoperator.diamondNorm_pow_sub_pow_le _ _ r
    (QuantumChannel.traceNorm_amplify_ofUnitary_le U H)
    (QuantumChannel.traceNorm_amplify_ofUnitary_le V H)).trans
    (mul_le_mul_of_nonneg_left ((QuantumChannel.diamondNorm_ofUnitary_sub_le U V).trans
      (mul_le_mul_of_nonneg_left herror (by norm_num))) (Nat.cast_nonneg _))

/-- The fixed-order Suzuki baseline attains precision `ε` with exactly
`r * (suzukiStages k * L)` native exponentials. -/
theorem deterministicSuzuki_precision_and_cost (k : ℕ+) (A : Fin L → Operator H)
    (hA : ∀ i, star (A i) = -(A i)) (t Λ ε : ℝ) (hΛ : 0 ≤ Λ) (hε : 0 < ε)
    (hbound : ∀ i, ‖A i‖ ≤ Λ) :
    let r := deterministicSuzukiSlices k L |t| Λ ε
    ((QuantumChannel.ofUnitary (exactEvolution A hA t)).toSuperoperator -
      (QuantumChannel.ofUnitary
        (productFormulaEvolution (suzukiData k L) A hA (t / r))).toSuperoperator ^ r).diamondNorm ≤
      ε ∧
    (productFormulaPath (suzukiData k L) A (fun _ : Fin r => Equiv.refl _)).length =
      r * (suzukiStages k * L) := by
  let r := deterministicSuzukiSlices k L |t| Λ ε
  have h := diamondNorm_deterministicSuzuki_le k A hA t Λ hΛ hbound
    (deterministicSuzukiSlices_pos k L |t| Λ ε)
  have hs : (suzukiStages k : ℝ) * (Λ * |t / (r : ℝ)|) * L =
      (suzukiStages k : ℝ) * Λ * |t| * L / r := by
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r)]
    ring
  dsimp only at h
  rw [hs] at h
  exact ⟨h.trans (deterministicSuzukiSlices_spec k L (abs_nonneg t) hΛ hε),
    length_productFormulaPath _ A _⟩

/-- The native exponential count of a first-order path has the `T^(3/2) L^(5/2)` rate. -/
theorem lieTrotterPath_length_le_rate (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T ε : ℝ) (L : ℕ), 1 ≤ T * L → 0 < ε → ε ≤ 1 →
      ∀ (A : Fin L → Operator H) (branch : Fin (randomizedLieTrotterSlices L T Λ ε) → Fin 2),
        ((lieTrotterPath A branch).length : ℝ) ≤
          C * (T * (L : ℝ) ^ 2 * (T * L / ε) ^ ((2 : ℝ)⁻¹)) := by
  obtain ⟨C, hC, h⟩ := randomizedLieTrotterSlices_le_rate Λ hΛ
  refine ⟨C, hC, ?_⟩
  intro T ε L hx hε hε₁ A branch
  rw [length_lieTrotterPath, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (h L T ε hx hε hε₁) (Nat.cast_nonneg L)).trans_eq (by ring)

/-- Every randomized Suzuki path satisfies the native exponential gate rate at fixed `k, Λ`. -/
theorem randomizedSuzukiPath_length_le_rate (k : ℕ+) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    let n := 2 * (k : ℕ)
    ∃ C : ℝ, 0 < C ∧ ∀ (T ε : ℝ) (L : ℕ), 0 ≤ T → 1 ≤ T * L → 0 < ε → ε ≤ 1 →
      ∀ (A : Fin L → Operator H)
        (σ : Fin (randomizedSuzukiSlices k L T Λ ε) → Equiv.Perm (Fin L)),
        ((productFormulaPath (suzukiData k L) A σ).length : ℝ) ≤ C * (T * (L : ℝ) ^ 2 *
          max ((T * L / ε) ^ (((2 * n + 1 : ℕ) : ℝ)⁻¹)) ((T / ε) ^ ((n : ℝ)⁻¹))) := by
  obtain ⟨C, hC, h⟩ := randomizedSuzukiSlices_le_rate k Λ hΛ
  have hK : 0 < suzukiStages k := by unfold suzukiStages; positivity
  refine ⟨C * (suzukiStages k : ℝ), mul_pos hC (Nat.cast_pos.mpr hK), ?_⟩
  intro T ε L hT hx hε hε₁ A σ
  rw [length_productFormulaPath, Nat.cast_mul, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (h L T ε hT hx hε hε₁) (by positivity)).trans_eq (by ring)

/-- The deterministic Suzuki path satisfies the fixed-order baseline native gate rate. -/
theorem deterministicSuzukiPath_length_le_rate (k : ℕ+) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    let n := 2 * (k : ℕ)
    ∃ C : ℝ, 0 < C ∧ ∀ (T ε : ℝ) (L : ℕ), 1 ≤ T * L → 0 < ε → ε ≤ 1 →
      ∀ (A : Fin L → Operator H),
        ((productFormulaPath (suzukiData k L) A
          (fun _ : Fin (deterministicSuzukiSlices k L T Λ ε) => Equiv.refl _)).length : ℝ) ≤
          C * (T * (L : ℝ) ^ 2 * (T * L / ε) ^ ((n : ℝ)⁻¹)) := by
  obtain ⟨C, hC, h⟩ := deterministicSuzukiSlices_le_rate k Λ hΛ
  have hK : 0 < suzukiStages k := by unfold suzukiStages; positivity
  refine ⟨C * (suzukiStages k : ℝ), mul_pos hC (Nat.cast_pos.mpr hK), ?_⟩
  intro T ε L hx hε hε₁ A
  rw [length_productFormulaPath, Nat.cast_mul, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (h L T ε hx hε hε₁) (by positivity)).trans_eq (by ring)

end Qudit
