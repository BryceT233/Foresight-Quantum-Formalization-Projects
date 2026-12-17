/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Lie.CommutatorFiltration
public import FQFP.Analysis.Normed.Algebra.Commutator
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.Complex.Basic

/-!
# Commutator growth for a family of generators

This is the growth scale of Murota, Dai and Koczor, *Product Formulae with Exponentially
Improved Overhead* (Appendix on commutator growth). Bounds may use any admissible scale.
The least one is attained, including for the empty family and for commuting generators.
-/

@[expose] public section

namespace TrotterError

open Finset
attribute [local instance] LieRing.ofAssociativeRing

variable {ι A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- An admissible scale controls the action of any word on the whole filtered input.
The degree of the input is assumed positive; degree zero consists of scalar multiples of one. -/
def IsCommutatorGrowthBound (H : ι → A) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ (w : CommutatorWord ι) {n : ℕ}, 0 < n →
    ∀ {X : A}, X ∈ commutatorFiltration (𝕜 := ℂ) H n →
      ‖⁅w.eval H, X⁆‖ ≤ (n : ℝ) * w.degree.factorial * (2 * K) ^ w.degree * ‖X‖

/-- The commutator growth scale is the infimum of all admissible scales. -/
noncomputable def commutatorGrowth (H : ι → A) : ℝ :=
  sInf {K | IsCommutatorGrowthBound H K}

/-- The growth inequality also holds at degree zero, where the action vanishes. -/
lemma IsCommutatorGrowthBound.norm_lie_eval_le {H : ι → A} {K : ℝ}
    (hK : IsCommutatorGrowthBound H K) (w : CommutatorWord ι) {n : ℕ} {X : A}
    (hX : X ∈ commutatorFiltration (𝕜 := ℂ) H n) :
    ‖⁅w.eval H, X⁆‖ ≤ (n : ℝ) * w.degree.factorial * (2 * K) ^ w.degree * ‖X‖ := by
  cases n with
  | zero => simp [lie_eq_zero_of_mem_commutatorFiltration_zero hX]
  | succ n => exact hK.2 w n.succ_pos hX

/-- The degree-one case of the growth bound. -/
lemma IsCommutatorGrowthBound.norm_lie_generator_le {H : ι → A} {K : ℝ}
    (hK : IsCommutatorGrowthBound H K) (i : ι) {n : ℕ} (hn : 0 < n) {X : A}
    (hX : X ∈ commutatorFiltration (𝕜 := ℂ) H n) :
    ‖⁅H i, X⁆‖ ≤ (n : ℝ) * (2 * K) * ‖X‖ := by
  simpa [CommutatorWord.degree] using hK.2 (⟨i, []⟩ : CommutatorWord ι) hn hX

omit [NormedAlgebra ℂ A] in
/-- The standard submultiplicative norm bound for a single word. -/
lemma CommutatorWord.norm_eval_le_of_norm_le {H : ι → A} {M : ℝ}
    (hM : 0 ≤ M) (hH : ∀ i, ‖H i‖ ≤ M) (w : CommutatorWord ι) :
    ‖w.eval H‖ ≤ M * (2 * M) ^ w.tail.length := by
  induction w using CommutatorWord.snoc_induction with
  | single i => simpa using hH i
  | step w i ih =>
      rw [CommutatorWord.eval_snoc]
      calc
        ‖⁅H i, w.eval H⁆‖ ≤ 2 * ‖H i‖ * ‖w.eval H‖ := norm_commutator_le _ _
        _ ≤ (2 * M) * (M * (2 * M) ^ w.tail.length) := by gcongr; exact hH i
        _ = _ := by simp [CommutatorWord.snoc, pow_succ]; ring

/-- Every common nonnegative bound on the generator norms is an admissible scale. -/
lemma isCommutatorGrowthBound_of_norm_le {H : ι → A} {M : ℝ}
    (hM : 0 ≤ M) (hH : ∀ i, ‖H i‖ ≤ M) : IsCommutatorGrowthBound H M := by
  refine ⟨hM, fun w n hn X _ => ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hf : 1 ≤ (w.degree.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos w.degree
  calc
    ‖⁅w.eval H, X⁆‖ ≤ 2 * ‖w.eval H‖ * ‖X‖ := norm_commutator_le _ _
    _ ≤ 2 * (M * (2 * M) ^ w.tail.length) * ‖X‖ := by
      gcongr
      exact w.norm_eval_le_of_norm_le hM hH
    _ = (2 * M) ^ w.degree * ‖X‖ := by rw [CommutatorWord.degree, pow_succ]; ring
    _ ≤ (n : ℝ) * w.degree.factorial * (2 * M) ^ w.degree * ‖X‖ := by
      calc
        _ = 1 * 1 * (2 * M) ^ w.degree * ‖X‖ := by ring
        _ ≤ _ := by gcongr

private lemma isClosed_growthBounds (H : ι → A) :
    IsClosed {K | IsCommutatorGrowthBound H K} := by
  rw [show {K | IsCommutatorGrowthBound H K} = Set.Ici 0 ∩
    ⋂ (w : CommutatorWord ι) (n : ℕ) (_ : 0 < n) (X : A)
      (_ : X ∈ commutatorFiltration (𝕜 := ℂ) H n),
    {K : ℝ | ‖⁅w.eval H, X⁆‖ ≤ (n : ℝ) * w.degree.factorial * (2 * K) ^ w.degree * ‖X‖} by
    ext K
    simp [IsCommutatorGrowthBound]]
  exact isClosed_Ici.inter (isClosed_iInter fun w => isClosed_iInter fun n =>
    isClosed_iInter fun _ => isClosed_iInter fun X => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop))

/-- The infimum is a lower bound for all admissible scales. -/
lemma IsCommutatorGrowthBound.commutatorGrowth_le {H : ι → A} {K : ℝ}
    (hK : IsCommutatorGrowthBound H K) : commutatorGrowth H ≤ K :=
  csInf_le ⟨0, fun _ h => h.1⟩ hK

/-- The maximum generator norm, with value zero for an empty family. -/
noncomputable def maxGeneratorNorm [Fintype ι] (H : ι → A) : ℝ :=
  ↑(univ.sup fun i => ‖H i‖₊)

/-- The sum of generator norms, denoted by `λ` in the product-formula estimates. -/
noncomputable def generatorNormSum [Fintype ι] (H : ι → A) : ℝ := ∑ i, ‖H i‖

omit [NormedAlgebra ℂ A] in
/-- The sum of generator norms is nonnegative. -/
lemma generatorNormSum_nonneg [Fintype ι] (H : ι → A) : 0 ≤ generatorNormSum H :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Scaling the generators multiplies their norm sum by the norm of the scalar. -/
lemma generatorNormSum_smul [Fintype ι] (H : ι → A) (u : ℂ) :
    generatorNormSum (u • H) = ‖u‖ * generatorNormSum H := by
  simp only [generatorNormSum, Pi.smul_apply, norm_smul, mul_sum]

/-- Real time scaling multiplies the generator norm sum by the absolute time. -/
lemma generatorNormSum_real_smul [Fintype ι] (H : ι → A) (t : ℝ) :
    generatorNormSum ((t : ℂ) • H) = |t| * generatorNormSum H := by
  rw [generatorNormSum_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Passing from Hamiltonians to their skew-adjoint generators preserves the norm sum. -/
lemma generatorNormSum_neg_I_smul [Fintype ι] (H : ι → A) :
    generatorNormSum ((-Complex.I) • H) = generatorNormSum H := by
  simp only [generatorNormSum_smul, norm_neg, Complex.norm_I, one_mul]

omit [NormedAlgebra ℂ A] in
/-- Each generator norm is bounded by the maximum. -/
lemma norm_le_maxGeneratorNorm [Fintype ι] (H : ι → A) (i : ι) :
    ‖H i‖ ≤ maxGeneratorNorm H := Finset.le_sup (f := fun j => ‖H j‖₊) (mem_univ i)

/-- The maximum generator norm itself provides an admissible bound. -/
lemma isCommutatorGrowthBound_maxGeneratorNorm [Fintype ι] (H : ι → A) :
    IsCommutatorGrowthBound H (maxGeneratorNorm H) :=
  isCommutatorGrowthBound_of_norm_le (NNReal.coe_nonneg _) (norm_le_maxGeneratorNorm H)

/-- The least scale is attained for every finite family. -/
lemma isCommutatorGrowthBound_commutatorGrowth [Finite ι] (H : ι → A) :
    IsCommutatorGrowthBound H (commutatorGrowth H) := by
  let := Fintype.ofFinite ι
  exact (isClosed_growthBounds H).csInf_mem
    ⟨_, isCommutatorGrowthBound_maxGeneratorNorm H⟩ ⟨0, fun _ h => h.1⟩

/-- The least scale is nonnegative. -/
lemma commutatorGrowth_nonneg [Finite ι] (H : ι → A) : 0 ≤ commutatorGrowth H :=
  (isCommutatorGrowthBound_commutatorGrowth H).1

/-- The least scale is bounded by the largest generator norm. -/
lemma commutatorGrowth_le_maxGeneratorNorm [Fintype ι] (H : ι → A) :
    commutatorGrowth H ≤ maxGeneratorNorm H :=
  (isCommutatorGrowthBound_maxGeneratorNorm H).commutatorGrowth_le

omit [NormedAlgebra ℂ A] in
/-- The maximum is bounded by the sum of the nonnegative generator norms. -/
lemma maxGeneratorNorm_le_generatorNormSum [Fintype ι] (H : ι → A) :
    maxGeneratorNorm H ≤ generatorNormSum H := by
  have h : (univ.sup fun i => ‖H i‖₊) ≤ ∑ i, ‖H i‖₊ :=
    Finset.sup_le fun i hi => single_le_sum (f := fun j => ‖H j‖₊) (fun _ _ => zero_le) hi
  simpa only [maxGeneratorNorm, generatorNormSum, NNReal.coe_sum, coe_nnNorm] using
    (NNReal.coe_le_coe.mpr h)

/-- Rescaling by a complex scalar rescales every admissible bound by its norm. -/
lemma IsCommutatorGrowthBound.smul {H : ι → A} {K : ℝ}
    (hK : IsCommutatorGrowthBound H K) (u : ℂ) :
    IsCommutatorGrowthBound (u • H) (‖u‖ * K) := by
  refine ⟨mul_nonneg (norm_nonneg _) hK.1, fun w n hn X hX => ?_⟩
  rw [CommutatorWord.eval_smul, smul_lie, norm_smul, norm_pow]
  calc
    _ ≤ ‖u‖ ^ w.degree * ((n : ℝ) * w.degree.factorial * (2 * K) ^ w.degree * ‖X‖) :=
      mul_le_mul_of_nonneg_left (hK.2 w hn (commutatorFiltration_smul_le H u n hX))
        (by positivity)
    _ = _ := by rw [show 2 * (‖u‖ * K) = ‖u‖ * (2 * K) by ring, mul_pow]; ring

/-- The least scale is homogeneous, including rescaling by zero. -/
lemma commutatorGrowth_smul [Finite ι] (H : ι → A) (u : ℂ) :
    commutatorGrowth (u • H) = ‖u‖ * commutatorGrowth H := by
  apply le_antisymm ((isCommutatorGrowthBound_commutatorGrowth H).smul u).commutatorGrowth_le
  by_cases hu : u = 0
  · simpa [hu] using commutatorGrowth_nonneg (u • H)
  · have h := ((isCommutatorGrowthBound_commutatorGrowth (u • H)).smul u⁻¹).commutatorGrowth_le
    rw [smul_smul, inv_mul_cancel₀ hu, one_smul, norm_inv] at h
    linarith [(le_inv_mul_iff₀ (norm_pos_iff.mpr hu)).mp h]

/-- Rescaling by a real time multiplies the scale by the absolute time. -/
lemma commutatorGrowth_real_smul [Finite ι] (H : ι → A) (u : ℝ) :
    commutatorGrowth ((u : ℂ) • H) = |u| * commutatorGrowth H := by
  rw [commutatorGrowth_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Passing from Hamiltonians to their skew-adjoint generators preserves the growth scale. -/
lemma commutatorGrowth_neg_I_smul [Finite ι] (H : ι → A) :
    commutatorGrowth ((-Complex.I) • H) = commutatorGrowth H := by
  simp only [commutatorGrowth_smul, norm_neg, Complex.norm_I, one_mul]

/-- A family of zero generators has zero growth scale. -/
@[simp] lemma commutatorGrowth_zero [Finite ι] : commutatorGrowth (0 : ι → A) = 0 := by
  simpa using commutatorGrowth_smul (0 : ι → A) 0

omit [NormedAlgebra ℂ A] in
/-- The sum of pairwise commutator norms, counting each unordered pair once. -/
noncomputable def pairCommutatorNormSum {m : ℕ} (H : Fin m → A) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (i < ·), ‖⁅H j, H i⁆‖

omit [NormedAlgebra ℂ A] in
/-- The sum of pairwise norms is nonnegative. -/
lemma pairCommutatorNormSum_nonneg {m : ℕ} (H : Fin m → A) :
    0 ≤ pairCommutatorNormSum H := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

omit [NormedAlgebra ℂ A] in
/-- Summing over both orders counts each pair twice, since diagonal commutators vanish. -/
lemma sum_norm_lie_eq_two_mul_pairCommutatorNormSum {m : ℕ} (X : Fin m → A) :
    ∑ i, ∑ j, ‖⁅X j, X i⁆‖ = 2 * pairCommutatorNormSum X := by
  let f (i j : Fin m) := if i < j then ‖⁅X j, X i⁆‖ else 0
  have h (i j : Fin m) : ‖⁅X j, X i⁆‖ = f i j + f j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [f, hij, hij.not_gt]
    · simp [f]
    · simp only [f, hji, hji.not_gt, ite_true, ite_false, zero_add,
        ← lie_skew (X j) (X i), norm_neg]
  simp_rw [h, sum_add_distrib]
  rw [sum_comm (f := fun i j ↦ f j i), two_mul]
  simp only [pairCommutatorNormSum, sum_filter, f]

omit [NormedAlgebra ℂ A] in
/-- Submultiplicativity bounds the unordered pair sum by the squared sum of norms. -/
lemma pairCommutatorNormSum_le_sq {m : ℕ} (X : Fin m → A) :
    pairCommutatorNormSum X ≤ generatorNormSum X ^ 2 := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  rw [← sum_norm_lie_eq_two_mul_pairCommutatorNormSum]
  calc
    _ ≤ ∑ i, ∑ j, 2 * ‖X j‖ * ‖X i‖ := sum_le_sum fun _ _ ↦
      sum_le_sum fun _ _ ↦ norm_commutator_le _ _
    _ = _ := by simp only [← sum_mul, ← mul_sum, generatorNormSum, sq, mul_assoc]

/-- The cubic scale in the Strang and polygon estimates is bounded by the cubed norm sum. -/
lemma pairCommutatorNormSum_mul_commutatorGrowth_le_cube {m : ℕ} (X : Fin m → A) :
    pairCommutatorNormSum X * commutatorGrowth X ≤ generatorNormSum X ^ 3 := by
  rw [pow_succ]
  exact mul_le_mul (pairCommutatorNormSum_le_sq X)
    ((commutatorGrowth_le_maxGeneratorNorm X).trans (maxGeneratorNorm_le_generatorNormSum X))
    (commutatorGrowth_nonneg X) (sq_nonneg _)

/-- The pairwise commutator sum is quadratic in the norm of the scaling factor. -/
lemma pairCommutatorNormSum_smul {m : ℕ} (H : Fin m → A) (u : ℂ) :
    pairCommutatorNormSum (u • H) = ‖u‖ ^ 2 * pairCommutatorNormSum H := by
  have h (i j : Fin m) : ‖⁅u • H j, u • H i⁆‖ = ‖u‖ ^ 2 * ‖⁅H j, H i⁆‖ := by
    rw [smul_lie, lie_smul, smul_smul, norm_smul, ← pow_two, norm_pow]
  simp only [pairCommutatorNormSum, Pi.smul_apply, h, mul_sum]

/-- The pairwise commutator sum scales by the square of a real rescaling factor. -/
lemma pairCommutatorNormSum_real_smul {m : ℕ} (H : Fin m → A) (u : ℝ) :
    pairCommutatorNormSum ((u : ℂ) • H) = u ^ 2 * pairCommutatorNormSum H := by
  rw [pairCommutatorNormSum_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Passing from Hamiltonians to their skew-adjoint generators preserves the commutator sum. -/
lemma pairCommutatorNormSum_neg_I_smul {m : ℕ} (H : Fin m → A) :
    pairCommutatorNormSum ((-Complex.I) • H) = pairCommutatorNormSum H := by
  simp only [pairCommutatorNormSum_smul, norm_neg, Complex.norm_I, one_pow, one_mul]

omit [NormedAlgebra ℂ A] in
/-- Every ordered generator pair is controlled by the unordered commutator sum. -/
lemma norm_lie_generator_le_pairCommutatorNormSum {m : ℕ} (H : Fin m → A) (i j : Fin m) :
    ‖⁅H j, H i⁆‖ ≤ pairCommutatorNormSum H := by
  have bound (i j : Fin m) (hij : i < j) : ‖⁅H j, H i⁆‖ ≤ pairCommutatorNormSum H :=
    (single_le_sum (fun k _ => norm_nonneg (⁅H k, H i⁆))
      (mem_filter.mpr ⟨mem_univ _, hij⟩)).trans
        (single_le_sum (f := fun a => ∑ b ∈ univ.filter (a < ·), ‖⁅H b, H a⁆‖)
          (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i))
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact bound i j hij
  · simpa using pairCommutatorNormSum_nonneg H
  · simpa only [← lie_skew (H j) (H i), norm_neg] using bound j i hji

omit [NormedAlgebra ℂ A] in
/-- The pair-commutator norm sum vanishes exactly for mutually commuting generators. -/
theorem pairCommutatorNormSum_eq_zero_iff {m : ℕ} (H : Fin m → A) :
    pairCommutatorNormSum H = 0 ↔ ∀ i j, Commute (H i) (H j) := by
  constructor
  · intro h i j
    have hh := norm_lie_generator_le_pairCommutatorNormSum H j i
    rwa [h, norm_le_zero_iff, LieRing.of_associative_ring_bracket, sub_eq_zero] at hh
  · intro h
    have hz (i j) : ⁅H j, H i⁆ = 0 := sub_eq_zero.mpr (h j i).eq
    simp [pairCommutatorNormSum, hz]

/-- A word of degree at least two is bounded by the pairwise commutator sum and the
successive degree factors from its outer brackets. -/
lemma IsCommutatorGrowthBound.norm_eval_le_of_two_le {m : ℕ} {H : Fin m → A} {K : ℝ}
    (hK : IsCommutatorGrowthBound H K) (w : CommutatorWord (Fin m)) (hw : 2 ≤ w.degree) :
    ‖w.eval H‖ ≤ pairCommutatorNormSum H * (2 * K) ^ (w.degree - 2) *
      (w.degree - 1).factorial := by
  induction w using CommutatorWord.snoc_induction with
  | single i => simp [CommutatorWord.degree] at hw
  | step w i ih =>
      rw [CommutatorWord.eval_snoc, CommutatorWord.degree_snoc]
      by_cases h : 2 ≤ w.degree
      · have hb := hK.norm_lie_generator_le i w.degree_pos
          (w.eval_mem_commutatorFiltration H le_rfl)
        calc
          _ ≤ (w.degree : ℝ) * (2 * K) * ‖w.eval H‖ := hb
          _ ≤ (w.degree : ℝ) * (2 * K) *
              (pairCommutatorNormSum H * (2 * K) ^ (w.degree - 2) * (w.degree - 1).factorial) :=
            mul_le_mul_of_nonneg_left (ih h) (by positivity [hK.1])
          _ = _ := by
            rw [show w.degree + 1 - 2 = (w.degree - 2) + 1 by lia,
              show w.degree + 1 - 1 = (w.degree - 1) + 1 by lia, pow_succ,
              Nat.factorial_succ, Nat.cast_mul, show w.degree - 1 + 1 = w.degree by lia]
            ring
      · obtain ⟨j, l⟩ := w
        cases l with
        | nil =>
            simpa [CommutatorWord.degree] using
              norm_lie_generator_le_pairCommutatorNormSum H j i
        | cons j' l =>
            simp [CommutatorWord.degree] at h

/-- A word of degree at least three vanishes if zero is an admissible scale. -/
lemma IsCommutatorGrowthBound.eval_eq_zero_of_three_le {m : ℕ} {H : Fin m → A}
    (hK : IsCommutatorGrowthBound H 0) (w : CommutatorWord (Fin m)) (hw : 3 ≤ w.degree) :
    w.eval H = 0 := by
  have hn := hK.norm_eval_le_of_two_le w (by lia)
  rw [mul_zero, zero_pow (show w.degree - 2 ≠ 0 by lia), mul_zero, zero_mul] at hn
  exact norm_le_zero_iff.mp hn

/-- The factorial action weight controls a word of degree at least three, with the
prefactor expressed without division by the growth bound. -/
lemma IsCommutatorGrowthBound.mul_norm_eval_le_of_three_le {m : ℕ} {H : Fin m → A} {K : ℝ}
    (hK : IsCommutatorGrowthBound H K) (w : CommutatorWord (Fin m)) (hw : 3 ≤ w.degree) :
    12 * K ^ 2 * ‖w.eval H‖ ≤
      pairCommutatorNormSum H * w.degree.factorial * (2 * K) ^ w.degree := by
  have hd : (3 : ℝ) ≤ w.degree := by exact_mod_cast hw
  have hf : (w.degree.factorial : ℝ) = (w.degree : ℝ) * (w.degree - 1).factorial := by
    conv_lhs => rw [show w.degree = (w.degree - 1) + 1 by lia, Nat.factorial_succ, Nat.cast_mul]
    rw [show w.degree - 1 + 1 = w.degree by lia]
  calc
    _ ≤ 12 * K ^ 2 * (pairCommutatorNormSum H * (2 * K) ^ (w.degree - 2) *
        (w.degree - 1).factorial) :=
      mul_le_mul_of_nonneg_left (hK.norm_eval_le_of_two_le w (by lia)) (by positivity)
    _ = pairCommutatorNormSum H * (3 * ((w.degree - 1).factorial : ℝ)) * (2 * K) ^ w.degree := by
      have hp : (2 * K) ^ w.degree = (2 * K) ^ (w.degree - 2) * (2 * K) ^ 2 := by
        rw [← pow_add, show w.degree - 2 + 2 = w.degree by lia]
      rw [hp]
      ring
    _ ≤ _ := by
      rw [hf]
      gcongr <;> positivity [hK.1, pairCommutatorNormSum_nonneg H]

end TrotterError
