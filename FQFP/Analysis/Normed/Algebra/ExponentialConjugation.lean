/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.RealScalar
public import FQFP.Analysis.Normed.Algebra.Commutator
public import FQFP.Analysis.Normed.Algebra.ExponentialCalculus
public import FQFP.Analysis.SpecialFunctions.Integrals.IteratedBounds
import FQFP.Analysis.Normed.Ring.ContractionProduct
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Single-layer conjugation

Single-layer conjugation results for the Trotter error theory (arXiv:1912.08854): the Taylor
expansion and norm bounds of the single conjugation `exp (τ • A) * X * exp (-τ • A)`
(theory.tex:137-155), before the multi-layer induction.

## Main definitions

* `expSMulConj`: the single conjugation `e^{τA} X e^{-τA} = exp (τ • A) * X * exp ((-τ) • A)`.

## Main results

* `expSMulConj_hasDerivAt`: `d/dτ expSMulConj A X τ = expSMulConj A ⁅A, X⁆ τ`.
* `expSMulConj_sub_eq_integral`: the fundamental-theorem identity
  `expSMulConj A X τ - X = ∫₀^τ expSMulConj A ⁅A, X⁆ s ds`.
* `iteratedDeriv_expSMulConj_zero`: `iteratedDeriv j (expSMulConj A X) 0 = adPow A j X`.
* `expSMulConj_taylor`: the single-layer Taylor expansion with integral remainder.
* `isometry_expSMulConj_of_le_one`: conjugation preserves distances under two-sided
  exponential contraction bounds.
* `norm_list_exp_conj_eq_of_le_one`: an ordered list of such conjugations preserves the norm.
* `norm_expSMulConj_le`, `norm_expSMulConj_remainder_le`: norm bounds for the conjugation
  and its remainder (theory.tex:151-155).
* `norm_expSMulConj_eq_of_skewAdjoint`: the conjugation preserves the norm when the
  generator is anti-Hermitian (the exponential factors are unitary).
-/

@[expose] public section

open scoped RealScalar

namespace TrotterError

open NormedSpace MeasureTheory
open scoped ContDiff algebraMap

/-- Single conjugation `e^{τA} X e^{-τA} = exp (τ • A) * X * exp ((-τ) • A)`. -/
noncomputable def expSMulConj {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A X : 𝔸) (τ : ℝ) : 𝔸 :=
  exp (τ • A) * X * exp ((-τ) • A)

/-- The conjugation `t ↦ expSMulConj A Y t` is smooth. -/
lemma contDiff_expSMulConj {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A Y : 𝔸) :
    ContDiff ℝ ∞ (fun t : ℝ => expSMulConj A Y t) := by
  unfold expSMulConj
  exact ((contDiff_exp_smul_const A).mul contDiff_const).mul
    ((contDiff_exp_smul_const A).comp contDiff_neg)

/-- The conjugation `t ↦ expSMulConj A Y t` is continuous. -/
@[fun_prop]
lemma continuous_expSMulConj {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A Y : 𝔸) :
    Continuous (fun t : ℝ => expSMulConj A Y t) :=
  (contDiff_expSMulConj A Y).continuous

/-- Derivative of the conjugation:
`d/dτ expSMulConj A X τ = expSMulConj A ⁅A, X⁆ τ`
(i.e. `e^{τA} [A, X] e^{-τA}`). -/
theorem expSMulConj_hasDerivAt {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A X : 𝔸) (τ : ℝ) :
    HasDerivAt (fun s => expSMulConj A X s) (expSMulConj A ⁅A, X⁆ τ) τ := by
  have hneg : HasDerivAt (fun s : ℝ => exp ((-s) • A)) (-A * exp ((-τ) • A)) τ := by
    have h := hasDerivAt_exp_smul_const' (-A) τ
    convert h using 2 <;> simp
  have hmain : HasDerivAt (fun s : ℝ => exp (s • A) * X * exp ((-s) • A))
      (exp (τ • A) * (A * X - X * A) * exp ((-τ) • A)) τ := by
    have h' : HasDerivAt (fun s : ℝ => exp (s • A) * X * exp ((-s) • A))
        (((A * exp (τ • A)) * X) * exp ((-τ) • A) +
          (exp (τ • A) * X) * (-A * exp ((-τ) • A))) τ :=
      (hasDerivAt_exp_smul_const' A τ).mul_const X |>.mul hneg
    convert h' using 1
    noncomm_ring [((Commute.refl A).smul_right τ).exp_right.eq,
      ((Commute.refl A).smul_right (-τ)).exp_right.eq]
  simpa [expSMulConj, Ring.lie_def] using hmain

/-- Fundamental theorem of calculus for the conjugation:
`expSMulConj A X τ - X = ∫ s in 0..τ, expSMulConj A ⁅A, X⁆ s`. -/
theorem expSMulConj_sub_eq_integral {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A X : 𝔸) (τ : ℝ) :
    expSMulConj A X τ - X = ∫ s in 0..τ, expSMulConj A ⁅A, X⁆ s := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) τ,
      HasDerivAt (fun s => expSMulConj A X s) (expSMulConj A ⁅A, X⁆ x) x :=
    fun x _ => expSMulConj_hasDerivAt A X x
  have hint : IntervalIntegrable (fun s => expSMulConj A ⁅A, X⁆ s) volume 0 τ :=
    (continuous_expSMulConj A ⁅A, X⁆).intervalIntegrable 0 τ
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => expSMulConj A X s) (f' := fun s => expSMulConj A ⁅A, X⁆ s)
    (a := 0) (b := τ) hderiv hint
  rw [h]; simp [expSMulConj]

/-- The `j`-th iterated derivative of `τ ↦ expSMulConj A X τ` is
`τ ↦ expSMulConj A (adPow A j X) τ`. -/
lemma iteratedDeriv_expSMulConj {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A X : 𝔸) (j : ℕ) :
    iteratedDeriv j (fun τ => expSMulConj A X τ) = fun τ => expSMulConj A (adPow A j X) τ := by
  induction j with
  | zero => simp [iteratedDeriv_zero]
  | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      rw [(expSMulConj_hasDerivAt A (adPow A j X) t).deriv, ad_pow_succ]

/-- The `j`-th iterated derivative of `τ ↦ expSMulConj A X τ` at `0` is `adPow A j X`. -/
theorem iteratedDeriv_expSMulConj_zero {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A X : 𝔸) (j : ℕ) :
    iteratedDeriv j (fun τ => expSMulConj A X τ) 0 = adPow A j X := by
  rw [iteratedDeriv_expSMulConj]; simp [expSMulConj]

/-- At `τ = 0`, the Taylor polynomial `∑_{j<p} (j! : ℝ)⁻¹ • (adPow A j X * 0^j)` equals `X`. -/
lemma taylor_poly_zero {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A X : 𝔸) (p : ℕ) (hp : 1 ≤ p) :
    (∑ j ∈ Finset.range p, (Nat.factorial j : ℝ)⁻¹ • (adPow A j X * (0 : 𝔸) ^ j)) = X := by
  simpa [adPow] using (Finset.sum_eq_single_of_mem (s := Finset.range p)
    (a := 0) (f := fun j => (Nat.factorial j : ℝ)⁻¹ • (adPow A j X * (0 : 𝔸) ^ j))
    (Finset.mem_range.mpr (lt_of_lt_of_le zero_lt_one hp))
    (by intro b _ hb0; rw [zero_pow hb0, mul_zero, smul_zero]))

/-- Single-layer Taylor expansion (theory.tex:137-150):
`expSMulConj A X τ = Σ_{j<p} adPow A j X τ^j/j! +
  ∫₀^τ expSMulConj A (adPow A p X) (τ-s) s^{p-1}/(p-1)!`. -/
theorem expSMulConj_taylor {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A X : 𝔸) (p : ℕ) (τ : ℝ) (hp : 1 ≤ p) :
    expSMulConj A X τ =
      (∑ j ∈ Finset.range p, (Nat.factorial j : ℝ)⁻¹ • (adPow A j X) * (τ ^ j : 𝔸))
      + ∫ s in 0..τ, expSMulConj A (adPow A p X) (τ - s) *
          ((s ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)) : 𝔸) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
  have ht := taylor_integral_remainder_iteratedDeriv (n := n)
    (contDiff_infty.mp (contDiff_expSMulConj A X) (n + 1)) 0 τ
  rw [← sub_eq_iff_eq_add', Nat.add_one_sub_one, ← integral_smul_eq_integral_mul_sub]
  simp only [sub_zero, iteratedDeriv_expSMulConj_zero, pow_smul_eq_smul_mul] at ht
  simpa only [iteratedDeriv_expSMulConj] using ht

/-- The `p = 2` specialization of the single-layer Taylor expansion:
`expSMulConj A X τ = X + ⁅A, X⁆ * τ + ∫₀^τ expSMulConj A (adPow A 2 X) (τ-s) * s`. -/
lemma expSMulConj_taylor_two {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    (A X : 𝔸) (τ : ℝ) :
    expSMulConj A X τ = X + ⁅A, X⁆ * (τ : 𝔸) +
      ∫ s in 0..τ, expSMulConj A (adPow A 2 X) (τ - s) * (s : 𝔸) := by
  rw [expSMulConj_taylor A X 2 τ (by norm_num)]
  congr 1
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [adPow, Nat.factorial, pow_succ, pow_zero]
  · apply intervalIntegral.integral_congr_uIoo
    intro s _
    norm_num

/-- Conjugation by `exp A` grows the norm by at most `exp (2 * ‖A‖)`. -/
theorem norm_exp_mul_mul_exp_neg_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [NormOneClass 𝔸] (A Y : 𝔸) :
    ‖exp A * Y * exp (-A)‖ ≤ ‖Y‖ * Real.exp (2 * ‖A‖) := by
  have hneg : ‖exp (-A)‖ ≤ Real.exp ‖A‖ := by
    simpa only [norm_neg] using TauCeti.norm_exp_le_exp_norm norm_one.le (-A)
  calc
    _ ≤ Real.exp ‖A‖ * ‖Y‖ * Real.exp ‖A‖ :=
      norm_mul_le_of_le (norm_mul_le_of_le (TauCeti.norm_exp_le_exp_norm norm_one.le A) le_rfl) hneg
    _ = _ := by rw [two_mul, Real.exp_add, mul_comm (Real.exp ‖A‖) ‖Y‖, mul_assoc]

/-- The norm of a single conjugation is bounded by `‖Y‖ * exp (2 * |t| * ‖A‖)`. -/
theorem norm_expSMulConj_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [NormedAlgebra ℝ 𝔸]
    [NormOneClass 𝔸] (A Y : 𝔸) (t : ℝ) :
    ‖expSMulConj A Y t‖ ≤ ‖Y‖ * Real.exp (2 * |t| * ‖A‖) := by
  simpa only [expSMulConj, neg_smul, norm_smul, Real.norm_eq_abs, mul_assoc] using
    norm_exp_mul_mul_exp_neg_le (t • A) Y

/-- Uniform growth bound for conjugation between zero and `τ` in either orientation. -/
lemma norm_expSMulConj_le_of_mem_uIoc {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] (A X : 𝔸) {u τ : ℝ} (hu : u ∈ Set.uIoc (0 : ℝ) τ) :
    ‖expSMulConj A X u‖ ≤ ‖X‖ * Real.exp (2 * |τ| * ‖A‖) := by
  have habs : |u| ≤ |τ| := by
    simpa using Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hu)
  refine (norm_expSMulConj_le A X u).trans ?_
  gcongr

/-- Conjugation by the exponential of a skew-adjoint element preserves the norm. -/
lemma norm_expSMulConj_eq_of_skewAdjoint {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    [StarRing 𝔸] [CStarRing 𝔸] [StarModule ℝ 𝔸]
    (A X : 𝔸) (hskew : star A = -A) (u : ℝ) :
    ‖expSMulConj A X u‖ = ‖X‖ := by
  unfold expSMulConj
  rw [CStarRing.norm_mul_mem_unitary _ (exp_smul_mem_unitary_of_skewAdjoint hskew (-u)),
    CStarRing.norm_mem_unitary_mul _ (exp_smul_mem_unitary_of_skewAdjoint hskew u)]

/-- Norm bound of the single-layer remainder (theory.tex:151-155):
`‖∫₀^τ expSMulConj A (adPow A p X) (τ-s) * s^{p-1}/(p-1)!‖ ≤
  ‖adPow A p X‖ * |τ|^p/p! * e^{2|τ|‖A‖}`. -/
theorem norm_expSMulConj_remainder_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸]
    (A X : 𝔸) (p : ℕ) (τ : ℝ) (hp : 1 ≤ p) :
    ‖∫ s in 0..τ, expSMulConj A (adPow A p X) (τ - s) *
        ((s ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)) : 𝔸)‖
      ≤ ‖adPow A p X‖ * |τ| ^ p / (Nat.factorial p : ℝ) * Real.exp (2 * |τ| * ‖A‖) := by
  refine (norm_integral_taylor_remainder_le (expSMulConj A (adPow A p X)) hp (τ := τ)
    (C := ‖adPow A p X‖ * Real.exp (2 * |τ| * ‖A‖)) (by positivity)
    (fun _ hu => norm_expSMulConj_le_of_mem_uIoc A _ hu)).trans_eq ?_
  ring

/-- The single conjugation `expSMulConj A · τ` as an ℝ-linear endomorphism of `𝔸`. -/
noncomputable def expSMulConjLin {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (A : 𝔸)
    (τ : ℝ) : 𝔸 →ₗ[ℝ] 𝔸 where
  toFun := fun X => expSMulConj A X τ
  map_add' _ _ := by simp only [expSMulConj, mul_add, add_mul]
  map_smul' _ _ := by simp [expSMulConj]

section Linearity

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- At fixed time, exponential conjugation preserves addition of conjugated elements. -/
lemma expSMulConj_map_add (A X Y : 𝔸) (τ : ℝ) :
    expSMulConj A (X + Y) τ = expSMulConj A X τ + expSMulConj A Y τ :=
  map_add (expSMulConjLin A τ) X Y

/-- At fixed time, exponential conjugation preserves subtraction of conjugated elements. -/
lemma expSMulConj_map_sub (A X Y : 𝔸) (τ : ℝ) :
    expSMulConj A (X - Y) τ = expSMulConj A X τ - expSMulConj A Y τ :=
  map_sub (expSMulConjLin A τ) X Y

/-- At fixed time, exponential conjugation commutes with real scalar multiplication. -/
lemma expSMulConj_map_smul (A X : 𝔸) (r τ : ℝ) :
    expSMulConj A (r • X) τ = r • expSMulConj A X τ :=
  map_smul (expSMulConjLin A τ) r X

/-- At fixed time, exponential conjugation distributes over a finite sum. -/
lemma expSMulConj_map_sum (A : 𝔸) (τ : ℝ) {ι : Type*} (s : Finset ι) (f : ι → 𝔸) :
    expSMulConj A (∑ x ∈ s, f x) τ = ∑ x ∈ s, expSMulConj A (f x) τ :=
  map_sum (expSMulConjLin A τ) f s

end Linearity

end TrotterError

namespace TrotterError

open NormedSpace

/-- A two-sided contraction bound for the exponential makes left multiplication isometric.
The hypothesis applies to all real parameters, including negative ones. -/
theorem norm_exp_smul_mul_eq_of_le_one {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A X : 𝔸)
    (hA : ∀ t : ℝ, ‖exp (t • A)‖ ≤ 1) (t : ℝ) :
    ‖exp (t • A) * X‖ = ‖X‖ :=
  FQFP.norm_mul_eq_norm_right_of_mul_eq_one
    (by simpa only [neg_smul] using exp_neg_mul_self (t • A)) (hA t) (hA (-t)) X

/-- A two-sided contraction bound for the exponential makes right multiplication isometric. -/
theorem norm_mul_exp_smul_eq_of_le_one {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A X : 𝔸)
    (hA : ∀ t : ℝ, ‖exp (t • A)‖ ≤ 1) (t : ℝ) :
    ‖X * exp (t • A)‖ = ‖X‖ :=
  FQFP.norm_mul_eq_norm_left_of_mul_eq_one
    (by simpa only [neg_smul] using exp_mul_neg_self (t • A)) (hA t) (hA (-t)) X

/-- Two-sided exponential bounds give an isometric conjugation in a normed algebra. -/
theorem norm_expSMulConj_eq_of_le_one {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A X : 𝔸)
    (hA : ∀ t : ℝ, ‖exp (t • A)‖ ≤ 1) (t : ℝ) :
    ‖expSMulConj A X t‖ = ‖X‖ := by
  rw [expSMulConj, norm_mul_exp_smul_eq_of_le_one A _ hA (-t),
    norm_exp_smul_mul_eq_of_le_one A X hA t]

/-- A finite ordered composition of conjugations preserves the norm under
two-sided exponential contraction bounds, including for the empty list. -/
theorem norm_list_exp_conj_eq_of_le_one {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] {ι : Type*} (A : ι → 𝔸)
    (hA : ∀ i (t : ℝ), ‖exp (t • A i)‖ ≤ 1) (l : List ι) (B : 𝔸) (t : ℝ) :
    ‖(l.map (fun i ↦ exp (t • A i))).reverse.prod * B *
      (l.map (fun i ↦ exp ((-t) • A i))).prod‖ = ‖B‖ := by
  induction l generalizing B with
  | nil => simp
  | cons i l ih =>
      simp only [List.map_cons, List.reverse_cons, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one]
      rw [show (l.map (fun i ↦ exp (t • A i))).reverse.prod * exp (t • A i) * B *
          (exp ((-t) • A i) * (l.map (fun i ↦ exp ((-t) • A i))).prod) =
        (l.map (fun i ↦ exp (t • A i))).reverse.prod * expSMulConj (A i) B t *
          (l.map (fun i ↦ exp ((-t) • A i))).prod by
            simp only [expSMulConj, mul_assoc]]
      rw [ih, norm_expSMulConj_eq_of_le_one (A i) B (hA i) t]

/-- At fixed time, conjugation preserves distances if the exponential is contractive
for all real times. -/
theorem isometry_expSMulConj_of_le_one {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A : 𝔸)
    (hA : ∀ t : ℝ, ‖exp (t • A)‖ ≤ 1) (t : ℝ) :
    Isometry (fun X ↦ expSMulConj A X t) :=
  AddMonoidHomClass.isometry_of_norm (expSMulConjLin A t) fun X ↦
    norm_expSMulConj_eq_of_le_one A X hA t

end TrotterError
