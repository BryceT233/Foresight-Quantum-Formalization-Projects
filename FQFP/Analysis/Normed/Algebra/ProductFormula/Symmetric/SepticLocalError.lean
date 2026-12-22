/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Symmetric.CenteredLocalError
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Symmetric.SepticRemainder
import FQFP.Analysis.SpecialFunctions.Integrals.Monomial

/-!
# Ninth-order local bounds for symmetric products

The complete quartic and sextic middle-defect coefficients are integrated together.
The resulting bound holds for every real step under two-sided exponential control.

Grouped fourth- and second-order conjugation estimates retain the entire
coefficient polynomials. Integrating the centered defect gives the exact
ninth-, tenth-, twelfth-, fourteenth-, and sixteenth-degree remainder terms.

## Main results

* `sum_even_pow_smul_eq_quartic_add_sextic`: the even defect polynomial.
* `norm_halfDefect_add_sub_quartic_sub_sextic_le`: the grouped eighth-order tail.
* `norm_symmetricExpProduct_sub_exp_le_septic`: the all-real ninth-order local bound.
* `norm_multiConj_sub_sum_le_grouped`: grouped bounds for zero kicks.
* `norm_centered_symmetricExpProduct_sub_septic_le`: the centered local estimate.
-/

@[expose] public noncomputable section

open NormedSpace MeasureTheory TrotterError Finset
open scoped RealScalar

namespace FQFP

/-- The even polynomial through degree seven retains exactly its quartic and sextic terms. -/
lemma sum_even_pow_smul_eq_quartic_add_sextic {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℕ → E) (L M : E) (h0 : c 0 = 0) (h2 : c 2 = 0)
    (h4 : c 4 = (5 / 2 : ℝ) • L) (h6 : c 6 = (7 / 2 : ℝ) • M) (x : ℝ) :
    (∑ k ∈ range 8, (x ^ k + (-x) ^ k) • c k) =
      (5 * x ^ 4) • L + (7 * x ^ 6) • M := by
  rw [sum_range_succ (n := 7), sum_range_succ (n := 6),
    sum_even_pow_smul_eq_quartic c L h0 h2 h4 x, h6]
  module

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]

/-- The grouped eighth-order defect tail, with both leading coefficients kept whole. -/
theorem norm_halfDefect_add_sub_quartic_sub_sextic_le {s : ℕ} (Z : Fin s → A)
    (G L M : A) (hZ : ∀ (i : Fin s) (t : ℝ), ‖exp (t • Z i)‖ ≤ 1)
    (h0 : groupedConjCoeff (fun i ↦ -Z i) Z (-(1 / 2 : ℝ) • G) 0 = 0)
    (h2 : groupedConjCoeff (fun i ↦ -Z i) Z (-(1 / 2 : ℝ) • G) 2 = 0)
    (h4 : groupedConjCoeff (fun i ↦ -Z i) Z (-(1 / 2 : ℝ) • G) 4 = (5 / 2 : ℝ) • L)
    (h6 : groupedConjCoeff (fun i ↦ -Z i) Z (-(1 / 2 : ℝ) • G) 6 = (7 / 2 : ℝ) • M)
    (x : ℝ) :
    ‖halfDefect (List.ofFn Z) G x + halfDefect (List.ofFn Z) G (-x) -
      (5 * x ^ 4) • L - (7 * x ^ 6) • M‖ ≤
        2 * |x| ^ 8 * groupedConjBound (fun i ↦ -Z i) Z (-(1 / 2 : ℝ) • G) 8 := by
  simpa only [sum_even_pow_smul_eq_quartic_add_sextic _ L M h0 h2 h4 h6, sub_add_eq_sub_sub] using
    norm_halfDefect_add_sub_sum_le Z G hZ 8 (by norm_num) x

/-- Integrating the three even defect powers gives their three odd local-error powers. -/
lemma abs_integral_septicError_polynomial_le (ℓ μ C h : ℝ) (hℓ : 0 ≤ ℓ)
    (hμ : 0 ≤ μ) (hC : 0 ≤ C) :
    |∫ x in 0..h, 5 * |x| ^ 4 * ℓ + 7 * |x| ^ 6 * μ + 9 * C * |x| ^ 8| ≤
      septicStepBound ℓ μ C |h| := by
  have hpoly := abs_integral_sum_mul_abs_pow univ ![4, 6, 8] ![ℓ, μ, C] (by
    intro i _
    fin_cases i <;> assumption) h
  norm_num [Fin.sum_univ_three] at hpoly
  simpa only [septicStepBound, add_assoc, mul_right_comm 9 C] using hpoly.le

/-- **Ninth-order local symmetric product bound**, valid for every real step. -/
theorem norm_symmetricExpProduct_sub_exp_le_septic (l : List A) (G L M : A) (C : ℝ)
    (hC : 0 ≤ C) (hZ : ∀ Z ∈ l, ∀ t : ℝ, ‖exp (t • Z)‖ ≤ 1)
    (hG : ∀ t : ℝ, ‖exp (t • G)‖ ≤ 1)
    (hT : ∀ x : ℝ, ‖halfDefect l G x + halfDefect l G (-x) -
      (5 * x ^ 4) • L - (7 * x ^ 6) • M‖ ≤ 9 * C * |x| ^ 8) (h : ℝ) :
    ‖symmetricExpProduct l h - exp (h • G)‖ ≤ septicStepBound ‖L‖ ‖M‖ C |h| := by
  calc
    _ ≤ |∫ x in 0..h, 5 * |x| ^ 4 * ‖L‖ + 7 * |x| ^ 6 * ‖M‖ +
        9 * C * |x| ^ 8| := by
      refine norm_symmetricExpProduct_sub_exp_le_abs_integral_add l G hZ hG h
        (P := fun x ↦ (5 * x ^ 4) • L + (7 * x ^ 6) • M) (by fun_prop) (by fun_prop) ?_ ?_
      · intro x _
        exact (norm_add_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs])
      · intro x _
        simpa only [sub_add_eq_sub_sub] using hT x
    _ ≤ _ := abs_integral_septicError_polynomial_le _ _ _ _ (norm_nonneg _) (norm_nonneg _) hC

end FQFP

/-! ## Centered local error -/

namespace TrotterError

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]

/-- Grouped Taylor remainders for ordinary conjugation use zero kicks. -/
theorem norm_multiConj_sub_sum_le_grouped {s : ℕ} (Z : Fin s → A) (B : A)
    (hZ : ∀ i (t : ℝ), ‖exp (t • Z i)‖ ≤ 1) (p : ℕ) (hp : 1 ≤ p) (x : ℝ) :
    ‖multiConj Z B x - ∑ k ∈ range p, x ^ k • conjCoeff Z B k‖ ≤
      |x| ^ p * groupedConjBound Z (fun _ ↦ 0) B p := by
  simpa only [groupedConj_zero_kicks_eq_multiConj,
    groupedConjCoeff_zero_kicks_eq_conjCoeff] using
      norm_groupedConj_sub_sum_le Z (fun _ ↦ 0) B hZ p hp x

end TrotterError

namespace FQFP

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]

/-- A centered conjugation with vanished odd coefficients has its grouped fourth-order tail. -/
theorem norm_centeredConjugation_sub_quadratic_le (l : List A) (G L B : A)
    (hZ : ∀ Z ∈ l, ∀ t : ℝ, ‖exp (t • Z)‖ ≤ 1)
    (hG : ∀ t : ℝ, ‖exp (t • G)‖ ≤ 1)
    (h1 : conjCoeff (centeredConjugationList l G).get L 1 = 0)
    (h2 : conjCoeff (centeredConjugationList l G).get L 2 = B)
    (h3 : conjCoeff (centeredConjugationList l G).get L 3 = 0) (x : ℝ) :
    ‖multiConj (centeredConjugationList l G).get L x - L - x ^ 2 • B‖ ≤
      |x| ^ 4 * groupedConjBound (centeredConjugationList l G).get (fun _ ↦ 0) L 4 := by
  have hb := norm_multiConj_sub_sum_le_grouped (centeredConjugationList l G).get L
    (norm_exp_smul_centeredConjugationList_le_one l G hZ hG) 4 (by norm_num) x
  simpa only [sum_range_succ, sum_range_zero, zero_add, pow_zero, one_smul,
    conjCoeff_zero, h1, h2, h3, smul_zero, add_zero, sub_add_eq_sub_sub] using hb

/-- Vanishing of the linear coefficient gives the grouped quadratic transport bound. -/
theorem norm_centeredConjugation_sub_le_grouped (l : List A) (G M : A)
    (hZ : ∀ Z ∈ l, ∀ t : ℝ, ‖exp (t • Z)‖ ≤ 1)
    (hG : ∀ t : ℝ, ‖exp (t • G)‖ ≤ 1)
    (h1 : conjCoeff (centeredConjugationList l G).get M 1 = 0) (x : ℝ) :
    ‖multiConj (centeredConjugationList l G).get M x - M‖ ≤
      |x| ^ 2 * groupedConjBound (centeredConjugationList l G).get (fun _ ↦ 0) M 2 := by
  have hb := norm_multiConj_sub_sum_le_grouped (centeredConjugationList l G).get M
    (norm_exp_smul_centeredConjugationList_le_one l G hZ hG) 2 (by norm_num) x
  simpa only [sum_range_succ, sum_range_zero, zero_add, pow_zero, one_smul,
    conjCoeff_zero, h1, smul_zero, add_zero] using hb

/-- The two transported coefficient polynomials have the combined eighth-order remainder. -/
lemma norm_centeredConjugation_quartic_add_sextic_sub_le (l : List A) (G L M B : A)
    (R4 R2 : ℝ)
    (hL : ∀ x : ℝ, ‖multiConj (centeredConjugationList l G).get L x - L - x ^ 2 • B‖ ≤
      |x| ^ 4 * R4)
    (hM : ∀ x : ℝ, ‖multiConj (centeredConjugationList l G).get M x - M‖ ≤ |x| ^ 2 * R2)
    (x : ℝ) (hx : 0 ≤ x) :
    ‖multiConj (centeredConjugationList l G).get
        ((5 * x ^ 4) • L + (7 * x ^ 6) • M) x -
      ((5 * x ^ 4) • L + (7 * x ^ 6) • (M + (5 / 7 : ℝ) • B))‖ ≤
        (5 * R4 + 7 * R2) * x ^ 8 := by
  have heq : multiConj (centeredConjugationList l G).get
        ((5 * x ^ 4) • L + (7 * x ^ 6) • M) x -
      ((5 * x ^ 4) • L + (7 * x ^ 6) • (M + (5 / 7 : ℝ) • B)) =
      (5 * x ^ 4) • (multiConj (centeredConjugationList l G).get L x - L - x ^ 2 • B) +
        (7 * x ^ 6) • (multiConj (centeredConjugationList l G).get M x - M) := by
    simp only [multiConj, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    module
  rw [heq]
  calc
    _ ≤ ‖(5 * x ^ 4) •
        (multiConj (centeredConjugationList l G).get L x - L - x ^ 2 • B)‖ +
        ‖(7 * x ^ 6) • (multiConj (centeredConjugationList l G).get M x - M)‖ :=
      norm_add_le _ _
    _ ≤ (5 * x ^ 4) * (x ^ 4 * R4) + (7 * x ^ 6) * (x ^ 2 * R2) := by
      simp only [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 5 * x ^ 4),
        abs_of_nonneg (by positivity : 0 ≤ 7 * x ^ 6)]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (by simpa only [abs_of_nonneg hx] using hL x) (by positivity))
        (mul_le_mul_of_nonneg_left
          (by simpa only [abs_of_nonneg hx] using hM x) (by positivity))
    _ = _ := by ring

/-- The centered integrand remainder before integrating its exact polynomial majorant. -/
theorem norm_centeredSymmetricDefect_sub_sextic_le (l : List A) (G L M B : A)
    (C R4 R2 : ℝ) (hC : 0 ≤ C)
    (hZ : ∀ Z ∈ l, ∀ t : ℝ, ‖exp (t • Z)‖ ≤ 1)
    (hG : ∀ t : ℝ, ‖exp (t • G)‖ ≤ 1)
    (hT : ∀ x : ℝ, ‖halfDefect l G x + halfDefect l G (-x) -
      (5 * x ^ 4) • L - (7 * x ^ 6) • M‖ ≤ 9 * C * |x| ^ 8)
    (hL : ∀ x : ℝ, ‖multiConj (centeredConjugationList l G).get L x - L - x ^ 2 • B‖ ≤
      |x| ^ 4 * R4)
    (hM : ∀ x : ℝ, ‖multiConj (centeredConjugationList l G).get M x - M‖ ≤ |x| ^ 2 * R2)
    (x : ℝ) (hx : 0 ≤ x) :
    ‖centeredSymmetricDefect l G x -
      ((5 * x ^ 4) • L + (7 * x ^ 6) • (M + (5 / 7 : ℝ) • B))‖ ≤
      (9 * C + 5 * R4 + 7 * R2) * x ^ 8 +
        (5 * x ^ 4 * ‖L‖ + 7 * x ^ 6 * ‖M‖) * septicStepBound ‖L‖ ‖M‖ C x := by
  let P := (5 * x ^ 4) • L + (7 * x ^ 6) • M
  let Q := (5 * x ^ 4) • L + (7 * x ^ 6) • (M + (5 / 7 : ℝ) • B)
  let R := multiConj (centeredConjugationList l G).get P x
  have hP : ‖P‖ ≤ 5 * x ^ 4 * ‖L‖ + 7 * x ^ 6 * ‖M‖ :=
    (norm_add_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx])
  have hmiddle : ‖halfDefect l G x + halfDefect l G (-x) - P‖ ≤ 9 * C * x ^ 8 := by
    simpa only [P, sub_add_eq_sub_sub, abs_of_nonneg hx] using hT x
  have hstep : ‖symmetricExpProduct l x - exp (x • G)‖ ≤ septicStepBound ‖L‖ ‖M‖ C x := by
    simpa only [abs_of_nonneg hx] using
      norm_symmetricExpProduct_sub_exp_le_septic l G L M C hC hZ hG hT x
  have htransport := (norm_centered_half_transport_sub_conjugation_le l G P hZ hG x).trans
    (mul_le_mul hP hstep (norm_nonneg _) (by positivity))
  have hconj : ‖R - Q‖ ≤ (5 * R4 + 7 * R2) * x ^ 8 :=
    norm_centeredConjugation_quartic_add_sextic_sub_le l G L M B R4 R2 hL hM x hx
  calc
    _ ≤ 9 * C * x ^ 8 + ((5 * x ^ 4 * ‖L‖ + 7 * x ^ 6 * ‖M‖) *
        septicStepBound ‖L‖ ‖M‖ C x + (5 * R4 + 7 * R2) * x ^ 8) :=
      (norm_centeredSymmetricDefect_sub_le l G P Q hZ hG x).trans
        (add_le_add hmiddle ((norm_sub_le_norm_sub_add_norm_sub _ R Q).trans
          (add_le_add htransport hconj)))
    _ = _ := by ring

/-- Integrating the factored centered majorant gives every coefficient of the
paper's remainder polynomial. -/
lemma integral_septicCentered_majorant (ℓ μ C R4 R2 h : ℝ) :
    (∫ x in 0..h, (9 * C + 5 * R4 + 7 * R2) * x ^ 8 +
      (5 * x ^ 4 * ℓ + 7 * x ^ 6 * μ) * septicStepBound ℓ μ C x) =
        septicCenteredRemainder ℓ μ C (C + 5 * R4 / 9 + 7 * R2 / 9) h := by
  have hpoly := integral_sum_mul_pow univ ![8, 9, 11, 13, 15]
    ![9 * C + 5 * R4 + 7 * R2, 5 * ℓ ^ 2, 12 * ℓ * μ, 5 * ℓ * C + 7 * μ ^ 2, 7 * μ * C] h
  norm_num [Fin.sum_univ_succ] at hpoly
  convert hpoly using 1
  · congr 1
    funext x
    unfold septicStepBound
    ring
  · unfold septicCenteredRemainder
    ring

/-- **Centered ninth-order local bound.** The complete septic coefficient and
every nonlinear remainder term are retained. -/
theorem norm_centered_symmetricExpProduct_sub_septic_le (l : List A) (G L M B : A)
    (C R4 R2 : ℝ) (hC : 0 ≤ C)
    (hZ : ∀ Z ∈ l, ∀ t : ℝ, ‖exp (t • Z)‖ ≤ 1)
    (hG : ∀ t : ℝ, ‖exp (t • G)‖ ≤ 1)
    (hT : ∀ x : ℝ, ‖halfDefect l G x + halfDefect l G (-x) -
      (5 * x ^ 4) • L - (7 * x ^ 6) • M‖ ≤ 9 * C * |x| ^ 8)
    (hL : ∀ x : ℝ, ‖multiConj (centeredConjugationList l G).get L x - L - x ^ 2 • B‖ ≤
      |x| ^ 4 * R4)
    (hM : ∀ x : ℝ, ‖multiConj (centeredConjugationList l G).get M x - M‖ ≤ |x| ^ 2 * R2)
    (h : ℝ) (hh : 0 ≤ h) :
    ‖exp ((-h / 2) • G) * (symmetricExpProduct l h - exp (h • G)) *
        exp ((-h / 2) • G) - h ^ 5 • L - h ^ 7 • (M + (5 / 7 : ℝ) • B)‖ ≤
      septicCenteredRemainder ‖L‖ ‖M‖ C (C + 5 * R4 / 9 + 7 * R2 / 9) h := by
  let N := M + (5 / 7 : ℝ) • B
  let P : ℝ → A := fun x ↦ (5 * x ^ 4) • L + (7 * x ^ 6) • N
  have hi : (∫ x in 0..h, P x) = h ^ 5 • L + h ^ 7 • N := by
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun x : ℝ ↦ (5 * x ^ 4) • L)).intervalIntegrable 0 h)
      ((by fun_prop : Continuous (fun x : ℝ ↦ (7 * x ^ 6) • N)).intervalIntegrable 0 h)]
    simpa only [Nat.cast_ofNat, show (4 : ℝ) + 1 = 5 by norm_num,
      show (6 : ℝ) + 1 = 7 by norm_num] using
      congrArg₂ (· + ·) (integral_succ_mul_pow_smul 4 L h) (integral_succ_mul_pow_smul 6 N h)
  rw [← sub_add_eq_sub_sub, ← hi, ← integral_septicCentered_majorant]
  refine norm_centered_symmetricExpProduct_sub_integral_le l G hh (by fun_prop) ?_ ?_
  · unfold septicStepBound
    fun_prop
  intro x hx
  exact norm_centeredSymmetricDefect_sub_sextic_le l G L M B C R4 R2 hC hZ hG hT hL hM x hx.1.le

end FQFP
