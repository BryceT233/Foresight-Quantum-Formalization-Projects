/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.Analysis.Normed.Algebra.ProductFormula.ErrorBounds
import FQFP.Analysis.Normed.Algebra.ProductFormula.Suzuki.QuinticPrefactor
import FQFP.Analysis.Normed.Algebra.ProductFormula.Suzuki.SepticGlobalError

/-!
# Paper statements for commutator scaling and the refined Suzuki bound

Childs et al., arXiv:1912.08854v3, Theorem 11 gives asymptotic bounds.
The explicit prefactor below comes from arXiv:2611.27359v1, §2.
The latter paper's Theorem 3.2 gives the two finite-step Suzuki estimates.

The statements fix the mathematical targets independently of the proofs.
An application that stops typechecking requires review. It does not determine
the direction of any implication between the two statements.
-/

open Asymptotics Filter NormedSpace TrotterError
open scoped Topology

namespace FQFP.Audit

section Commutator

variable {A : Type*} [NormedRing A]
variable {Υ Γ : ℕ} (P : ProductFormulaData Υ Γ) (H : Fin Γ → A)

/-- Strict comparison of the two numerical upper bounds on nondegenerate inputs.
Zero time or a zero commutator sum makes both right-hand sides zero. -/
theorem additiveBound_strict {p : ℕ} {t : ℝ} (ht : 0 < t) (hΥ : 0 < Υ)
    (hH : 0 < ∑ j, ‖H j‖) (hα : 0 < αComm p H) :
    let c := 2 / ((p + 1 : ℕ) : ℝ) * (Υ : ℝ) ^ (p + 1) * αComm p H * t ^ (p + 1)
    c * Real.exp (t * Υ * ∑ j, ‖H j‖) < c * Real.exp (2 * t * Υ * ∑ j, ‖H j‖) := by
  intro c
  apply mul_lt_mul_of_pos_left _ (by unfold c; positivity)
  rw [Real.exp_lt_exp]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (lt_mul_of_one_lt_left ht one_lt_two) (by positivity)) hH

variable [NormedAlgebra ℝ A]

/-- Check the order of the staged product, the local order hypothesis at zero
and the full commutator sum with repetitions. -/
theorem stagedDefinitions (p : ℕ) (s : ℝ) :
    P.eval H s = (((List.finRange Υ).reverse.product (List.finRange Γ).reverse).map
      fun i => exp (s • P.coeff i • H (P.perm i.1 i.2))).prod ∧
    (P.IsOrderOf p H ↔ (fun t : ℝ => ‖P.eval H t - exp (t • ∑ j, H j)‖)
      =O[𝓝 0] (fun t => t ^ (p + 1))) ∧
    αComm p H = ∑ j : Fin (p + 1) → Fin Γ, ‖nestedComm (H ∘ j)‖ :=
  ⟨rfl, Iff.rfl, rfl⟩

variable [CompleteSpace A]

/-- The interaction-picture error in the paper equals the library's time-ordered error. -/
theorem interactionError (t : ℝ) :
    exp ((-t) • ∑ j, H j) * P.eval H t - 1 = multiplicativeError P H t := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [errorType_multiplicative, ← mul_assoc, neg_smul, exp_neg_mul_self,
    one_mul, add_sub_cancel_left]

variable [NormOneClass A]

/-- The general additive estimate in §2 follows from the combined propagation time.
The second exponential is introduced only when weakening the numerical bound. -/
theorem additiveBound (hc : ∀ i, |P.coeff i| ≤ 1) (p : ℕ) (hp : 1 ≤ p)
    (ho : P.IsOrderOf p H) (hΥ : 0 < Υ) (t : ℝ) (ht : 0 ≤ t) :
    ‖P.eval H t - exp (t • ∑ j, H j)‖ ≤
      2 / ((p + 1 : ℕ) : ℝ) * (Υ : ℝ) ^ (p + 1) * αComm p H * t ^ (p + 1) *
        Real.exp (2 * t * Υ * ∑ j, ‖H j‖) := by
  have he : Real.exp (t * Υ * ∑ j, ‖H j‖) ≤ Real.exp (2 * t * Υ * ∑ j, ‖H j‖) := by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ht one_le_two) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hα := αComm_nonneg p H
  exact (norm_eval_sub_exp_le_commScaling P hc H p hp ho hΥ t ht).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

/-- The general multiplicative estimate in §2 retains the exponent coefficient two. -/
theorem multiplicativeBound (hc : ∀ i, |P.coeff i| ≤ 1) (p : ℕ) (hp : 1 ≤ p)
    (ho : P.IsOrderOf p H) (hΥ : 0 < Υ) (t : ℝ) (ht : 0 ≤ t) :
    ‖exp ((-t) • ∑ j, H j) * P.eval H t - 1‖ ≤
      2 / ((p + 1 : ℕ) : ℝ) * (Υ : ℝ) ^ (p + 1) * αComm p H * t ^ (p + 1) *
        Real.exp (2 * t * Υ * ∑ j, ‖H j‖) := by
  rw [interactionError]
  exact multiplicative_error_bound_comm_scaling P hc H p hp ho hΥ t ht

/-- Theorem 11, (54). The two errors have the same paper bound. Only the additive
estimate uses the improvement from a factor of two to one in the exponent. -/
theorem commutatorScaling (hc : ∀ i, |P.coeff i| ≤ 1) (p : ℕ) (hp : 1 ≤ p)
    (ho : P.IsOrderOf p H) (hΥ : 0 < Υ) :
    let b := fun t : ℝ => αComm p H * t ^ (p + 1) * Real.exp (2 * t * Υ * ∑ j, ‖H j‖)
    ((fun t : ℝ => ‖P.eval H t - exp (t • ∑ j, H j)‖) =O[atTop] b) ∧
    ((fun t : ℝ => ‖exp ((-t) • ∑ j, H j) * P.eval H t - 1‖) =O[atTop] b) := by
  intro b
  let c := 2 / ((p + 1 : ℕ) : ℝ) * (Υ : ℝ) ^ (p + 1)
  have from_bound (f : ℝ → A) (hf : ∀ t, 0 ≤ t → ‖f t‖ ≤ c * b t) :
      (fun t => ‖f t‖) =O[atTop] b := by
    refine IsBigO.of_bound c ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_norm]
    have hα := αComm_nonneg p H
    have hb : 0 ≤ b t := by unfold b; positivity
    rw [Real.norm_of_nonneg hb]
    exact hf t ht
  constructor
  · apply from_bound
    intro t ht
    simpa only [b, c, mul_assoc] using additiveBound P H hc p hp ho hΥ t ht
  · apply from_bound
    intro t ht
    simpa only [b, c, mul_assoc] using multiplicativeBound P H hc p hp ho hΥ t ht

variable [StarRing A] [CStarRing A] [StarModule ℝ A]

/-- Theorem 11, (55), together with the explicit one-step bounds from §2.
Skew-adjoint generators remove the exponential in both estimates. -/
theorem commutatorScaling_of_skewAdjoint (hc : ∀ i, |P.coeff i| ≤ 1)
    (hs : ∀ j, star (H j) = -H j) (p : ℕ) (hp : 1 ≤ p)
    (ho : P.IsOrderOf p H) (hΥ : 0 < Υ) :
    let b := fun t : ℝ => αComm p H * t ^ (p + 1)
    let c := 2 / ((p + 1 : ℕ) : ℝ) * (Υ : ℝ) ^ (p + 1)
    (∀ t : ℝ, 0 ≤ t →
      ‖P.eval H t - exp (t • ∑ j, H j)‖ ≤ c * b t ∧
      ‖exp ((-t) • ∑ j, H j) * P.eval H t - 1‖ ≤ c * b t) ∧
    ((fun t : ℝ => ‖P.eval H t - exp (t • ∑ j, H j)‖) =O[atTop] b) ∧
    ((fun t : ℝ => ‖exp ((-t) • ∑ j, H j) * P.eval H t - 1‖) =O[atTop] b) := by
  intro b c
  refine ⟨?_, trotter_error_comm_scaling_of_skewAdjoint P hc H hs p hp ho hΥ,
    (multiplicative_error_comm_scaling_of_skewAdjoint P hc H hs p hp ho hΥ).congr_left
      fun t => congrArg norm (interactionError P H t).symm⟩
  intro t ht
  rw [interactionError]
  simpa only [b, c, mul_assoc] using And.intro
    (trotter_error_bound_comm_scaling_of_skewAdjoint P hc H hs p hp ho hΥ t ht)
    (multiplicative_error_bound_comm_scaling_of_skewAdjoint P hc H hs p hp ho hΥ t ht)

end Commutator

section Suzuki

open FQFP.BCH
open scoped RealScalar

/-- The eleven ordered weights after merging adjacent exponentials. -/
theorem suzukiWeights (p : ℝ) :
    fiveStageStrangFactors p =
      [(0, p / 2), (1, p), (0, p), (1, p), (0, (1 - 3 * p) / 2),
       (1, 1 - 4 * p), (0, (1 - 3 * p) / 2), (1, p), (0, p), (1, p), (0, p / 2)] :=
  rfl

/-- The five block times sum to one exactly when the middle weight is `1 - 4p`.
The alternative `1 - 3p` overshoots at the canonical positive parameter. -/
theorem suzukiConsistency (p q : ℝ) :
    (p + p + q + p + p = 1 ↔ q = 1 - 4 * p) ∧
    1 < suzukiP + suzukiP + (1 - 3 * suzukiP) + suzukiP + suzukiP := by
  constructor
  · constructor <;> intro h <;> linarith only [h]
  · linarith only [suzukiP_mem_rational_interval.1]

attribute [local instance] LieRing.ofAssociativeRing

/-- Childs et al., Appendix J, Proposition J.1, Eq. (319), in the order printed.
Keep all eight words, including pairs identified by the Jacobi identity. -/
noncomputable def suzukiCommutatorSum {A : Type*} [NormedRing A] (a b : A) : ℝ :=
  47 / 10000 * ‖⁅a, ⁅a, ⁅a, ⁅b, a⁆⁆⁆⁆‖ + 57 / 10000 * ‖⁅a, ⁅a, ⁅b, ⁅b, a⁆⁆⁆⁆‖ +
  46 / 10000 * ‖⁅a, ⁅b, ⁅a, ⁅b, a⁆⁆⁆⁆‖ + 74 / 10000 * ‖⁅a, ⁅b, ⁅b, ⁅b, a⁆⁆⁆⁆‖ +
  97 / 10000 * ‖⁅b, ⁅a, ⁅a, ⁅b, a⁆⁆⁆⁆‖ + 97 / 10000 * ‖⁅b, ⁅a, ⁅b, ⁅b, a⁆⁆⁆⁆‖ +
  173 / 10000 * ‖⁅b, ⁅b, ⁅a, ⁅b, a⁆⁆⁆⁆‖ + 284 / 10000 * ‖⁅b, ⁅b, ⁅b, ⁅b, a⁆⁆⁆⁆‖

variable {A : Type*} [NormedRing A] [CompleteSpace A]

/-- The generator version admits every real step, with an absolute fifth power. -/
theorem suzukiCommutatorBound_broader_scope [NormedAlgebra ℝ A]
    [StarRing A] [CStarRing A] [StarModule ℝ A] (a b : A)
    (ha : star a = -a) (hb : star b = -b) (h : ℝ) :
    let u := 1 / (4 - (4 : ℝ) ^ ((1 : ℝ) / 3))
    ‖fiveStageStrangProduct a b u h - exp (h • (a + b))‖ ≤ |h| ^ 5 * suzukiCommutatorSum a b := by
  cases ‹NormedAlgebra ℝ A› using NormedAlgebra.real_induction
  have hw : suzukiFourthOrderCommutatorBoundWeight =
      ![47 / 10000, 57 / 10000, 46 / 10000, 74 / 10000,
        97 / 10000, 97 / 10000, 173 / 10000, 284 / 10000] := by
    funext i
    fin_cases i <;> norm_num [suzukiFourthOrderCommutatorBoundWeight]
  have hu : suzukiP = 1 / (4 - (4 : ℝ) ^ ((1 : ℝ) / 3)) := by
    norm_num [suzukiP, suzukiU]
  have hbound := norm_suzukiProduct_sub_exp_le_weighted_of_skewAdjoint a b ha hb h
  rw [hu, Fin.sum_univ_eight, hw] at hbound
  exact hbound

/-- The original Hamiltonian convention and time range of (319). Multiplication
by `-i` changes the generators and leaves each commutator norm unchanged. -/
theorem suzukiCommutatorBound [NormedAlgebra ℂ A] [StarRing A] [CStarRing A]
    [StarModule ℝ A] [StarModule ℂ A] (a b : A) (ha : star a = a) (hb : star b = b)
    (t : ℝ) (ht : 0 ≤ t) :
    let u := 1 / (4 - (4 : ℝ) ^ ((1 : ℝ) / 3))
    let S₂ := fun c => strangBlock ((-Complex.I) • a) ((-Complex.I) • b) c t
    ‖S₂ u ^ 2 * S₂ (1 - 4 * u) * S₂ u ^ 2 - exp (t • ((-Complex.I) • (a + b)))‖ ≤
      t ^ 5 * suzukiCommutatorSum a b := by
  have h := suzukiCommutatorBound_broader_scope ((-Complex.I) • a) ((-Complex.I) • b)
    (by simp [StarModule.star_smul, ha]) (by simp [StarModule.star_smul, hb]) t
  simpa only [suzukiCommutatorSum, fiveStageStrangProduct_eq_strangBlock_prod, abs_of_nonneg ht,
    smul_lie, lie_smul, norm_smul, norm_neg, Complex.norm_I, one_mul, smul_add, pow_two,
    mul_assoc] using h

variable [NormedAlgebra ℚ A]

/-- Theorem 3.2, (3.9)–(3.11). The norm encloses the *sum* of the two
transported terms. The paper's positive times use the library result at `t ≥ 0`. -/
theorem suzukiRefinedBound [StarRing A] [CStarRing A] [StarModule ℝ A] (a b : A)
    (ha : star a = -a) (hb : star b = -b) (t : ℝ) (ht : 0 < t)
    (r : ℕ) (hr : 1 ≤ r) :
    let h := t / r
    let G := a + b
    let S := fiveStageStrangProduct a b suzukiP h
    let Λ := h ^ 4 • midpointConjugationIntegral G (suzukiQuinticTerm a b suzukiP) r h +
      h ^ 6 • midpointConjugationIntegral G (suzukiCenteredSepticTerm a b suzukiP) r h
    let ℓ := ‖suzukiQuinticTerm a b suzukiP‖
    let μ := ‖suzukiDefectSepticTerm a b suzukiP‖
    let C := suzukiNonicConstant a b suzukiP
    let D := suzukiCenteredNonicConstant a b suzukiP
    let δ := h ^ 5 * ℓ + h ^ 7 * μ + h ^ 9 * C
    let η := h ^ 9 * D + 1 / 2 * h ^ 10 * ℓ ^ 2 + h ^ 12 * ℓ * μ +
      h ^ 14 / 14 * (5 * ℓ * C + 7 * μ ^ 2) + 7 / 16 * h ^ 16 * μ * C
    let R := (r : ℝ) * η + (r : ℝ) * ((r : ℝ) - 1) / 2 * δ ^ 2
    ‖exp ((-t) • G) * S ^ r - 1 - Λ‖ ≤ R ∧
      |‖S ^ r - exp (t • G)‖ - ‖Λ‖| ≤ R :=
  ⟨norm_suzukiProduct_pow_sub_septic_midpoint_le_of_skewAdjoint a b ha hb t ht.le r hr,
   abs_norm_suzukiProduct_pow_error_sub_septic_midpoint_le_of_skewAdjoint a b ha hb t ht.le r hr⟩

/-- The explicit remainder in (3.11) itself is eighth order at fixed positive time. -/
theorem suzukiRefinedRate (a b : A) (t : ℝ) (ht : 0 < t) :
    (fun r : ℕ => suzukiSepticGlobalRemainder a b suzukiP (t / r) r)
      =O[atTop] (fun r : ℕ => (t / r) ^ 8) := by
  have h := isBigO_septicGlobalRemainder (suzukiCenteredNonicConstant a b suzukiP)
    (norm_nonneg (suzukiQuinticTerm a b suzukiP)) (norm_nonneg (suzukiDefectSepticTerm a b suzukiP))
    (suzukiNonicConstant_nonneg a b suzukiP) (suzukiCenteredNonicConstant_nonneg a b suzukiP) ht.le
  simpa only [div_eq_mul_inv, mul_pow, suzukiSepticGlobalRemainder] using
    h.const_mul_right (pow_ne_zero 8 ht.ne')

end Suzuki

end FQFP.Audit
