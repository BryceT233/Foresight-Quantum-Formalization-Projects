/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.RandomUnitary
public import FQFP.CQM.Qudit.Error.DiamondNorm

/-!
# Diamond-norm error of randomized unitary evolution

The mixing bound of Campbell and Hastings, in the form used by Childs, Ostrander
and Su in *Faster quantum simulation by randomization* (Quantum 3, 182, 2019,
Lemma 1), controls the error by the mean operator deviation and the squared
worst branch deviation. The argument works with every finite reference system.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped BigOperators

namespace Qudit.QuantumChannel

noncomputable section

variable {H : Qudit} {ι : Type*} [Fintype ι]

private lemma norm_unitary_le (U : unitary (Operator H)) : ‖U.val‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial (Operator H) with h | h
  · rw [Subsingleton.elim U.val 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_coe_unitary U).le

private lemma traceNorm_sandwich_le {R : Qudit} (A X B : Operator R) {a b : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    LinearMap.traceNorm (A * X * star B) ≤ a * b * LinearMap.traceNorm X := by
  have hleft := LinearMap.traceNorm_mul_le_opNorm A X
  have hright := LinearMap.traceNorm_mul_le_traceNorm (A * X) (star B)
  rw [Operator.norm_toContinuousLinearMap] at hleft
  rw [Operator.norm_toContinuousLinearMap, norm_star] at hright
  calc
    _ ≤ (‖A‖ * LinearMap.traceNorm X) * ‖B‖ :=
      hright.trans (mul_le_mul_of_nonneg_right hleft (norm_nonneg _))
    _ = ‖A‖ * ‖B‖ * LinearMap.traceNorm X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
      (LinearMap.traceNorm_nonneg _)

private lemma amplify_randomUnitary (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (U : ι → unitary (Operator H)) (R : Qudit) (X : Operator (H ⊗ R)) :
    (randomUnitary p hp hs U).toSuperoperator.amplify R X =
      ∑ i, (p i : ℂ) • (Operator.tensorOneHom H R (U i).val * X *
        star (Operator.tensorOneHom H R (U i).val)) := by
  rw [← Superoperator.amplifyLinear_apply, toSuperoperator_randomUnitary, map_sum,
    LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, Superoperator.amplifyLinear_apply, ofUnitary,
    Superoperator.amplify_conjugate]

/-- Every amplification of a unitary channel contracts the trace norm on all operators. -/
lemma traceNorm_amplify_ofUnitary_le (V : unitary (Operator H)) (R : Qudit)
    (X : Operator (H ⊗ R)) :
    LinearMap.traceNorm ((ofUnitary V).toSuperoperator.amplify R X) ≤ LinearMap.traceNorm X := by
  have h := (Operator.norm_tensorOneHom_le R V.val).trans (norm_unitary_le V)
  simpa only [ofUnitary, Superoperator.amplify_conjugate, mul_one, one_mul] using
    traceNorm_sandwich_le _ X _ h h

/-- The diamond distance of unitary channels is at most twice the operator distance. -/
theorem diamondNorm_ofUnitary_sub_le (U V : unitary (Operator H)) :
    ((ofUnitary U).toSuperoperator - (ofUnitary V).toSuperoperator).diamondNorm ≤
      2 * ‖U.val - V.val‖ := by
  apply Superoperator.diamondNorm_le
  intro X hX
  let R := H
  let T := Operator.tensorOneHom H R
  have hU : ‖T U.val‖ ≤ 1 := (Operator.norm_tensorOneHom_le R _).trans (norm_unitary_le U)
  have hV : ‖T V.val‖ ≤ 1 := (Operator.norm_tensorOneHom_le R _).trans (norm_unitary_le V)
  have hD : ‖T U.val - T V.val‖ ≤ ‖U.val - V.val‖ := by
    rw [← map_sub]
    exact Operator.norm_tensorOneHom_le R _
  rw [← Superoperator.amplifyLinear_apply, map_sub, LinearMap.sub_apply,
    Superoperator.amplifyLinear_apply, Superoperator.amplifyLinear_apply]
  change LinearMap.traceNorm ((Superoperator.conjugate U.val).amplify R X -
    (Superoperator.conjugate V.val).amplify R X) ≤ _
  rw [Superoperator.amplify_conjugate, Superoperator.amplify_conjugate, show
    T U.val * X * star (T U.val) - T V.val * X * star (T V.val) =
      (T U.val - T V.val) * X * star (T U.val) +
        T V.val * X * star (T U.val - T V.val) by rw [star_sub]; noncomm_ring]
  calc
    _ ≤ (2 * ‖U.val - V.val‖) * LinearMap.traceNorm X := by
      refine (LinearMap.traceNorm_add_le _ _).trans ?_
      simpa only [one_mul, mul_one, two_mul, add_mul] using
        add_le_add (traceNorm_sandwich_le _ X _ hD hU) (traceNorm_sandwich_le _ X _ hV hD)
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hX

/-- Every amplification of a random unitary channel contracts the trace norm. -/
lemma traceNorm_amplify_randomUnitary_le (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (U : ι → unitary (Operator H)) (R : Qudit) (X : Operator (H ⊗ R)) :
    LinearMap.traceNorm ((randomUnitary p hp hs U).toSuperoperator.amplify R X) ≤
      LinearMap.traceNorm X := by
  rw [amplify_randomUnitary]
  apply LinearMap.traceNorm_weighted_sum_le p hp hs
  intro i
  simpa only [ofUnitary, Superoperator.amplify_conjugate] using
    traceNorm_amplify_ofUnitary_le (U i) R X

private lemma sum_smul_one (p : ι → ℝ) (hs : ∑ i, p i = 1) (X : Operator H) :
    ∑ i, (p i : ℂ) • X = X := by
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_smul]

private lemma mixing_expansion (p : ι → ℝ) (hs : ∑ i, p i = 1)
    (U : ι → Operator H) (V X : Operator H) :
    (∑ i, (p i : ℂ) • (U i * X * star (U i))) - V * X * star V =
      (∑ i, (p i : ℂ) • (U i - V)) * X * star V +
        V * X * star (∑ i, (p i : ℂ) • (U i - V)) +
        ∑ i, (p i : ℂ) • ((U i - V) * X * star (U i - V)) := by
  let D i := U i - V
  have hu (i : ι) : U i = D i + V := (sub_add_cancel _ _).symm
  calc
    _ = (∑ i, (p i : ℂ) •
        (D i * X * star V + V * X * star (D i) + D i * X * star (D i) + V * X * star V)) -
        V * X * star V := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [hu i, star_add]
      noncomm_ring
    _ = _ := by
      simp only [smul_add, Finset.sum_add_distrib, sum_smul_one p hs, add_sub_cancel_right]
      congr 2
      · simp only [D, ← smul_mul_assoc, ← Finset.sum_mul]
      · simp only [D, star_sum, star_smul, Complex.star_def, Complex.conj_ofReal,
          ← mul_smul_comm, ← Finset.mul_sum]

/-- The pointwise mixing bound holds for every reference system and every input operator. -/
lemma traceNorm_amplify_randomUnitary_sub_le
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (U : ι → unitary (Operator H)) (V : unitary (Operator H)) {a b : ℝ}
    (ha : ∀ i, ‖(U i).val - V.val‖ ≤ a)
    (hb : ‖(∑ i, (p i : ℂ) • (U i).val) - V.val‖ ≤ b)
    (R : Qudit) (X : Operator (H ⊗ R)) :
    LinearMap.traceNorm
        (((randomUnitary p hp hs U).toSuperoperator - (ofUnitary V).toSuperoperator).amplify R X) ≤
      (a ^ 2 + 2 * b) * LinearMap.traceNorm X := by
  let T := Operator.tensorOneHom H R
  let D i := T (U i).val - T V.val
  let M := ∑ i, (p i : ℂ) • D i
  have hV : ‖T V.val‖ ≤ 1 := (Operator.norm_tensorOneHom_le R V.val).trans (norm_unitary_le V)
  have hD (i : ι) : ‖D i‖ ≤ a := by
    rw [show D i = T ((U i).val - V.val) from (map_sub T _ _).symm]
    exact (Operator.norm_tensorOneHom_le R _).trans (ha i)
  have hM : ‖M‖ ≤ b := by
    have h : M = T ((∑ i, (p i : ℂ) • (U i).val) - V.val) := by
      simp only [M, D, map_sub, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib,
        sum_smul_one p hs]
    rw [h]
    exact (Operator.norm_tensorOneHom_le R _).trans hb
  rw [← Superoperator.amplifyLinear_apply, map_sub, LinearMap.sub_apply,
    Superoperator.amplifyLinear_apply, Superoperator.amplifyLinear_apply, amplify_randomUnitary]
  change LinearMap.traceNorm
    ((∑ i, (p i : ℂ) • (T (U i).val * X * star (T (U i).val))) -
      (Superoperator.conjugate V.val).amplify R X) ≤ _
  rw [Superoperator.amplify_conjugate, mixing_expansion p hs]
  change LinearMap.traceNorm
    (M * X * star (T V.val) + T V.val * X * star M +
      ∑ i, (p i : ℂ) • (D i * X * star (D i))) ≤ _
  have hquad := LinearMap.traceNorm_weighted_sum_le p hp hs (fun i => D i * X * star (D i))
    (fun i => traceNorm_sandwich_le _ X _ (hD i) (hD i))
  calc
    _ ≤ _ := (LinearMap.traceNorm_add_le _ _).trans (add_le_add
      ((LinearMap.traceNorm_add_le _ _).trans (add_le_add
        (traceNorm_sandwich_le _ X _ hM hV) (traceNorm_sandwich_le _ X _ hV hM))) hquad)
    _ = _ := by ring

/-- Mixing lemma for finite random unitary channels, with the full diamond norm. -/
theorem diamondNorm_randomUnitary_sub_le
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (U : ι → unitary (Operator H)) (V : unitary (Operator H)) {a b : ℝ}
    (ha : ∀ i, ‖(U i).val - V.val‖ ≤ a)
    (hb : ‖(∑ i, (p i : ℂ) • (U i).val) - V.val‖ ≤ b) :
    ((randomUnitary p hp hs U).toSuperoperator - (ofUnitary V).toSuperoperator).diamondNorm ≤
      a ^ 2 + 2 * b := by
  apply Superoperator.diamondNorm_le
  intro X hX
  exact (traceNorm_amplify_randomUnitary_sub_le p hp hs U V ha hb H X).trans
    (mul_le_of_le_one_right
      (add_nonneg (sq_nonneg a) (mul_nonneg (by norm_num) ((norm_nonneg _).trans hb))) hX)

/-- Independent repetitions accumulate at most the sum of their one-step mixing bounds. -/
theorem diamondNorm_randomUnitary_pow_sub_pow_le
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (U : ι → unitary (Operator H)) (V : unitary (Operator H)) {a b : ℝ}
    (ha : ∀ i, ‖(U i).val - V.val‖ ≤ a)
    (hb : ‖(∑ i, (p i : ℂ) • (U i).val) - V.val‖ ≤ b) (r : ℕ) :
    (((randomUnitary p hp hs U).toSuperoperator ^ r -
      (ofUnitary V).toSuperoperator ^ r) : Superoperator H H).diamondNorm ≤
      (r : ℝ) * (a ^ 2 + 2 * b) :=
  (Superoperator.diamondNorm_pow_sub_pow_le _ _ r
    (traceNorm_amplify_randomUnitary_le p hp hs U H) (traceNorm_amplify_ofUnitary_le V H)).trans
    (mul_le_mul_of_nonneg_left (diamondNorm_randomUnitary_sub_le p hp hs U V ha hb)
      (Nat.cast_nonneg _))

end

end Qudit.QuantumChannel
