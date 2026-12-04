/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Superoperator
public import FQFP.CQM.Qudit.State.OperatorNorm
public import FQFP.Analysis.InnerProductSpace.TraceNorm

/-!
# Diamond norm of a superoperator

The reference system is a copy of the input system. The unit ball consists of
all operators of trace norm at most one.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace Qudit

noncomputable section

namespace Operator

variable {H : Qudit}

/-- The trace norm dominates the Hilbert-space operator norm. -/
lemma norm_le_traceNorm (A : Operator H) : ‖A‖ ≤ LinearMap.traceNorm A := by
  change ‖LinearMap.toContinuousLinearMap A‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (LinearMap.traceNorm_nonneg _)
  intro v
  change ‖A v‖ ≤ _
  by_cases hv : A v = 0
  · rw [hv, norm_zero]
    exact mul_nonneg (LinearMap.traceNorm_nonneg _) (norm_nonneg _)
  have h := (LinearMap.traceFunctional A).le_opNorm
    (LinearMap.toContinuousLinearMap (outer v (A v)))
  change ‖(outer v (A v) * A).trace‖ ≤ LinearMap.traceNorm A * _ at h
  rw [Operator.trace, LinearMap.trace_mul_comm, ← Operator.trace, trace_mul_outer,
    inner_self_eq_norm_sq_to_K] at h
  have hout : LinearMap.toContinuousLinearMap (outer v (A v)) =
      InnerProductSpace.rankOne ℂ v (A v) := by
    ext x
    rfl
  rw [hout, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
    InnerProductSpace.norm_rankOne] at h
  rw [pow_two, ← mul_assoc] at h
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp h

end Operator

namespace Superoperator

variable {H K : Qudit}

/-- Extend a superoperator by the identity on the reference system. -/
def amplify (Φ : Superoperator H K) (R : Qudit) : Superoperator (H ⊗ R) (K ⊗ R) :=
  tensor Φ (LinearMap.id : Superoperator R R)

/-- Amplifying a conjugation extends its conjugating operator by the identity. -/
lemma amplify_conjugate (A : Operator H) (R : Qudit) (X : Operator (H ⊗ R)) :
    (conjugate A).amplify R X =
      Operator.tensorOneHom H R A * X * star (Operator.tensorOneHom H R A) := by
  change tensor (conjugate A) LinearMap.id X = _
  rw [← conjugate_id R, ← conjugate_tensor]
  rfl

/-- Amplification is linear in the original superoperator. -/
def amplifyLinear (H K R : Qudit) :
    Superoperator H K →ₗ[ℂ] Superoperator (H ⊗ R) (K ⊗ R) where
  toFun Φ := Φ.amplify R
  map_add' Φ Ψ := by
    apply Operator.tensor_ext
    intro A B
    simp only [amplify, LinearMap.add_apply, tensor_apply]
    simp only [Operator.tensor, ← TensorProduct.mapBilinear_apply, map_add, LinearMap.add_apply]
  map_smul' c Φ := by
    apply Operator.tensor_ext
    intro A B
    simp only [amplify, LinearMap.smul_apply, tensor_apply]
    simp only [Operator.tensor, ← TensorProduct.mapBilinear_apply, map_smul, LinearMap.smul_apply,
      RingHom.id_apply]

/-- The linear amplification map acts by tensoring with the identity. -/
lemma amplifyLinear_apply (Φ : Superoperator H K) (R : Qudit) :
    amplifyLinear H K R Φ = Φ.amplify R := rfl

/-- Amplification commutes with powers under composition. -/
lemma amplify_pow (Φ : Superoperator H H) (R : Qudit) (n : ℕ) :
    (Φ ^ n : Superoperator H H).amplify R = (Φ.amplify R) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact tensor_id_id H R
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change tensor (Φ.comp (Φ ^ n)) (LinearMap.id : Superoperator R R) = _
    rw [← LinearMap.id_comp (LinearMap.id : Superoperator R R), tensor_comp]
    exact congrArg (fun Ψ => (Φ.amplify R).comp Ψ) ih

private def diamondValues (Φ : Superoperator H K) : Set ℝ :=
  (fun X => LinearMap.traceNorm (Φ.amplify H X)) '' {X | LinearMap.traceNorm X ≤ 1}

private lemma diamondValues_nonempty (Φ : Superoperator H K) :
    (diamondValues Φ).Nonempty :=
  ⟨0, 0, by simp [LinearMap.traceNorm_zero], by simp [LinearMap.traceNorm_zero]⟩

private lemma bddAbove_diamondValues (Φ : Superoperator H K) : BddAbove (diamondValues Φ) := by
  let F := (LinearMap.traceFunctionalLinear.comp (Φ.amplify H)).toContinuousLinearMap
  refine ⟨‖F‖, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  exact (F.le_opNorm X).trans
    (mul_le_of_le_one_right (norm_nonneg _) ((Operator.norm_le_traceNorm X).trans hX))

/-- The diamond norm, stabilized on a copy of the input space. -/
def diamondNorm (Φ : Superoperator H K) : ℝ :=
  sSup ((fun X => LinearMap.traceNorm (Φ.amplify H X)) '' {X | LinearMap.traceNorm X ≤ 1})

/-- A uniform amplified trace-norm bound controls the diamond norm. -/
lemma diamondNorm_le (Φ : Superoperator H K) {b : ℝ}
    (h : ∀ X, LinearMap.traceNorm X ≤ 1 → LinearMap.traceNorm (Φ.amplify H X) ≤ b) :
    Φ.diamondNorm ≤ b :=
  csSup_le (diamondValues_nonempty Φ) (by rintro _ ⟨X, hX, rfl⟩; exact h X hX)

/-- The diamond norm bounds the output for every input in the amplified trace-norm unit ball. -/
lemma traceNorm_amplify_le_diamondNorm (Φ : Superoperator H K) (X : Operator (H ⊗ H))
    (hX : LinearMap.traceNorm X ≤ 1) :
    LinearMap.traceNorm (Φ.amplify H X) ≤ Φ.diamondNorm :=
  le_csSup (bddAbove_diamondValues Φ) ⟨X, hX, rfl⟩

/-- Every superoperator has nonnegative diamond norm. -/
lemma diamondNorm_nonneg (Φ : Superoperator H K) : 0 ≤ Φ.diamondNorm := by
  simpa only [map_zero, LinearMap.traceNorm_zero] using
    traceNorm_amplify_le_diamondNorm Φ 0 (by simp [LinearMap.traceNorm_zero])

/-- Zero superoperator error has zero diamond norm. -/
@[simp] lemma diamondNorm_zero (H K : Qudit) :
    (0 : Superoperator H K).diamondNorm = 0 := by
  have h : (0 : Superoperator H K).amplify H = 0 := (amplifyLinear H K H).map_zero
  refine le_antisymm (diamondNorm_le _ ?_) (diamondNorm_nonneg _)
  simp [h, LinearMap.traceNorm_zero]

/-- Negating a superoperator leaves its diamond norm unchanged. -/
@[simp] lemma diamondNorm_neg (Φ : Superoperator H K) :
    (-Φ).diamondNorm = Φ.diamondNorm := by
  have h : (-Φ).amplify H = -(Φ.amplify H) := (amplifyLinear H K H).map_neg _
  simp only [diamondNorm, h, LinearMap.neg_apply, LinearMap.traceNorm_neg]

/-- The diamond norm of a difference is independent of the order of subtraction. -/
lemma diamondNorm_sub_comm (Φ Ψ : Superoperator H K) :
    (Φ - Ψ).diamondNorm = (Ψ - Φ).diamondNorm := by
  rw [← neg_sub Ψ Φ, diamondNorm_neg]

/-- Amplifying a difference acts by subtracting the two amplified outputs. -/
lemma amplify_sub_apply (Φ Ψ : Superoperator H K) (R : Qudit) (X : Operator (H ⊗ R)) :
    (Φ - Ψ).amplify R X = Φ.amplify R X - Ψ.amplify R X := by
  rw [← amplifyLinear_apply, map_sub, LinearMap.sub_apply, amplifyLinear_apply, amplifyLinear_apply]

/-- On a trace-norm ball preserved by two contractions, errors add under repeated composition. -/
lemma traceNorm_pow_sub_pow_le_of_step (Φ Ψ : Superoperator H H) (n : ℕ) {b δ : ℝ}
    (hΦ : ∀ X, LinearMap.traceNorm (Φ X) ≤ LinearMap.traceNorm X)
    (hΨ : ∀ X, LinearMap.traceNorm (Ψ X) ≤ LinearMap.traceNorm X)
    (hstep : ∀ X, LinearMap.traceNorm X ≤ b → LinearMap.traceNorm (Φ X - Ψ X) ≤ δ)
    (X : Operator H) (hX : LinearMap.traceNorm X ≤ b) :
    LinearMap.traceNorm ((Φ ^ n) X - (Ψ ^ n) X) ≤ n * δ := by
  have hball (m : ℕ) : LinearMap.traceNorm ((Ψ ^ m) X) ≤ b := by
    induction m with
    | zero => simpa only [pow_zero, one_apply_eq_self] using hX
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (hΨ _).trans ih
  induction n with
  | zero => simp [LinearMap.traceNorm_zero]
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul]
    let A := (Φ ^ n) X
    let B := (Ψ ^ n) X
    change LinearMap.traceNorm (Φ A - Ψ B) ≤ _
    rw [show Φ A - Ψ B = Φ (A - B) + (Φ B - Ψ B) by rw [map_sub, sub_add_sub_cancel]]
    exact (LinearMap.traceNorm_add_le _ _).trans (add_le_add ((hΦ _).trans ih) (hstep B (hball n)))

/-- For amplified trace-norm contractions, the errors of repeated applications add. -/
lemma diamondNorm_pow_sub_pow_le (Φ Ψ : Superoperator H H) (n : ℕ)
    (hΦ : ∀ X, LinearMap.traceNorm (Φ.amplify H X) ≤ LinearMap.traceNorm X)
    (hΨ : ∀ X, LinearMap.traceNorm (Ψ.amplify H X) ≤ LinearMap.traceNorm X) :
    ((Φ ^ n - Ψ ^ n : Superoperator H H)).diamondNorm ≤
      (n : ℝ) * (Φ - Ψ).diamondNorm := by
  apply diamondNorm_le
  intro X hX
  rw [amplify_sub_apply, amplify_pow, amplify_pow]
  apply traceNorm_pow_sub_pow_le_of_step _ _ n hΦ hΨ _ X hX
  intro Y hY
  rw [← amplify_sub_apply]
  exact traceNorm_amplify_le_diamondNorm _ Y hY

end Superoperator

end

end Qudit
