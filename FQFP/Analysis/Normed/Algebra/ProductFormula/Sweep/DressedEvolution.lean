/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.FullEvolution
public import FQFP.Analysis.ODE.TimeOrderedParameter

/-!
# Interaction-picture evolution of the sweep correction

The exact remaining physical time dresses each homogeneous correction by
unitary conjugation. At infinite auxiliary time the resulting propagator is the
right-normalized relative evolution used by polygon cancellation.
-/

@[expose] public noncomputable section

namespace TrotterError

open Filter Set NormedSpace
open scoped Topology
attribute [local instance] sweepCellRealAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]

/-- Conjugate a homogeneous clock correction by the exact evolution over the remaining time. -/
def dressedSweepCorrection (H : List A) (n : ℕ) (s : ℝ) : A :=
  let v := (1 - (sweepTime s : ℂ)) • H.sum
  exp v * (sweepCorrection H n).val s * exp (-v)

/-- The dressed generator in the squared auxiliary step. -/
def dressedSweepGenerator (H : List A) (q : ℕ) (z : ℂ) (s : ℝ) : A :=
  ∑ j ∈ Finset.range (q - 1), z ^ (j + 1) • dressedSweepCorrection H (2 * j + 3) s

/-- Continuity of each dressed coefficient on the real clock. -/
theorem continuous_dressedSweepCorrection (H : List A) (n : ℕ) :
    Continuous (dressedSweepCorrection H n) := by
  have hc : Continuous sweepTime := continuous_iff_continuousAt.mpr
    fun t ↦ (hasDerivAt_sweepTime t).continuousAt
  have hv := ((continuous_const (y := (1 : ℂ))).sub (Complex.continuous_ofReal.comp hc)).smul
    (continuous_const (y := H.sum))
  exact ((exp_continuous.comp hv).mul ((sweepCorrection H n).property.continuous.comp
    Complex.continuous_ofReal)).mul (exp_continuous.comp hv.neg)

/-- Dressing preserves skew-adjointness of every homogeneous correction. -/
theorem star_dressedSweepCorrection [StarRing A] [CStarRing A] [StarModule ℂ A]
    (H : List A) (hH : ∀ a ∈ H, star a = -a) {n : ℕ} (hn : 0 < n) (s : ℝ) :
    star (dressedSweepCorrection H n s) = -dressedSweepCorrection H n s := by
  have hsum : star H.sum = -H.sum := by
    induction H with
    | nil => simp
    | cons h l ih =>
      rw [List.sum_cons, star_add, hH h List.mem_cons_self, ih (fun a ha ↦ hH a (by simp [ha]))]
      abel
  simp [dressedSweepCorrection, star_exp, hsum, star_sweepCorrection_real H hH n hn, mul_assoc]

/-- Finite reference evolution on a common cutoff interval, parametrized by the squared step. -/
def dressedSweepEvolution (H : List A) (q : ℕ) (T : ℝ) (z : ℂ) : A :=
  timeOrderedExp (dressedSweepGenerator H q z) 0 T

/-- The finite reference has value one at zero. -/
theorem dressedSweepEvolution_zero (H : List A) (q : ℕ) (T : ℝ) :
    dressedSweepEvolution H q T 0 = 1 := by
  have he : dressedSweepGenerator H q 0 = fun _ ↦ 0 := by
    funext s
    simp [dressedSweepGenerator]
  rw [dressedSweepEvolution, he]
  rw [timeOrderedExp_eq_integral _ continuous_const]
  simp

/-- The finite reference is unitary at real squared steps. -/
theorem dressedSweepEvolution_mem_unitary [StarRing A] [CStarRing A] [StarModule ℂ A]
    [StarModule ℝ A] (H : List A) (hH : ∀ a ∈ H, star a = -a) (q : ℕ) (T t : ℝ) :
    dressedSweepEvolution H q T t ∈ unitary A := by
  apply timeOrderedExp_mem_unitary_of_skewAdjoint
  · exact continuous_finsetSum _ fun j _ ↦ (continuous_dressedSweepCorrection H _).const_smul _
  · intro s
    simp [dressedSweepGenerator, star_smul,
      star_dressedSweepCorrection H hH (by lia : 0 < 2 * _ + 3)]

/-- Holomorphy of the finite reference family in the squared step. -/
theorem differentiable_dressedSweepEvolution [NormOneClass A] (H : List A) (q : ℕ) (T : ℝ) :
    Differentiable ℂ (dressedSweepEvolution H q T) := by
  let D (z : ℂ) (s : ℝ) := ∑ j ∈ Finset.range (q - 1),
    (((j + 1 : ℕ) : ℂ) * z ^ j) • dressedSweepCorrection H (2 * j + 3) s
  have hc : Continuous (dressedSweepGenerator H q).uncurry := by
    unfold dressedSweepGenerator Function.uncurry
    exact continuous_finsetSum _ fun j _ ↦ (continuous_fst.pow _).smul
      ((continuous_dressedSweepCorrection H _).comp continuous_snd)
  have hd : Continuous D.uncurry := continuous_finsetSum _ fun j _ ↦
    (continuous_const.mul (continuous_fst.pow _)).smul
      ((continuous_dressedSweepCorrection H _).comp continuous_snd)
  intro z
  have hh := hasDerivAt_timeOrderedExp_parameter (dressedSweepGenerator H q) D hc hd
    (fun z s ↦ HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pow (j + 1) z).smul_const _) 0 T z
  rw [NormedAlgebra.ext_real (parameterRealAlgebra (A := A)) sweepCellRealAlgebra] at hh
  exact hh.differentiableAt

private theorem exp_add_smul (x : A) (v w : ℂ) :
    exp (v • x) * exp (w • x) = exp ((v + w) • x) := by
  rw [← exp_add_of_commute (((Commute.refl x).smul_left v).smul_right w), ← add_smul]

open scoped RealScalar in
private theorem timeOrderedExp_mul_conj {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    [CompleteSpace B] (F : ℝ → B) (hF : Continuous F) (u v : B) (hu : u * v = 1)
    (hv : v * u = 1) (t : ℝ) :
    timeOrderedExp (fun s ↦ u * F s * v) 0 t = u * timeOrderedExp F 0 t * v := by
  have hc := ((continuous_const (y := u)).mul hF).mul (continuous_const (y := v))
  have hd (s : ℝ) := (((timeOrderedExp_hasDerivAt F hF 0 s).const_mul u).mul_const v)
  apply congrFun (ode_solution_unique _ hc (timeOrderedExp_hasDerivAt _ hc 0) _ 0 _) t
  · intro s
    apply (hd s).congr_deriv
    simp only [Pi.mul_apply, mul_assoc]
    rw [← mul_assoc v u, hv, one_mul]
  · simp [timeOrderedExp_initial, hu]

/-- On taking the common cutoff to infinity the dressed propagator converges
to the same relative operator as the original comparison evolution. -/
theorem tendsto_dressedSweepEvolution [StarRing A] [CStarRing A] [StarModule ℂ A] [StarModule ℝ A]
    (H : List A) (hH : ∀ a ∈ H, star a = -a) (q : ℕ) (z : ℂ) :
    Tendsto (fun T ↦ dressedSweepEvolution H q T (z ^ 2)) atTop
      (𝓝 (sweepRelativeEvolution H q (z ^ 2))) := by
  let L (s : ℝ) := sweepDensity s • H.sum
  let B (s : ℝ) := ∑ j ∈ Finset.range (q - 1),
    (z ^ 2) ^ (j + 1) • (sweepCorrection H (2 * j + 3)).val s
  let E := timeOrderedExp L
  let V := fun t ↦ timeOrderedExp (fun s ↦ E s 0 * B s * E 0 s) 0 t
  let U := exp H.sum
  let Ui := exp (-H.sum)
  have hL : Continuous L := (differentiable_sweepDensity.continuous.comp
    Complex.continuous_ofReal).smul continuous_const
  have hB : Continuous B := continuous_finsetSum _ fun j _ ↦
    ((sweepCorrection H _).property.continuous.comp Complex.continuous_ofReal).const_smul _
  have hV := ((continuous_timeOrderedExp_lower L hL 0).mul hB).mul
    (continuous_timeOrderedExp L hL 0)
  have hE (s : ℝ) : U * E s 0 = exp ((1 - (sweepTime s : ℂ)) • H.sum) := by
    rw [show E s 0 = _ from timeOrderedExp_sweepClockPotential H.sum s 0]
    change exp H.sum * _ = _
    conv_lhs => arg 1; rw [← one_smul ℂ H.sum]
    rw [exp_add_smul, sweepTime_zero, zero_sub, Complex.ofReal_neg, sub_eq_add_neg]
  have hEi (s : ℝ) : E 0 s * Ui = exp (-((1 - (sweepTime s : ℂ)) • H.sum)) := by
    rw [show E 0 s = _ from timeOrderedExp_sweepClockPotential H.sum 0 s]
    change _ * exp (-H.sum) = _
    conv_lhs => arg 2; rw [← neg_one_smul ℂ H.sum]
    rw [exp_add_smul, sweepTime_zero, sub_zero, ← neg_smul, neg_sub, sub_eq_add_neg]
  have hi : Ui * U = 1 := exp_neg_mul_self _
  have hu : U * Ui = 1 := exp_mul_neg_self _
  have heq (s : ℝ) : dressedSweepGenerator H q (z ^ 2) s =
      U * (E s 0 * B s * E 0 s) * Ui := by
    rw [← mul_assoc U, ← mul_assoc U, mul_assoc _ (E 0 s), hE, hEi]
    simp only [B, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      dressedSweepGenerator, dressedSweepCorrection]
  have hsol (t : ℝ) : dressedSweepEvolution H q t (z ^ 2) = U * V t * Ui := by
    rw [dressedSweepEvolution, funext heq]
    exact timeOrderedExp_mul_conj _ hV _ _ hu hi t
  have hlim := tendsto_sweepFullEvolution H q z
  have hLV (t : ℝ) : E 0 t * V t =
      timeOrderedExp (fun s ↦ sweepComparisonGenerator H q s z) 0 t := by
    rw [← show (fun s ↦ L s + B s) = _ from funext (fun s ↦ sweepSquaredGenerator_sq H q s z)]
    exact (timeOrderedExp_interaction_picture L B hL hB t).symm
  have he (t : ℝ) : dressedSweepEvolution H q t (z ^ 2) =
      exp ((1 - (sweepTime t : ℂ)) • H.sum) *
        timeOrderedExp (fun s ↦ sweepComparisonGenerator H q s z) 0 t * Ui := by
    rw [hsol, ← hLV, ← hE]
    have hei : E t 0 * E 0 t = 1 := timeOrderedExp_mul_inv_self L hL t 0
    simp only [mul_assoc]
    rw [← mul_assoc (E t 0) (E 0 t), hei, one_mul]
  have htime : Tendsto (fun t ↦ (1 - (sweepTime t : ℂ))) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right atTop (1 : ℝ)
      (tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop))
    simpa [sweepTime, Function.comp_def, sub_eq_add_neg, add_comm] using
      (Complex.continuous_ofReal.tendsto 0).comp hh
  have hU := sweepFullEvolution_mem_unitary H hH q 0
  simp only [Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), sweepFullEvolution_zero] at hU
  have hs : Ui = star U := by
    calc
      Ui = Ui * (U * star U) := by rw [Unitary.mul_star_self_of_mem hU, mul_one]
      _ = star U := by rw [← mul_assoc, hi, one_mul]
  simp_rw [he, hs]
  simpa only [Function.comp_apply, sweepRelativeEvolution, hs, zero_smul, exp_zero,
    one_mul, U] using
    (((exp_continuous.tendsto _).comp (htime.smul_const H.sum)).mul hlim).mul_const Ui

end TrotterError
