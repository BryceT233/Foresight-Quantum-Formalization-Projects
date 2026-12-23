/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Clock.Evolution
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Basic
public import FQFP.Analysis.Normed.Algebra.ExponentialCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Characteristics of the physical Strang stages

Following the clock backwards from the terminal point exactly reproduces the
physical Strang step with the difference of the two physical times as its width.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A]

/-- Pull a state along one clock characteristic, including its physical exponential. -/
def sweepStageAction (p : ℚ × A) (h : ℝ) (v : ℝ → A) (z : ℝ) : A :=
  let u := z + (p.1 : ℝ) * h
  let τ := if p.1 = 0 then h * (sweepDensity z).re else (sweepTime u - sweepTime z) / p.1
  exp (τ • p.2) * v u

/-- Composition of clock characteristics in operator product order. -/
def sweepStageProduct (l : List (ℚ × A)) (h : ℝ) (v : ℝ → A) : ℝ → A :=
  l.foldr (fun p ↦ sweepStageAction p h) v

private theorem sweepStageProduct_strang (l : List A) (b : ℚ) (hb : b ≠ 0)
    (h : ℝ) (v : ℝ → A) (z : ℝ) :
    sweepStageProduct (strangClockStages b l) h v z =
      suzuki2 l.get ((sweepTime (z + b * h) - sweepTime z) / b) * v (z + b * h) := by
  match l with
  | [] => simp [sweepStageProduct, strangClockStages, sweepStageAction, suzuki2, hb]
  | [x] =>
    simp [sweepStageProduct, strangClockStages, sweepStageAction, suzuki2, hb,
      ← NormedSpace.exp_add_smul]
  | x :: y :: l =>
    let c := (sweepTime (z + b * h) - sweepTime z) / b
    let a : ℚ × A := (b, (2 : ℚ)⁻¹ • x)
    have ih := sweepStageProduct_strang (y :: l) (-b) (neg_ne_zero.mpr hb) h
      (sweepStageAction a h v) (z + b * h)
    have hz : z + (b : ℝ) * h + ((-b : ℚ) : ℝ) * h = z := by push_cast; ring
    rw [hz] at ih
    have hc : (sweepTime z - sweepTime (z + b * h)) / ((-b : ℚ) : ℝ) = c := by
      dsimp [c]; push_cast; ring
    rw [hc] at ih
    have hhalf : c • ((2 : ℚ)⁻¹ • x) = (c / 2) • x := by
      rw [← Rat.cast_smul_eq_qsmul ℝ, smul_smul]
      push_cast
      congr 1
    change sweepStageAction a h (sweepStageProduct
      (strangClockStages (-b) (y :: l) ++ [a]) h v) z = _
    rw [show sweepStageProduct (strangClockStages (-b) (y :: l) ++ [a]) h v =
      sweepStageProduct (strangClockStages (-b) (y :: l)) h (sweepStageAction a h v) from
        List.foldr_append ..]
    simp only [sweepStageAction, a, hb, ite_false] at ih ⊢
    change exp (c • ((2 : ℚ)⁻¹ • x)) * _ = _
    rw [ih, hhalf]
    change _ = (exp ((c / 2) • x) * suzuki2 (y :: l).get c * exp ((c / 2) • x)) * _
    simp [c, mul_assoc]

/-- With negative unit speed the cell ends at `s + h` and reads the initial state at `s`. -/
theorem sweepStageProduct_eq_suzuki2 {m : ℕ} (H : Fin m → A) (h : ℝ) (v : ℝ → A) (s : ℝ) :
    sweepStageProduct (strangClockStages (-1) (List.ofFn H)) h v (s + h) =
      suzuki2 H (sweepTime (s + h) - sweepTime s) * v s := by
  have hc {k m : ℕ} (e : k = m) (G : Fin m → A) (t : ℝ) :
      suzuki2 (G ∘ Fin.cast e) t = suzuki2 G t := by subst m; rfl
  have he : (List.ofFn H).get = H ∘ Fin.cast (List.length_ofFn (f := H)) :=
    funext (List.get_ofFn H)
  have hh := sweepStageProduct_strang (List.ofFn H) (-1) (by decide) h v (s + h)
  simpa [he, hc, div_neg, neg_sub] using hh

section ComplexClock

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [NormedAlgebra ℚ B] [CompleteSpace B]

attribute [local instance] clockRealAlgebra

/-- Differentiation in the duration of a physical stage applies its clock field
to the incoming state, at every initial and terminal time. -/
theorem hasDerivAt_sweepStageAction (b : ℚ) (hb : b ≠ 0) (x : B)
    (v : entireClockAlgebra B) (z h : ℝ) :
    HasDerivAt (fun t ↦ sweepStageAction (b, x) t (fun s : ℝ ↦ v.val s) z)
      (sweepStageAction (b, x) h (fun s : ℝ ↦
        (clockField (clockDerivative B) b (sweepClockPotential x) v).val s) z) h := by
  let u := z + (b : ℝ) * h
  let τ := (sweepTime u - sweepTime z) / b
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hu : HasDerivAt (fun t : ℝ ↦ z + (b : ℝ) * t) (b : ℝ) h := by
    simpa using ((hasDerivAt_id h).const_mul (b : ℝ)).const_add z
  have hτ : HasDerivAt (fun t : ℝ ↦ (sweepTime (z + b * t) - sweepTime z) / b)
      (sweepDensity u).re h := by
    simpa [Function.comp_def, u, hb', mul_div_cancel_right₀] using
      ((((hasDerivAt_sweepTime u).comp h hu).sub_const (sweepTime z)).div_const (b : ℝ))
  have he := (hasDerivAt_exp_smul_const x τ).scomp h hτ
  have hv := (hasDerivAt_clockState_real v u).scomp h hu
  have hprod := he.mul hv
  have hg : ((sweepDensity u).re : ℂ) = sweepDensity u := by
    have hh : sweepDensity u = ((Real.exp (1 + u - Real.exp u) : ℝ) : ℂ) := by simp [sweepDensity]
    rw [hh, Complex.ofReal_re]
  convert hprod using 1
  · funext t
    simp [sweepStageAction, hb, Function.comp_def]
  · simp only [sweepStageAction, hb, ite_false, Function.comp_apply]
    change exp (τ • x) * ((b • (clockDerivative B v).val u) + (sweepDensity u • x) * v.val u) =
      (sweepDensity u).re • (exp (τ • x) * x) * v.val u +
        exp (τ • x) * ((b : ℝ) • (clockDerivative B v).val u)
    have hgr (a : B) : (sweepDensity u).re • a = sweepDensity u • a := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact congrArg (· • a) hg
    rw [mul_add, hgr, ← Rat.cast_smul_eq_qsmul ℝ]
    simp [mul_assoc, add_comm]

/-- Repeated duration derivatives of a physical factor are powers of its clock field. -/
theorem iteratedDeriv_sweepStageAction (b : ℚ) (hb : b ≠ 0) (x : B)
    (v : entireClockAlgebra B) (z : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t ↦ sweepStageAction (b, x) t (fun s : ℝ ↦ v.val s) z) =
      fun t ↦ sweepStageAction (b, x) t
        (fun s : ℝ ↦ ((clockField (clockDerivative B) b (sweepClockPotential x) ^ n) v).val s)
        z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, pow_succ', mul_apply_eq_comp]
    exact funext fun h ↦ (hasDerivAt_sweepStageAction b hb x _ z h).deriv

/-- Taylor data of an individual physical characteristic at duration zero. -/
theorem iteratedDeriv_sweepStageAction_zero (b : ℚ) (hb : b ≠ 0) (x : B)
    (v : entireClockAlgebra B) (z : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t ↦ sweepStageAction (b, x) t (fun s : ℝ ↦ v.val s) z) 0 =
      ((clockField (clockDerivative B) b (sweepClockPotential x) ^ n) v).val z := by
  rw [iteratedDeriv_sweepStageAction b hb]
  simp [sweepStageAction, hb]

end ComplexClock

end TrotterError
