/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.ODE.TimeOrderedExp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Differentiating a time-ordered exponential in a parameter

Duhamel's difference identity and a continuous divided difference of the generator
give the parameter derivative at fixed real integration endpoints.
-/

@[expose] public noncomputable section

namespace TrotterError

open Filter Set MeasureTheory
open scoped Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A]
  [CompleteSpace A] [NormOneClass A]

/-- Real scalar structure for the parameter-dependent interval integral. -/
local instance parameterRealAlgebra : NormedAlgebra ℝ A := .restrictScalars ℝ ℂ A

/-- Continuity with respect to both a continuous generator parameter and the terminal clock. -/
theorem continuous_timeOrderedExp_parameter {X : Type*} [TopologicalSpace X]
    (G : X → ℝ → A) (hc : Continuous G.uncurry) (a : ℝ) :
    Continuous (fun p : X × ℝ ↦ timeOrderedExp (G p.1) a p.2) := by
  have hG x : Continuous (G x) := hc.comp (continuous_const.prodMk continuous_id)
  rw [continuous_iff_continuousAt]
  rintro ⟨x, b⟩
  let U (p : X × ℝ) := timeOrderedExp (G p.1) a p.2
  let V (p : X × ℝ) := timeOrderedExp (G x) a p.2
  have hV := continuous_timeOrderedExp (G x) (hG x) a
  rw [NormedAlgebra.ext_real (normedAlgebraReal A) parameterRealAlgebra] at hV
  have hd : Continuous (fun p : X × ℝ ↦ ∫ t in a..p.2, ‖G p.1 t - G x t‖) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
      (f := fun y t ↦ ‖G y t - G x t‖) (hc.sub ((hG x).comp continuous_snd)).norm
  have hs : Continuous (fun p : X × ℝ ↦ ∫ t in a..p.2, ‖G p.1 t‖ + ‖G x t‖) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
      (f := fun y t ↦ ‖G y t‖ + ‖G x t‖) (hc.norm.add ((hG x).norm.comp continuous_snd))
  have hlim := (hd.abs.mul hs.abs.rexp).tendsto (x, b)
  change Tendsto _ _ (𝓝 (|∫ t in a..b, ‖G x t - G x t‖| * _)) at hlim
  simp only [sub_self, norm_zero, intervalIntegral.integral_zero, abs_zero, zero_mul] at hlim
  have hdiff : Tendsto (fun p ↦ U p - V p) (𝓝 (x, b)) (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    apply Eventually.of_forall
    intro p
    have hh := timeOrderedExp_dist_le (G p.1) (G x) (hG _) (hG _) a p.2
    rw [NormedAlgebra.ext_real (normedAlgebraReal A) parameterRealAlgebra] at hh
    exact hh
  have hv : Tendsto V (𝓝 (x, b)) (𝓝 (V (x, b))) := (hV.comp continuous_snd).tendsto _
  change Tendsto U (𝓝 (x, b)) (𝓝 (V (x, b)))
  simpa only [sub_add_cancel, zero_add] using hdiff.add hv

/-- The parameter derivative is a single insertion between two forward propagators. -/
theorem hasDerivAt_timeOrderedExp_parameter (G D : ℂ → ℝ → A)
    (hc : Continuous G.uncurry) (hD : Continuous D.uncurry)
    (hd : ∀ z t, HasDerivAt (fun w ↦ G w t) (D z t) z) (a b : ℝ) (z : ℂ) :
    HasDerivAt (fun w ↦ timeOrderedExp (G w) a b)
      (∫ t in a..b, timeOrderedExp (G z) t b * D z t * timeOrderedExp (G z) a t) z := by
  let Q (w : ℂ) (t : ℝ) := ∫ v in (0 : ℝ)..1, D (z + v * (w - z)) t
  have hQ : Continuous Q.uncurry := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (a₀ := 0) (b₀ := 1)
    exact hD.comp (Continuous.prodMk (continuous_const.add
      ((Complex.continuous_ofReal.comp continuous_snd).mul
        ((continuous_fst.comp continuous_fst).sub continuous_const)))
      (continuous_snd.comp continuous_fst))
  have he (w : ℂ) (t : ℝ) : (w - z) • Q w t = G w t - G z t := by
    dsimp only [Q]
    rw [← intervalIntegral.integral_smul]
    have hder (v : ℝ) : HasDerivAt (fun x : ℝ ↦ G (z + x * (w - z)) t)
        ((w - z) • D (z + v * (w - z)) t) v := by
      have hh : HasDerivAt (fun x : ℂ ↦ z + x * (w - z)) (w - z) (v : ℂ) := by
        simpa using (((hasDerivAt_id (v : ℂ)).mul_const (w - z)).const_add z)
      have hd' := (hd (z + v * (w - z)) t).scomp (v : ℂ) hh
      simpa [Function.comp_def] using!
        (hd'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt v Complex.ofRealCLM.hasDerivAt
    have hcont : Continuous (fun x : ℝ ↦ D (z + x * (w - z)) t) :=
      hD.comp ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).prodMk
        continuous_const)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hder v)
      ((hcont.const_smul _).intervalIntegrable 0 1)
  have hcG w : Continuous (G w) := hc.comp (continuous_const.prodMk continuous_id)
  have hlo := continuous_timeOrderedExp_lower (G z) (hcG z) b
  rw [NormedAlgebra.ext_real (normedAlgebraReal A) parameterRealAlgebra] at hlo
  let I (w : ℂ) := ∫ t in a..b, timeOrderedExp (G z) t b * Q w t * timeOrderedExp (G w) a t
  have hcI : Continuous I :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((hlo.comp continuous_snd).mul hQ).mul (continuous_timeOrderedExp_parameter G hc a)) a b
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hlim := hcI.continuousAt.continuousWithinAt (x := z) (s := {z}ᶜ)
  have hIz : I z = ∫ t in a..b, timeOrderedExp (G z) t b * D z t * timeOrderedExp (G z) a t := by
    simp [I, Q]
  rw [← hIz]
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  change w ≠ z at hw
  have hh := timeOrderedExp_sub (G w) (G z) (hcG w) (hcG z) a b
  rw [NormedAlgebra.ext_real (normedAlgebraReal A) parameterRealAlgebra] at hh
  rw [slope_def_module, hh]
  simp_rw [← he w, mul_smul_comm, smul_mul_assoc]
  rw [intervalIntegral.integral_smul, inv_smul_smul₀ (sub_ne_zero.mpr hw)]

/-- If part of the generator derivative is the clock derivative of a commuting
field vanishing at the initial endpoint, its insertion is exactly a terminal value.
The remaining insertion is conjugated by the propagator to the terminal endpoint. -/
theorem deriv_timeOrderedExp_mul_reverse (G D : ℂ → ℝ → A)
    (hc : Continuous G.uncurry) (hD : Continuous D.uncurry)
    (hd : ∀ z t, HasDerivAt (fun w ↦ G w t) (D z t) z) (a b : ℝ) (z : ℂ)
    (V B : ℝ → A) (hB : Continuous B) (hV : ∀ t, HasDerivAt V (D z t - B t) t)
    (ha : V a = 0) (hcomm : ∀ t, V t * G z t = G z t * V t) :
    deriv (fun w ↦ timeOrderedExp (G w) a b) z * timeOrderedExp (G z) b a =
      V b + ∫ t in a..b, timeOrderedExp (G z) t b * B t * timeOrderedExp (G z) b t := by
  let U := timeOrderedExp (G z)
  have hcG : Continuous (G z) := hc.comp (continuous_const.prodMk continuous_id)
  have hcD : Continuous (D z) := hD.comp (continuous_const.prodMk continuous_id)
  have hl := continuous_timeOrderedExp_lower (G z) hcG b
  have hu := continuous_timeOrderedExp (G z) hcG
  have hdl := timeOrderedExp_hasDerivAt_lower (G z) hcG
  have hdu := timeOrderedExp_hasDerivAt (G z) hcG
  have hm := timeOrderedExp_mul (G z) hcG
  rw [NormedAlgebra.ext_real (normedAlgebraReal A) parameterRealAlgebra] at hl hu hdl hdu hm
  let T (f : ℝ → A) (t : ℝ) := U t b * f t * U b t
  have hT {f : ℝ → A} (hf : Continuous f) : Continuous (T f) := (hl.mul hf).mul (hu b)
  have hder t : HasDerivAt (T V) (T (fun v ↦ D z v - B v) t) t := by
    apply (((hdl t b).mul (hV t)).mul (hdu b t)).congr_deriv
    dsimp only [T, U]
    simp only [Pi.mul_apply, add_mul, neg_mul, mul_assoc, ← hcomm t]
    noncomm_ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hder t)
    ((hT (hcD.sub hB)).intervalIntegrable a b)
  have h0 : T V a = 0 := by simp [T, ha]
  have h1 : T V b = V b := by simp [T, U, timeOrderedExp_initial]
  rw [h0, h1, sub_zero] at he
  rw [(hasDerivAt_timeOrderedExp_parameter G D hc hD hd a b z).deriv]
  let R := (ContinuousLinearMap.mul ℂ A).flip (U b a)
  have hR := R.intervalIntegral_comp_comm (μ := volume)
    (((hl.mul hcD).mul (hu a)).intervalIntegrable a b)
  simp only [Pi.mul_apply] at hR
  change R _ = _
  rw [← hR]
  change (∫ t in a..b, (U t b * D z t * U a t) * U b a) = V b + ∫ t in a..b, T B t
  have heq t : (U t b * D z t * U a t) * U b a = T (D z) t := by
    change (timeOrderedExp (G z) t b * D z t * timeOrderedExp (G z) a t) *
      timeOrderedExp (G z) b a = _
    rw [mul_assoc, ← hm b a t]
  simp_rw [heq]
  rw [← he]
  have hi : Continuous (T (fun v ↦ D z v - B v)) := hT (hcD.sub hB)
  rw [← intervalIntegral.integral_add (μ := volume) (hi.intervalIntegrable a b)
    ((hT hB).intervalIntegrable a b)]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [T]
  noncomm_ring

end TrotterError
