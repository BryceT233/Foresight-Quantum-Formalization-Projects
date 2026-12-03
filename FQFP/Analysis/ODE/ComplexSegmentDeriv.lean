/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.ODE.ComplexSegment
public import FQFP.Analysis.ODE.TimeOrderedParameter
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Logarithmic derivative along a moving complex segment

The first coordinate of the field is the step parameter, and the second is the
complex clock. The endpoint term accounts for the clock derivative; the insertion
only involves the partial derivative with respect to the step.
-/

@[expose] public noncomputable section

namespace TrotterError

open MeasureTheory
attribute [local instance] parameterRealAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A]
  [CompleteSpace A] [NormOneClass A]

/-- Right logarithmic derivative of the propagator from a fixed clock to a moving endpoint. -/
theorem deriv_timeOrderedExp_segment_mul_reverse (F : ℂ × ℂ → A) (hf : ContDiff ℂ 1 F)
    (s z : ℂ) :
    let G := segmentGenerator (fun h u ↦ F (h, u)) s
    deriv (fun w ↦ timeOrderedExp (G w) 0 1) z * timeOrderedExp (G z) 1 0 =
      F (z, s + z) + ∫ t in (0 : ℝ)..1, timeOrderedExp (G z) t 1 *
        (z • deriv (fun w ↦ F (w, s + t * z)) z) * timeOrderedExp (G z) 1 t := by
  let G := segmentGenerator (fun h u ↦ F (h, u)) s
  let p (v t : ℂ) := (v, s + t * v)
  let d := fderiv ℂ F
  let D (v : ℂ) (t : ℝ) := F (p v t) + v • d (p v t) (1, (t : ℂ))
  let V (t : ℝ) := (t : ℂ) • F (p z t)
  let B (t : ℝ) := z • d (p z t) (1, 0)
  have hc : Continuous (fun x : ℂ × ℝ ↦ p x.1 x.2) :=
    continuous_fst.prodMk (continuous_const.add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst))
  have hd := hf.continuous_fderiv_apply (by decide)
  have hcD : Continuous D.uncurry := (hf.continuous.comp hc).add
    (continuous_fst.smul (hd.comp (hc.prodMk
      (continuous_const.prodMk (Complex.continuous_ofReal.comp continuous_snd)))))
  have hdf x := (hf.differentiable (by decide) x).hasFDerivAt
  have hder v (t : ℝ) : HasDerivAt (fun w ↦ G w t) (D v t) v := by
    have hp : HasDerivAt (fun w ↦ p w t) (1, (t : ℂ)) v := by
      exact (hasDerivAt_id v).prodMk (by
        simpa using (((hasDerivAt_id v).const_mul (t : ℂ)).const_add s))
    simpa [G, segmentGenerator, D, p, d, Function.comp_def, Pi.smul_def, add_comm] using!
      (hasDerivAt_id v).smul ((hdf (p v t)).comp_hasDerivAt v hp)
  have hu : Continuous (fun t : ℝ ↦ p z t) := hc.comp (continuous_const.prodMk continuous_id)
  have hB : Continuous B := (hd.comp (hu.prodMk continuous_const)).const_smul _
  have hV (t : ℝ) : HasDerivAt V (D z t - B t) t := by
    have hp : HasDerivAt (fun x : ℂ ↦ p z x) (0, z) (t : ℂ) := by
      exact (hasDerivAt_const _ z).prodMk (by
        simpa using (((hasDerivAt_id (t : ℂ)).mul_const z).const_add s))
    have hh := (hasDerivAt_id (t : ℂ)).smul ((hdf _).comp_hasDerivAt (t : ℂ) hp)
    have hreal := (hh.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
    apply hreal.congr_deriv
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul, id_eq, Function.comp_apply]
    change (t : ℂ) • d (p z t) (0, z) + F (p z t) =
      F (p z t) + z • d (p z t) (1, (t : ℂ)) - z • d (p z t) (1, 0)
    rw [show ((1, (t : ℂ)) : ℂ × ℂ) = (1, 0) + (t : ℂ) • (0, 1) by simp,
      show ((0, z) : ℂ × ℂ) = z • (0, 1) by simp, map_add, map_smul, map_smul,
      smul_add, smul_comm (t : ℂ) z]
    abel
  have he := deriv_timeOrderedExp_mul_reverse G D
    (continuous_fst.smul (hf.continuous.comp hc)) hcD hder 0 1 z V B hB hV (by simp [V])
    (fun t ↦ by
      change ((t : ℂ) • F (p z t)) * (z • F (p z t)) = (z • F (p z t)) * ((t : ℂ) • F (p z t))
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm (t : ℂ) z])
  have heB (t : ℝ) : deriv (fun w ↦ F (w, s + t * z)) z = d (p z t) (1, 0) :=
    ((hdf _).comp_hasDerivAt z ((hasDerivAt_id z).prodMk (hasDerivAt_const _ _))).deriv
  simp only [heB]
  simpa only [V, p, Complex.ofReal_one, one_smul, one_mul] using he

end TrotterError
