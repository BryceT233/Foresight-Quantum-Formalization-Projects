/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.NormalState.Dynamics
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Eigenbasis
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Order

/-!
# Real time and imaginary time for a self-adjoint Hamiltonian

The physical time convention is exp(-itA). For imaginary time a lower cutoff makes
the real exponential a bounded Borel function on the entire real line. The cutoff
has no effect on eigenvalues above it. Normalization requires finite positive trace.
-/

@[expose] public noncomputable section

open ContinuousLinearMap TauCeti TauCeti.BoundedBorelFunction
open scoped InnerProduct Topology ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

namespace IsSelfAdjoint

/-- Schrödinger evolution, as a complex-linear isometry. -/
def evolve (hA : IsSelfAdjoint A) (t : ℝ) : H →ₗᵢ[ℂ] H where
  toLinearMap := ((A.spectralPVM hA).integral (expSymbol (-t))).toLinearMap
  norm_map' x := by
    have h := (A.spectralPVM hA).isUnitary_expGroup.norm_map (-t) x
    rwa [ProjValMeasure.expGroup_apply] at h

/-- Relation to the strongly continuous group, including the time reversal. -/
theorem evolve_apply (hA : IsSelfAdjoint A) (t : ℝ) (x : H) :
    hA.evolve t x = (A.spectralPVM hA).expGroup (-t) x := by
  rw [ProjValMeasure.expGroup_apply]
  rfl

/-- The initial propagator is the identity. -/
@[simp] theorem evolve_zero (hA : IsSelfAdjoint A) (x : H) : hA.evolve 0 x = x := by
  change (A.spectralPVM hA).integral (expSymbol (-0)) x = x
  simp

/-- Real-time evolution satisfies the group law. -/
theorem evolve_add (hA : IsSelfAdjoint A) (s t : ℝ) (x : H) :
    hA.evolve (s + t) x = hA.evolve s (hA.evolve t x) := by
  change (A.spectralPVM hA).integral (expSymbol (-(s + t))) x = _
  rw [neg_add, expSymbol_add, map_mul]
  rfl

/-- Physical evolution is onto with inverse at negative time. -/
theorem evolve_surjective (hA : IsSelfAdjoint A) (t : ℝ) : Function.Surjective (hA.evolve t) :=
  fun x => ⟨hA.evolve (-t) x, by rw [← evolve_add, add_neg_cancel, evolve_zero]⟩

/-- Strong continuity holds on the entire space, including outside the domain of A. -/
theorem continuous_evolve (hA : IsSelfAdjoint A) (x : H) :
    Continuous fun t => hA.evolve t x :=
  ((A.spectralPVM hA).continuous_integral_expSymbol_apply x).comp continuous_neg

/-- Trace-distance continuity of every normal state orbit. -/
theorem tendsto_evolve_state (hA : IsSelfAdjoint A) (ρ : NormalState H) (t : ℝ) :
    Filter.Tendsto (fun s => (ρ.map (hA.evolve s)).traceDistance (ρ.map (hA.evolve t)))
      (𝓝 t) (𝓝 0) :=
  ρ.tendsto_traceDistance_map fun x => (hA.continuous_evolve x).continuousAt

/-- Schrödinger derivative on the operator domain, with the generator acting on the
initial vector. Mere strong continuity suffices outside that domain. -/
theorem hasDerivAt_evolve (hA : IsSelfAdjoint A) (x : A.domain) (t : ℝ) :
    HasDerivAt (fun s => hA.evolve s (x : H)) (-Complex.I • hA.evolve t (A x)) t := by
  let U := (A.spectralPVM hA).expGroup
  have hu := (A.spectralPVM hA).isUnitary_expGroup
  have h : ∀ y : (U.complexGenerator hu).domain,
      HasDerivAt (fun s => U s (y : H)) (U (-t) (U.complexGenerator hu y)) (-t) := by
    intro y
    rw [U.complexGenerator_apply]
    exact U.hasDerivAt ⟨_, (U.mem_complexGenerator_domain_iff hu _).mp y.property⟩ _
  rw [hA.complexGenerator_expGroup_spectralPVM] at h
  have hd : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
  have hh := (h x).scomp t hd
  have he (s : ℝ) (y : H) : U (-s) y = hA.evolve s y := (hA.evolve_apply s y).symm
  change HasDerivAt (fun s => U (-s) (x : H))
    ((-1 : ℝ) • U (-t) (Complex.I • A x)) t at hh
  simpa only [he, map_smul, neg_smul, one_smul] using hh

/-- Evolution on an eigenvector of an unbounded Hamiltonian. -/
theorem evolve_eigenvector (hA : IsSelfAdjoint A) (t : ℝ) (x : A.domain) {r : ℝ}
    (hx : A x = (r : ℂ) • (x : H)) :
    hA.evolve t (x : H) = expSymbol (-t) r • (x : H) :=
  LinearPMap.spectralPVM_integral_apply_of_apply_eq_smul hA _ x hx

/-- The Boltzmann operator with energies clipped below m. -/
def heat (hA : IsSelfAdjoint A) (m β : ℝ) (hβ : 0 ≤ β) : H →L[ℂ] H :=
  (A.spectralPVM hA).integral (ofRealFunction (fun r => Real.exp (-β * max m r))
    (by fun_prop) ⟨Real.exp (-β * m), (Real.exp_pos _).le, fun r => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_max_left _ _) (neg_nonpos.mpr hβ))⟩)

/-- The heat operator is positive. -/
theorem heat_positive (hA : IsSelfAdjoint A) (m β : ℝ) (hβ : 0 ≤ β) :
    (hA.heat m β hβ).IsPositive := by
  unfold heat
  apply nonneg_iff_isPositive.mp
  apply ProjValMeasure.integral_ofRealFunction_nonneg
  exact fun _ => (Real.exp_pos _).le

/-- The Boltzmann weight on an eigenvector above the lower cutoff. -/
theorem heat_eigenvector (hA : IsSelfAdjoint A) {m β : ℝ} (hβ : 0 ≤ β)
    (x : A.domain) {r : ℝ} (hx : A x = (r : ℂ) • (x : H)) (hr : m ≤ r) :
    hA.heat m β hβ (x : H) = (Real.exp (-β * r) : ℂ) • (x : H) := by
  unfold heat
  rw [LinearPMap.spectralPVM_integral_apply_of_apply_eq_smul hA _ x hx,
    ofRealFunction_apply, max_eq_right hr]

/-- Every bounded spectral multiplier commutes with the real-time flow. -/
theorem commute_evolve_integral (hA : IsSelfAdjoint A) (t : ℝ) (g : BoundedBorelFunction ℝ) :
    Commute (hA.evolve t).toContinuousLinearMap ((A.spectralPVM hA).integral g) :=
  (Commute.all (expSymbol (-t)) g).map (A.spectralPVM hA).integral

end IsSelfAdjoint

namespace NormalState

/-- A density commuting with an onto isometry is stationary under that isometry. -/
theorem map_eq_of_commute (ρ : NormalState H) (U : H →ₗᵢ[ℂ] H) (hu : Function.Surjective U)
    (hc : Commute U.toContinuousLinearMap ρ.op) : ρ.map U = ρ := by
  have he := (norm_map_iff_adjoint_comp_self U.toContinuousLinearMap).mp U.norm_map
  apply NormalState.ext
  change U.toContinuousLinearMap * (ρ.op * adjoint U.toContinuousLinearMap) = ρ.op
  rw [← mul_assoc, hc.eq, mul_assoc]
  ext x
  obtain ⟨y, rfl⟩ := hu x
  have hy : (adjoint U.toContinuousLinearMap) (U y) = y := DFunLike.congr_fun he y
  change ρ.op (U ((adjoint U.toContinuousLinearMap) (U y))) = ρ.op (U y)
  rw [hy]

/-- Normalize a positive operator of finite, nonzero positive trace. -/
def normalize (T : H →L[ℂ] H) (ht : T.IsPositive) {Z : ℝ} (hz : 0 < Z)
    (htr : T.positiveTrace = ENNReal.ofReal Z) : NormalState H where
  op := (Z : ℂ)⁻¹ • T
  positive := ht.smul_of_nonneg (by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hz.le))
  traceClass_mem := (ideal H).smul_mem _ (ht.mem_traceClass_iff_positiveTrace_ne_top.mpr
    (by rw [htr]; exact ENNReal.ofReal_ne_top))
  trace_one := by
    rw [trace_smul, ht.trace_eq_toReal_positiveTrace, htr, ENNReal.toReal_ofReal hz.le]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hz.ne')

/-- Normalizing the heat operator gives a stationary state, without a basis assumption. -/
theorem map_normalize_heat (hA : IsSelfAdjoint A) (m β : ℝ) (hβ : 0 ≤ β)
    {Z : ℝ} (hz : 0 < Z) (htr : (hA.heat m β hβ).positiveTrace = ENNReal.ofReal Z) (t : ℝ) :
    (normalize _ (hA.heat_positive m β hβ) hz htr).map (hA.evolve t) =
      normalize _ (hA.heat_positive m β hβ) hz htr := by
  apply map_eq_of_commute _ _ (hA.evolve_surjective t)
  exact (hA.commute_evolve_integral t _).smul_right _

end NormalState
