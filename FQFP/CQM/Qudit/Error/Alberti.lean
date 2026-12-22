/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/InnerProductSpace/AlbertiFidelity.lean: minimizer and regularization.
AxQM/NC/Ch9/Problem9_1.lean: squared variational identity and the missing-square erratum.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.Fidelity
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Variational characterization of squared fidelity

Apply Cauchy–Schwarz to a pair of purifications attaining Uhlmann's overlap.
For strictly positive densities an operator solving `P ρ P = σ` attains the bound.
Approximation by strictly positive operators gives the infimum for arbitrary densities,
including noncommuting states with kernels.
-/

open CategoryTheory MonoidalCategory Filter
open scoped ComplexOrder Topology

namespace Qudit

variable {H K : Qudit}

namespace Density

private lemma inner_extended (A B : Operator H) (x y : (H ⊗ K).state) :
    inner ℂ (Operator.tensorOneHom H K A x) (Operator.tensorOneHom H K B y) =
      inner ℂ x (Operator.tensorOneHom H K (star A * B) y) := by
  rw [map_mul, map_star, LinearMap.star_eq_adjoint, mul_apply_eq_comp,
    LinearMap.adjoint_inner_right]

private lemma norm_extended_sq (A : Operator H) (ψ : UnitState (H ⊗ K)) :
    ‖Operator.tensorOneHom H K A ψ.val‖ ^ 2 =
      (pure ψ).partialTraceRight.expectation (star A * A) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_extended, expectation_partialTraceRight,
    expectation_pure]
  rfl

/-- Each invertible positive test gives an upper bound on the squared fidelity. -/
public theorem fidelity_sq_le_expectation_mul_inverse (ρ σ : Density H) {P : Operator H}
    (hP : IsStrictlyPositive P) :
    ρ.fidelity σ ^ 2 ≤ ρ.expectation P * σ.expectation (Ring.inverse P) := by
  obtain ⟨ψ, φ, hψ, hφ, h⟩ := (ρ.isGreatest_purification_overlaps σ).1
  let R := P.sqrt
  let S := Ring.inverse R
  have hr : IsStrictlyPositive R := IsStrictlyPositive.sqrt P hP
  have hs : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg hr.nonneg
  have hrr : R * R = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hss : S * S = Ring.inverse P := by
    rw [← hrr, Ring.inverse_mul (Or.inl hr.isUnit)]
  have hcs := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ)
    (Operator.tensorOneHom H H R ψ.val) (Operator.tensorOneHom H H S φ.val)) 2
  rw [mul_pow, norm_extended_sq, norm_extended_sq, inner_extended, hs.star_eq,
    show star S = S from hs.ringInverse, hrr, hss,
    show R * S = 1 from Ring.mul_inverse_cancel _ hr.isUnit, map_one, one_apply_eq_self,
    h, hψ, hφ] at hcs
  exact hcs

/-- Fidelity is the real trace of the positive square root of the sandwiched state. -/
public theorem fidelity_eq_re_trace_sqrt (ρ σ : Density H) :
    ρ.fidelity σ = (Operator.sqrt (ρ.op.sqrt * σ.op * ρ.op.sqrt)).trace.re := by
  rw [fidelity_comm, fidelity, Operator.traceNorm_eq_norm_trace_sqrt_adjoint_mul]
  have he : (σ.op.sqrt * ρ.op.sqrt).adjoint * (σ.op.sqrt * ρ.op.sqrt) =
      ρ.op.sqrt * σ.op * ρ.op.sqrt := by
    rw [← LinearMap.star_eq_adjoint, star_mul, LinearMap.star_eq_adjoint,
      LinearMap.star_eq_adjoint, Operator.adjoint_sqrt, Operator.adjoint_sqrt,
      ← mul_assoc, mul_assoc ρ.op.sqrt σ.op.sqrt σ.op.sqrt,
      Operator.sqrt_mul_sqrt _ σ.positive]
  rw [he, eq_comm, Complex.re_eq_norm]
  exact (Operator.sqrt_positive (ρ.op.sqrt * σ.op * ρ.op.sqrt)).trace_nonneg

end Density

namespace Operator

/-- For strictly positive operators the two traces can simultaneously equal the
trace of the positive square root. In fact the test solves `P A P = B`. -/
private lemma exists_balanced_test (A B : Operator H)
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    ∃ P : Operator H, IsStrictlyPositive P ∧
      (P * A).trace = (sqrt (A.sqrt * B * A.sqrt)).trace ∧
      (Ring.inverse P * B).trace = (sqrt (A.sqrt * B * A.sqrt)).trace := by
  let R := A.sqrt
  let T := sqrt (R * B * R)
  let S := Ring.inverse R
  let P := S * T * S
  have hr : IsStrictlyPositive R := IsStrictlyPositive.sqrt A hA
  have hs : IsStrictlyPositive S := hr.ringInverse
  have hRBR := IsStrictlyPositive.conjugate_of_isUnit_of_isSelfAdjoint B R hr.isUnit
    (IsSelfAdjoint.of_nonneg hr.nonneg) hB
  have ht : IsStrictlyPositive T := IsStrictlyPositive.sqrt _ hRBR
  have hp : IsStrictlyPositive P := IsStrictlyPositive.conjugate_of_isUnit_of_isSelfAdjoint
    T S hs.isUnit (IsSelfAdjoint.of_nonneg hs.nonneg) ht
  have hrr : R * R = A := CFC.sqrt_mul_sqrt_self _ hA.nonneg
  have htt : T * T = R * B * R := CFC.sqrt_mul_sqrt_self _ hRBR.nonneg
  have hbal : R * P * R = T := by
    dsimp only [P, S]
    rw [mul_assoc R, Ring.inverse_mul_cancel_right _ _ hr.isUnit,
      Ring.mul_inverse_cancel_left _ _ hr.isUnit]
  -- Conjugating by R turns P A P = B into (R P R)² = T².
  have hPAP : P * A * P = B := by
    apply hr.isUnit.mul_left_cancel
    apply hr.isUnit.mul_right_cancel
    rw [← htt, ← hbal, ← hrr]
    simp only [mul_assoc]
  have htr : trace (P * A) = trace T := by
    rw [← hrr, ← mul_assoc, trace, LinearMap.trace_mul_cycle, hbal]
  refine ⟨P, hp, htr, ?_⟩
  calc
    trace (Ring.inverse P * B) = trace (A * P) := by
      rw [← hPAP, mul_assoc P A P, Ring.inverse_mul_cancel_left _ _ hp.isUnit]
    _ = trace (P * A) := LinearMap.trace_mul_comm ℂ A P
    _ = trace T := htr

private lemma tendsto_regularized (A B : Operator H) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Tendsto (fun t : ℝ => (sqrt ((A + t • 1).sqrt * (B + t • 1) * (A + t • 1).sqrt)).trace.re ^ 2)
      (𝓝[>] 0) (𝓝 ((sqrt (A.sqrt * B * A.sqrt)).trace.re ^ 2)) := by
  let R (t : ℝ) := (A + t • 1).sqrt
  have hc : ContinuousOn (sqrt (H := H)) {X | 0 ≤ X} := CFC.continuousOn_sqrt
  have hr : ContinuousOn R (Set.Ici 0) := hc.comp
    (show Continuous (fun t : ℝ => A + t • 1) by fun_prop).continuousOn
    (fun t ht => add_nonneg hA (smul_nonneg ht zero_le_one))
  have hb : Continuous (fun t : ℝ => B + t • 1) := by fun_prop
  have hw : ContinuousOn (fun t : ℝ => sqrt (R t * (B + t • 1) * R t)) (Set.Ici 0) := by
    refine hc.comp ((hr.mul hb.continuousOn).mul hr) ?_
    intro t ht
    exact IsSelfAdjoint.conjugate_nonneg (add_nonneg hB (smul_nonneg ht zero_le_one))
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _))
  have htr : Continuous (fun X : Operator H => X.trace.re) :=
    Complex.continuous_re.comp (LinearMap.trace ℂ H.state).continuous_of_finiteDimensional
  have h := htr.comp_continuousOn hw 0 Set.self_mem_Ici
  simpa only [Function.comp_def, R, zero_smul, add_zero] using
    (h.tendsto.pow 2).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

end Operator

namespace Density

variable (ρ σ : Density H)

/-- Products of the expectations of a strictly positive test and its inverse. -/
@[expose] public def inverseExpectationProducts : Set ℝ :=
  {z | ∃ P : Operator H, IsStrictlyPositive P ∧
    ρ.expectation P * σ.expectation (Ring.inverse P) = z}

private lemma fidelity_sq_mem_lowerBounds :
    ρ.fidelity σ ^ 2 ∈ lowerBounds (ρ.inverseExpectationProducts σ) := by
  rintro _ ⟨P, hP, rfl⟩
  exact ρ.fidelity_sq_le_expectation_mul_inverse σ hP

/-- For invertible densities the squared fidelity is attained by a strictly positive test. -/
public theorem isLeast_fidelity_sq (hρ : IsStrictlyPositive ρ.op) (hσ : IsStrictlyPositive σ.op) :
    IsLeast (ρ.inverseExpectationProducts σ) (ρ.fidelity σ ^ 2) := by
  obtain ⟨P, hP, h₁, h₂⟩ := Operator.exists_balanced_test ρ.op σ.op hρ hσ
  refine ⟨⟨P, hP, ?_⟩, ρ.fidelity_sq_mem_lowerBounds σ⟩
  simp only [expectation, expectationComplex, h₁, h₂, fidelity_eq_re_trace_sqrt, sq]

private lemma expectation_mem_Icc_regularized {P : Operator H} (hP : 0 ≤ P) {t : ℝ} (ht : 0 < t) :
    ρ.expectation P ∈ Set.Icc 0 (P * (ρ.op + t • 1)).trace.re := by
  have hp := LinearMap.nonneg_iff_isPositive.mp hP
  exact ⟨ρ.expectation_nonneg hp, Complex.re_le_re (hp.trace_mul_le_trace_mul_left
    (le_add_of_nonneg_right (smul_nonneg ht.le zero_le_one)))⟩

private lemma strict_regularized {t : ℝ} (ht : 0 < t) :
    IsStrictlyPositive (ρ.op + t • 1) :=
  IsStrictlyPositive.of_le (IsStrictlyPositive.smul ht isStrictlyPositive_one)
    (le_add_of_nonneg_left (LinearMap.nonneg_iff_isPositive.mpr ρ.positive))

/-- The greatest lower bound also covers singular states. -/
public theorem isGLB_fidelity_sq :
    IsGLB (ρ.inverseExpectationProducts σ) (ρ.fidelity σ ^ 2) := by
  refine ⟨ρ.fidelity_sq_mem_lowerBounds σ, ?_⟩
  intro b hb
  rw [fidelity_eq_re_trace_sqrt]
  refine ge_of_tendsto (Operator.tendsto_regularized ρ.op σ.op
    (LinearMap.nonneg_iff_isPositive.mpr ρ.positive)
    (LinearMap.nonneg_iff_isPositive.mpr σ.positive)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨P, hP, h₁, h₂⟩ := Operator.exists_balanced_test _ _
    (ρ.strict_regularized ht) (σ.strict_regularized ht)
  obtain ⟨hρ₀, hρ⟩ := ρ.expectation_mem_Icc_regularized hP.nonneg ht
  obtain ⟨hσ₀, hσ⟩ := σ.expectation_mem_Icc_regularized hP.ringInverse.nonneg ht
  have hprod := mul_le_mul hρ hσ hσ₀ (hρ₀.trans hρ)
  rw [h₁, h₂, ← sq] at hprod
  exact (hb ⟨P, hP, rfl⟩).trans hprod

/-- Alberti's formula with the unsquared fidelity convention of this library. -/
public theorem fidelity_sq_eq_sInf :
    ρ.fidelity σ ^ 2 = sInf {z : ℝ | ∃ P : Operator H, IsStrictlyPositive P ∧
      ρ.expectation P * σ.expectation (Ring.inverse P) = z} :=
  (ρ.isGLB_fidelity_sq σ).sInf_eq.symm

/-- A maximally mixed qubit and a pure qubit have infimum `1/2` and fidelity `√(1/2)`.
This refutes the formula with the square missing from the left-hand side. -/
public theorem exists_sInf_lt_fidelity :
    ∃ ρ σ : Density Qubit, sInf {z : ℝ | ∃ P : Operator Qubit, IsStrictlyPositive P ∧
      ρ.expectation P * σ.expectation (Ring.inverse P) = z} < ρ.fidelity σ := by
  have hd : Module.finrank ℂ Qubit.state = 2 := finrank_std 2
  let ρ := maximallyMixed Qubit (hd.trans_ne (by decide))
  let v := UnitState.ofBasis (ZBasis 2) 0
  have he : ρ.expectation (pure v).op = 1 / 2 := by
    dsimp only [ρ]
    rw [expectation, expectationComplex, op_maximallyMixed,
      mul_smul_comm, mul_one, trace_smul_op, hd]
    norm_num
  refine ⟨ρ, pure v, ?_⟩
  rw [← fidelity_sq_eq_sInf, fidelity_pure_sq, fidelity_pure, he, Real.lt_sqrt (by norm_num)]
  norm_num

end Density

end Qudit
