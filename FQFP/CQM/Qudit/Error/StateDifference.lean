/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/StateDifference.lean: State.exists_isPositive_sub_op_sub
and ToMathlib/Analysis/InnerProductSpace/PosNegPart.lean:
ContinuousLinearMap.exists_isPositive_sub_of_isSelfAdjoint and
ContinuousLinearMap.isOrtho_range_of_isSelfAdjoint_of_mul_eq_zero are adapted in
Density.exists_orthogonal_sub. We work with finite-dimensional endomorphisms and
also compute both traces. AxQM/NC/Ch9/Exercise9_7.lean identifies the textbook item.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.Fidelity
public import FQFP.CQM.Qudit.Error.TraceDistance
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-! # Orthogonal parts of a state difference and common mixtures

The two positive parts of a state difference have equal mass. Padding both parts with
the same operator gives a common mixture at any tolerance above the trace distance.
-/

public section

open scoped ComplexOrder InnerProductSpace

namespace Qudit.Density

variable {H : Qudit} (ρ σ : Density H)

/-- Nielsen and Chuang, Exercise 9.7. The positive and negative parts have orthogonal
ranges and each has trace equal to the trace distance. -/
theorem exists_orthogonal_sub :
    ∃ Q R : Operator H, Q.IsPositive ∧ R.IsPositive ∧ ρ.op - σ.op = Q - R ∧
      Q * R = 0 ∧ LinearMap.range Q ⟂ LinearMap.range R ∧
      Q.trace = (ρ.traceDistance σ : ℂ) ∧ R.trace = (ρ.traceDistance σ : ℂ) := by
  let A := ρ.op - σ.op
  have ha : IsSelfAdjoint A := ρ.positive.isSelfAdjoint.sub σ.positive.isSelfAdjoint
  have hp := LinearMap.nonneg_iff_isPositive.mp (CFC.posPart_nonneg A)
  have hn := LinearMap.nonneg_iff_isPositive.mp (CFC.negPart_nonneg A)
  have hd := CFC.posPart_sub_negPart A ha
  have hz := CFC.posPart_mul_negPart A
  refine ⟨A⁺, A⁻, hp, hn, hd.symm, hz, ?_, ?_⟩
  · rw [Submodule.isOrtho_iff_inner_eq]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [hp.isSymmetric x]
    change inner ℂ x ((A⁺ * A⁻) y) = 0
    rw [hz, LinearMap.zero_apply, inner_zero_right]
  · have he : Operator.trace A⁺ = Operator.trace A⁻ := by
      rw [← sub_eq_zero, ← map_sub, hd]
      simp only [A, map_sub, ρ.trace_one, σ.trace_one, sub_self]
    have ht : ρ.traceDistance σ = (Operator.trace A⁺).re := by
      change LinearMap.traceNorm A / 2 = _
      rw [Operator.traceNorm_eq_norm_trace_sqrt_adjoint_mul, ← LinearMap.star_eq_adjoint]
      change ‖Operator.trace (CFC.abs A)‖ / 2 = _
      rw [← CFC.posPart_add_negPart A ha, ← Complex.re_eq_norm.mpr (hp.add hn).trace_nonneg]
      unfold Operator.trace at he ⊢
      rw [map_add, he, Complex.add_re]
      ring
    rw [ht, ← he]
    exact and_self_iff.mpr (Complex.ext rfl (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm)

/-- A trace distance budget is equivalent to expressing the difference as the same
budget times a difference of normalized states. -/
theorem traceDistance_le_iff_exists_smul_sub {ε : ℝ} (hε : 0 ≤ ε) :
    ρ.traceDistance σ ≤ ε ↔ ∃ α β : Density H, ρ.op - σ.op = (ε : ℂ) • (α.op - β.op) := by
  constructor
  · intro h
    rcases hε.eq_or_lt with rfl | hpos
    · have he := (ρ.traceDistance_eq_zero_iff σ).mp (le_antisymm h (ρ.traceDistance_nonneg σ))
      exact ⟨ρ, ρ, by simp [he]⟩
    obtain ⟨Q, R, hQ, hR, hd, _, _, hq, hr⟩ := ρ.exists_orthogonal_sub σ
    let P := ((ε - ρ.traceDistance σ : ℝ) : ℂ) • ρ.op
    have hp : P.IsPositive := ρ.positive.smul_of_nonneg (by exact_mod_cast sub_nonneg.mpr h)
    have ht (X : Operator H) (hx : X.trace = (ρ.traceDistance σ : ℂ)) :
        (X + P).trace = (ε : ℂ) := by
      have ht : P.trace = ((ε - ρ.traceDistance σ : ℝ) : ℂ) := ρ.trace_smul_op _
      unfold Operator.trace at hx ht ⊢
      rw [map_add, hx, ht, Complex.ofReal_sub]
      abel
    have hn : (ε : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    refine ⟨normalize (hQ.add hp) (ht Q hq) hn, normalize (hR.add hp) (ht R hr) hn, ?_⟩
    rw [hd, smul_sub]
    simp only [normalize, smul_inv_smul₀ hn, add_sub_add_right_eq_sub]
  · rintro ⟨α, β, he⟩
    rw [traceDistance, he, LinearMap.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hε, mul_div_assoc]
    exact mul_le_of_le_one_right hε (α.traceDistance_le_one β)

/-- Two states at distance at most `ε` can be made identical by mixing each with a
possibly different state, using the same noise fraction `ε / (1 + ε)`. -/
theorem exists_common_mix_of_traceDistance_le {ε : ℝ} (h : ρ.traceDistance σ ≤ ε) :
    ∃ (hp : ε / (1 + ε) ∈ Set.Icc (0 : ℝ) 1) (α β : Density H),
      mix _ hp.1 hp.2 α ρ = mix _ hp.1 hp.2 β σ := by
  have hε := (ρ.traceDistance_nonneg σ).trans h
  have hd : 0 < 1 + ε := by positivity
  obtain ⟨β, α, he⟩ := (ρ.traceDistance_le_iff_exists_smul_sub σ hε).mp h
  refine ⟨⟨by positivity, (div_le_one hd).mpr (by linarith)⟩, α, β, ?_⟩
  apply Density.ext
  rw [op_mix, op_mix, add_comm, ← sub_eq_sub_iff_add_eq_add,
    ← smul_sub, ← smul_sub, he, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  field_simp
  ring

end Qudit.Density
