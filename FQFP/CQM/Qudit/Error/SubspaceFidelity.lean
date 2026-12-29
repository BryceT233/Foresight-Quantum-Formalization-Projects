/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch9/Problem9_3.lean and ToMathlib/Analysis/InnerProductSpace/
  EntanglementFidelityTwirl.lean: sum_phaseTwirl_normSq_inner_eq becomes
  expect_fidelity_sq_spectralPhaseState using FQFP's existing spectral phase states.
  EntanglementFidelityBound.lean: offDiagCoherenceSum_le_of_pos is implemented
  via sum_weighted_offDiag_le_half applied to basis measurement probabilities.
  EntanglementFidelitySubspace.lean: entanglementFidelity_ge_one_sub_of_subspace_fidelity
  becomes le_entanglementFidelity_of_forall_pure. We use the range of the density
  operator directly and compare with arbitrary reference systems.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Capacity.PhaseCoding
public import FQFP.CQM.Qudit.Error.EntanglementFidelity
public import FQFP.Analysis.Convex.OffDiagonal
import FQFP.CQM.Qudit.Measurement.POVM

/-!
# From subspace fidelity to entanglement fidelity

Nielsen and Chuang, §9.3, fact (5) and Problem 9.3. All state fidelities in
the bounds are squared. The tests use only vectors in the support of the input.
Independent cube roots of unity on the spectral amplitudes detect the loss of
coherence that tests on eigenvectors alone would miss.
-/

public section

open CategoryTheory MonoidalCategory
open scoped BigOperators ComplexConjugate

namespace Qudit.Density

variable {H R : Qudit} (ρ : Density H)

local notation "Idx" => Fin (Module.finrank ℂ H.state)

/-- A positive eigenvalue places its entire eigenline in the support. -/
theorem eigenbasis_mem_support (i : Idx) (hi : 0 < ρ.eigenvalue i) :
    ρ.eigenbasis i ∈ ρ.support := by
  apply (ρ.support.smul_mem_iff (Complex.ofReal_ne_zero.mpr hi.ne')).mp
  exact ⟨ρ.eigenbasis i, ρ.apply_eigenbasis i⟩

/-- Zero spectral weights contribute no amplitude for any phase choice. -/
theorem spectralPhaseState_mem_support (z : Idx → ZMod 3) :
    (ρ.spectralPhaseState z).val ∈ ρ.support := by
  simp only [spectralPhaseState]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  rcases (ρ.eigenvalue_nonneg i).eq_or_lt with hi | hi
  · simp [spectralAmplitude, ← hi]
  exact ρ.support.smul_mem _ (ρ.eigenbasis_mem_support i hi)

private lemma expect_norm_sq_phase_inner (A : Operator H) :
    (𝔼 z, let u := (ρ.spectralPhaseState z).val
      ‖inner ℂ u (A u)‖ ^ 2) =
    ‖ρ.expectationComplex A‖ ^ 2 + ∑ i, ∑ j ∈ Finset.univ.erase i,
      ρ.eigenvalue i * ρ.eigenvalue j * ‖inner ℂ (ρ.eigenbasis j) (A (ρ.eigenbasis i))‖ ^ 2 := by
  let v (i j : Idx) := inner ℂ (ρ.spectralAmplitude j) (A (ρ.spectralAmplitude i))
  have expand (z : Idx → ZMod 3) :
      inner ℂ (ρ.spectralPhaseState z).val (A (ρ.spectralPhaseState z).val) =
        ∑ i, ∑ j, ZMod.stdAddChar (z i - z j) • v i j := by
    simp only [spectralPhaseState, map_sum, map_smul, inner_sum, inner_smul_right,
      sum_inner, inner_smul_left, Finset.mul_sum, v, AddChar.map_sub_eq_div,
      div_eq_mul_inv, AddChar.inv_apply_eq_conj, smul_eq_mul, mul_assoc]
  have diag : ∑ i, v i i = ρ.expectationComplex A := by
    rw [expectationComplex, Operator.trace, LinearMap.trace_eq_sum_inner _ ρ.eigenbasis]
    simp only [v, spectralAmplitude, inner_smul_left, Complex.conj_ofReal, map_smul,
      inner_smul_right, ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (ρ.eigenvalue_nonneg _), mul_apply_eq_comp, apply_eigenbasis]
  simp only [expand, Superoperator.expect_norm_sq_phase_form v, diag]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [v, spectralAmplitude, inner_smul_left, map_smul, inner_smul_right, norm_mul,
    Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (ρ.eigenvalue_nonneg _)]
  ring

/-- The mean survival probability under spectral phase randomization equals
entanglement fidelity plus the weighted probability of transitions between
distinct eigenvectors. The formula holds for singular inputs. -/
theorem expect_fidelity_sq_spectralPhaseState (Φ : QuantumChannel H H) :
    (𝔼 z, let σ := pure (ρ.spectralPhaseState z)
      (Φ.map σ).fidelity σ ^ 2) =
    ρ.entanglementFidelity Φ + ∑ i, ∑ j ∈ Finset.univ.erase i,
      ρ.eigenvalue i * ρ.eigenvalue j *
        (Φ.map (pure (UnitState.ofBasis ρ.eigenbasis i))).fidelity
          (pure (UnitState.ofBasis ρ.eigenbasis j)) ^ 2 := by
  obtain ⟨_, f, hf, _⟩ := Φ.exists_kraus
  simp only [fidelity_sq_map_pure_eq_sum Φ _ _ f hf, entanglementFidelity_eq_sum ρ Φ f hf,
    UnitState.coe_ofBasis, Finset.expect_sum_comm, ρ.expect_norm_sq_phase_inner,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- If all pure states in the support lose at most `η` in squared fidelity,
the entanglement infidelity is at most `3η/2`. -/
theorem le_entanglementFidelity_of_forall_pure (Φ : QuantumChannel H H) {η : ℝ}
    (h : ∀ σ : Density H, σ.IsPure → σ.AbsolutelyContinuous ρ →
      1 - η ≤ (Φ.map σ).fidelity σ ^ 2) :
    1 - 3 * η / 2 ≤ ρ.entanglementFidelity Φ := by
  have test (u : UnitState H) (hu : u.val ∈ ρ.support) :
      1 - η ≤ (Φ.map (pure u)).fidelity (pure u) ^ 2 := by
    apply h _ (isPure_pure u)
    rw [absolutelyContinuous_iff_support_le, support, range_pure,
      Submodule.span_singleton_le_iff_mem]
    exact hu
  let b := ρ.eigenbasis
  let σ i := pure (UnitState.ofBasis b i)
  let M i j := (Φ.map (σ i)).fidelity (σ j) ^ 2
  have row (i : Idx) (hi : 0 < ρ.eigenvalue i) : ∑ j ∈ Finset.univ.erase i, M i j ≤ η := by
    have hs : ∑ j, M i j = 1 := by
      simp only [M, σ, fidelity_pure_sq]
      exact (POVM.ofBasis b).sum_probability _
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), hs]
    exact sub_le_comm.mp (test (UnitState.ofBasis b i) (ρ.eigenbasis_mem_support i hi))
  have hoff := Finset.sum_weighted_offDiag_le_half ρ.eigenvalue_nonneg ρ.sum_eigenvalue
    (M := M) (fun _ _ => sq_nonneg _) row
  have hav : 1 - η ≤ ρ.entanglementFidelity Φ +
      ∑ i, ∑ j ∈ Finset.univ.erase i, ρ.eigenvalue i * ρ.eigenvalue j * M i j := by
    rw [← ρ.expect_fidelity_sq_spectralPhaseState Φ]
    exact Finset.le_expect Finset.univ_nonempty fun z _ =>
      test _ (ρ.spectralPhaseState_mem_support z)
  linarith only [hoff, hav]

/-- The same pure-state tests suffice for a mixed joint input and an untouched
reference of arbitrary dimension. Only the signal marginal determines the support. -/
theorem le_fidelity_sq_tensor_id_of_forall_pure (ω : Density (H ⊗ R))
    (Φ : QuantumChannel H H) {η : ℝ}
    (h : ∀ σ : Density H, σ.IsPure → σ.AbsolutelyContinuous ω.partialTraceRight →
      1 - η ≤ (Φ.map σ).fidelity σ ^ 2) :
    1 - 3 * η / 2 ≤ ((Φ.tensor (.id R)).map ω).fidelity ω ^ 2 := by
  refine le_trans ?_ (ω.entanglementFidelity_le_fidelity_sq _)
  rw [entanglementFidelity_tensor_id]
  exact ω.partialTraceRight.le_entanglementFidelity_of_forall_pure Φ h

end Qudit.Density

namespace Qudit.QuantumChannel

/-- Convert a worst-case root fidelity guarantee against the identity to one valid
with an arbitrary reference. The square root returns zero for a vacuous bound. -/
theorem Approximates.tensor_id_of_id {H : Qudit} {Φ : QuantumChannel H H} {ε : ℝ}
    (h : Φ.Approximates (id H) ε) (hε : ε ≤ 1) (R : Qudit) :
    (Φ.tensor (id R)).Approximates (id (H ⊗ R))
      (1 - Real.sqrt (1 - 3 * (1 - (1 - ε) ^ 2) / 2)) := by
  intro ω
  rw [sub_sub_cancel, map_id]
  apply Real.sqrt_le_iff.mpr
  refine ⟨Density.fidelity_nonneg .., ω.le_fidelity_sq_tensor_id_of_forall_pure Φ ?_⟩
  intro σ _ _
  rw [sub_sub_cancel]
  simpa only [map_id] using pow_le_pow_left₀ (sub_nonneg.mpr hε) (h σ) 2

end Qudit.QuantumChannel
