/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.OperatorNorm
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Energy spectral projections

The closed threshold includes the whole eigenspace at the endpoint.
-/

@[expose] public noncomputable section

namespace Qudit.Operator

variable {S : Qudit} {H : Operator S}

/-- The exponential acts by the scalar exponential on each eigenvector. -/
theorem exp_apply_of_eigenvector {T : Operator S} {v : S.state} {z : ℂ}
    (he : T v = z • v) : NormedSpace.exp T v = Complex.exp z • v := by
  have hp (n : ℕ) : (T ^ n) v = z ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, he, map_smul, ih, smul_smul, pow_succ']
  let ev := (LinearMap.applyₗ (R := ℂ) (M₂ := S.state) v).toContinuousLinearMap
  have h₁ := (NormedSpace.expSeries_summable' (𝕂 := ℂ) T).hasSum.mapL ev
  have h₂ := (NormedSpace.expSeries_summable' (𝕂 := ℂ) z).hasSum.smul_const v
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ,
    NormedSpace.exp_eq_tsum ℂ]
  apply h₁.unique
  convert h₂ using 1
  funext n
  rw [map_smul]
  change _ • (T ^ n) v = _ • v
  rw [hp, smul_smul]
  rfl

/-- Orthogonal spectral projection of a Hermitian Hamiltonian onto energies at most `E`. -/
def energyProjection (H : Operator S) (hH : H.IsSymmetric) (E : ℝ) : Operator S :=
  ∑ i with hH.eigenvalues rfl i ≤ E,
    outer (hH.eigenvectorBasis rfl i) (hH.eigenvectorBasis rfl i)

private lemma energyProjection_basis (hH : H.IsSymmetric) (E : ℝ) (i) :
    energyProjection H hH E (hH.eigenvectorBasis rfl i) =
      if hH.eigenvalues rfl i ≤ E then hH.eigenvectorBasis rfl i else 0 := by
  classical
  simp only [energyProjection, LinearMap.sum_apply, outer_apply,
    (hH.eigenvectorBasis rfl).inner_eq_ite, ite_smul, one_smul, zero_smul]
  simp

/-- Every eigenvector of energy `a` is retained or killed according to the threshold. -/
theorem energyProjection_apply_of_eigenvector (hH : H.IsSymmetric) {v : S.state} {a : ℝ}
    (hv : H v = (a : ℂ) • v) (E : ℝ) :
    energyProjection H hH E v = if a ≤ E then v else 0 := by
  let b := hH.eigenvectorBasis rfl
  have hz (i) (hne : a ≠ hH.eigenvalues rfl i) : b.repr v i = 0 := by
    have h := hH.eigenvectorBasis_apply_self_apply rfl v i
    rw [hv, map_smul] at h
    change (a : ℂ) * b.repr v i = _ at h
    by_contra hn
    exact hne (Complex.ofReal_injective (mul_right_cancel₀ hn h))
  conv_lhs => rw [← b.sum_repr v, map_sum]
  conv_rhs => rw [← b.sum_repr v]
  split_ifs with ha
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : hH.eigenvalues rfl i ≤ E
    · simp [map_smul, b, energyProjection_basis, hi]
    · simp [hz i (fun h ↦ hi (h ▸ ha))]
  · apply Finset.sum_eq_zero
    intro i _
    by_cases hi : hH.eigenvalues rfl i ≤ E
    · simp [hz i (fun h ↦ ha (h ▸ hi))]
    · simp [map_smul, b, energyProjection_basis, hi]

/-- Two closed energy cutoffs compose to the smaller cutoff. -/
theorem energyProjection_mul (hH : H.IsSymmetric) (E F : ℝ) :
    energyProjection H hH E * energyProjection H hH F = energyProjection H hH (min E F) := by
  apply (hH.eigenvectorBasis rfl).toBasis.ext
  intro i
  simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, energyProjection_basis, le_min_iff]
  split_ifs <;> simp_all [energyProjection_basis]

/-- The energy cutoff is an orthogonal projection. -/
theorem isStarProjection_energyProjection (hH : H.IsSymmetric) (E : ℝ) :
    IsStarProjection (energyProjection H hH E) := by
  refine ⟨by simpa [IsIdempotentElem] using energyProjection_mul hH E E, ?_⟩
  change (energyProjection H hH E).adjoint = _
  simp [energyProjection, adjoint_outer]

/-- A Hamiltonian commutes with each of its energy cutoffs. -/
theorem commute_energyProjection (hH : H.IsSymmetric) (E : ℝ) :
    Commute H (energyProjection H hH E) := by
  apply (hH.eigenvectorBasis rfl).toBasis.ext
  intro i
  simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, energyProjection_basis,
    hH.apply_eigenvectorBasis, map_smul]
  split_ifs <;> simp [hH.apply_eigenvectorBasis]

/-- Exact evolution preserves every energy window. -/
theorem commute_exp_smul_energyProjection (hH : H.IsSymmetric) (E : ℝ) (z : ℂ) :
    Commute (NormedSpace.exp (z • H)) (energyProjection H hH E) :=
  ((commute_energyProjection hH E).smul_left z).exp_left

/-- The Hamiltonian compressed to the cutoff subspace has energy at most the cutoff. -/
theorem energyProjection_mul_le (hH : H.IsSymmetric) (E : ℝ) :
    energyProjection H hH E * H * energyProjection H hH E ≤ E • energyProjection H hH E := by
  classical
  let b := hH.eigenvectorBasis rfl
  rw [← sub_nonneg]
  have he : E • energyProjection H hH E - energyProjection H hH E * H * energyProjection H hH E =
      ∑ i with hH.eigenvalues rfl i ≤ E, (E - hH.eigenvalues rfl i) • outer (b i) (b i) := by
    apply b.toBasis.ext
    intro i
    simp only [OrthonormalBasis.coe_toBasis, b, LinearMap.sub_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, energyProjection_basis, LinearMap.sum_apply, outer_apply,
      (hH.eigenvectorBasis rfl).inner_eq_ite, ite_smul, one_smul, zero_smul]
    by_cases hi : hH.eigenvalues rfl i ≤ E <;>
      simp [hi, hH.apply_eigenvectorBasis, energyProjection_basis, sub_smul, smul_ite]
  rw [he]
  apply Finset.sum_nonneg
  intro i hi
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), LinearMap.nonneg_iff_isPositive]
  exact (isPositive_outer _).smul_of_nonneg (Complex.zero_le_real.mpr
    (sub_nonneg.mpr (Finset.mem_filter.mp hi).2))

/-- Compression of any summand dominated by the Hamiltonian obeys the same cutoff. -/
theorem energyProjection_mul_le_of_le {A : Operator S} (hH : H.IsSymmetric) (hA : A ≤ H) (E : ℝ) :
    energyProjection H hH E * A * energyProjection H hH E ≤ E • energyProjection H hH E :=
  ((isStarProjection_energyProjection hH E).isSelfAdjoint.conjugate_le_conjugate hA).trans
    (energyProjection_mul_le hH E)

end Qudit.Operator
