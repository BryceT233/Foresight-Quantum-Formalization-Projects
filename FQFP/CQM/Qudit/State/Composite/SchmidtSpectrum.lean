/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/SchmidtReducedSpectrum.lean: recover spectra from a given expansion.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Composite.LocalUnitary
public import FQFP.CQM.Qudit.State.Purification.Mixture
public import FQFP.CQM.Qudit.Entropy.Basic

/-! # Spectral invariants from a specified Schmidt decomposition -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Qudit.UnitState.IsSchmidtDecomposition

variable {H K : Qudit} {ι : Type*} [Fintype ι] {ψ : UnitState (H ⊗ K)}
  {s : ι → ℝ} {u : ι → H.state} {v : ι → K.state}

/-- Record the Schmidt labels in a minimal reference register. The reference basis is
complete even when the given local vectors only span a proper subspace. -/
theorem nonzeroEigenvalues_partialTraceRight (h : ψ.IsSchmidtDecomposition s u v) :
    (Density.pure ψ).partialTraceRight.nonzeroEigenvalues =
      Finset.univ.val.map (fun i => s i ^ 2) := by
  classical
  let b := (ZBasis (Fintype.card ι)).reindex (Fintype.equivFin ι).symm
  let x (i : ι) : UnitState H :=
    ⟨u i, inner_self_eq_one_of_norm_eq_one (h.orthonormal_left.1 i)⟩
  let p := purifyMixture b (fun i => s i ^ 2) (fun i => sq_nonneg _) h.sum_sq x
  have hp : p.IsSchmidtDecomposition s u b := by
    refine ⟨h.positive, h.orthonormal_left, b.orthonormal, h.sum_sq, ?_⟩
    simp only [p, purifyMixture, x, Real.sqrt_sq (h.positive _).le, TensorProduct.smul_tmul']
  have he : (Density.pure ψ).partialTraceRight = (Density.pure p).partialTraceRight :=
    Density.ext (h.op_partialTraceRight.trans hp.op_partialTraceRight.symm)
  have hd (i : ι) : (Density.pure p).partialTraceLeft.op (b i) =
      ((s i ^ 2 : ℝ) : ℂ) • b i := by
    rw [hp.op_partialTraceLeft]
    simp [LinearMap.sum_apply, Operator.outer_apply, b.inner_eq_ite]
  rw [he, Density.nonzeroEigenvalues_partialTraceRight_eq_partialTraceLeft,
    Density.nonzeroEigenvalues, Density.eigenvalues_eq_of_eigenbasis _ b _ hd]
  exact Multiset.filter_eq_self.mpr fun a ha => by
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
    exact pow_ne_zero _ (h.positive i).ne'

lemma nonzeroEigenvalues_partialTraceLeft (h : ψ.IsSchmidtDecomposition s u v) :
    (Density.pure ψ).partialTraceLeft.nonzeroEigenvalues =
      Finset.univ.val.map (fun i => s i ^ 2) :=
  (Density.nonzeroEigenvalues_partialTraceRight_eq_partialTraceLeft ψ).symm.trans
    h.nonzeroEigenvalues_partialTraceRight

/-- The coefficient multiset is independent of basis choices in degenerate eigenspaces. -/
lemma schmidtCoefficients_eq (h : ψ.IsSchmidtDecomposition s u v) :
    ψ.schmidtCoefficients = Finset.univ.val.map s := by
  rw [schmidtCoefficients_eq_map_sqrt, h.nonzeroEigenvalues_partialTraceRight, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => Real.sqrt_sq (h.positive i).le

lemma schmidtRank_eq (h : ψ.IsSchmidtDecomposition s u v) :
    ψ.schmidtRank = Fintype.card ι := by
  rw [← card_schmidtCoefficients, h.schmidtCoefficients_eq, Multiset.card_map]
  exact Finset.card_univ

/-- Entanglement entropy in nats, computed directly from the supplied coefficients. -/
lemma vonNeumannEntropy_eq (h : ψ.IsSchmidtDecomposition s u v) :
    (Density.pure ψ).partialTraceRight.vonNeumannEntropy =
      ∑ i, Real.negMulLog (s i ^ 2) := by
  rw [Density.vonNeumannEntropy_eq_sum_nonzeroEigenvalues,
    h.nonzeroEigenvalues_partialTraceRight, Multiset.map_map]
  rfl

end Qudit.UnitState.IsSchmidtDecomposition
