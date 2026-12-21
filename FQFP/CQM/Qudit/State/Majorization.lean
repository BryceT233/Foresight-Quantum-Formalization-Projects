/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/StateMajorization.lean: spectral majorization and realization by
unitary changes of eigenbasis.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Spectral.Excess
public import FQFP.CQM.Qudit.Channel.RandomUnitary
import FQFP.CQM.Qudit.Error.UnitaryEvolution
import FQFP.CQM.Qudit.State.Spectral.Tensor

/-!
# Spectral majorization of density operators

The diagonal of any state in any orthonormal basis is majorized by its spectrum.
This also bounds every mixture of unitary images. Conversely, permutations of the
spectrum become unitary changes of eigenbasis, giving a random unitary channel
that sends `σ` to `ρ` precisely when `ρ.Majorize σ`.
-/

@[expose] public noncomputable section

open CategoryTheory DaggerCategory
open Matrix

namespace Qudit.Density

variable {H : Qudit} {ρ σ τ : Density H}

/-- Spectral majorization, oriented so that the more mixed state comes first. -/
def Majorize (ρ σ : Density H) : Prop :=
  _root_.Majorize ρ.eigenvalue σ.eigenvalue

/-- Each state is majorized by itself. -/
@[refl] theorem Majorize.refl (ρ : Density H) : ρ.Majorize ρ :=
  _root_.Majorize.refl _

/-- Spectral majorization is transitive. -/
theorem Majorize.trans (h : ρ.Majorize σ) (g : σ.Majorize τ) : ρ.Majorize τ :=
  _root_.Majorize.trans h g

/-- A nonnegative threshold ignores any zero eigenvalues added by an embedding. -/
theorem majorize_iff_spectralExcess_le (ρ σ : Density H) :
    ρ.Majorize σ ↔ ∀ t : ℝ, 0 ≤ t → ρ.spectralExcess t ≤ σ.spectralExcess t := by
  rw [Majorize, majorize_iff_forall_tailSum_nonneg ρ.eigenvalue_nonneg σ.eigenvalue_nonneg,
    ρ.sum_eigenvalue, σ.sum_eigenvalue, and_iff_left rfl]
  rfl

/-- Unitary transport preserves the spectrum up to permutation. -/
theorem majorize_map_unitary (ρ : Density H) (U : H ⟶ H) [IsUnitary U] :
    (ρ.map U).Majorize ρ := by
  obtain ⟨e, he⟩ := ρ.exists_equiv_eigenvalue_map_unitary U
  exact (_root_.Majorize.comp_perm_left e).mp
    (show _root_.Majorize ((ρ.map U).eigenvalue ∘ e) ρ.eigenvalue from
      (funext he).symm ▸ _root_.Majorize.refl _)

/-- A state majorizing each member of an ensemble also majorizes their mixture. -/
theorem majorize_mixture {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (θ : ι → Density H) (h : ∀ i, (θ i).Majorize σ) :
    (mixture p hp hs θ).Majorize σ := by
  refine (majorize_iff_spectralExcess_le _ _).mpr fun t ht => ?_
  exact (Ensemble.ofWeights p hp hs θ).spectralExcess_mix_le_of_forall fun i _ =>
    (majorize_iff_spectralExcess_le _ _).mp (h i) t ht

/-- A convex combination of unitary conjugates is majorized by the original state. -/
theorem majorize_of_op_eq_sum_unitary_conj {ι : Type*} [Fintype ι] {p : ι → ℝ}
    {U : ι → unitary (Operator H)} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (h : ρ.op = ∑ i, (p i : ℂ) • ((U i).val * σ.op * star (U i).val)) :
    ρ.Majorize σ := by
  have he : ρ = mixture p hp hs (fun i => σ.map (unitaryHom (U i))) := Density.ext h
  rw [he]
  exact majorize_mixture hp hs _ fun i => σ.majorize_map_unitary _

/-- Every spectral majorization has a realization as a finite mixture of unitary images.
The unitaries carry the permuted eigenbasis of `σ` onto that of `ρ`. -/
theorem Majorize.exists_mixture_map (h : ρ.Majorize σ) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (U : ι → (H ⟶ H)) (_ : ∀ i, IsUnitary (U i))
      (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1), ρ = mixture p hp hs (fun i => σ.map (U i)) := by
  obtain ⟨w, hw, hw1, he⟩ := majorize_iff_exists_sum_perm.mp h
  let I := Fin (Module.finrank ℂ H.state)
  let e (π : Equiv.Perm I) := σ.eigenbasis.equiv ρ.eigenbasis π.symm
  let U (π : Equiv.Perm I) : H ⟶ H := (isoMk (e π).toLinearEquiv).hom
  have hU (π : Equiv.Perm I) : IsUnitary (U π) := isUnitary_isoMk_coe_LIEquiv (e π)
  refine ⟨Equiv.Perm I, inferInstance, w, U, hU, hw, hw1, Density.ext ?_⟩
  apply ρ.eigenbasis.toBasis.ext
  intro k
  have hterm (π : Equiv.Perm I) :
      (σ.map (U π)).op (ρ.eigenbasis k) = (σ.eigenvalue (π k) : ℂ) • ρ.eigenbasis k := by
    have hm : (U π).hom (σ.eigenbasis (π k)) = ρ.eigenbasis k := by
      change e π (σ.eigenbasis (π k)) = _
      simp only [e, OrthonormalBasis.equiv_apply_basis, Equiv.symm_apply_apply]
    rw [← hm, op_map_apply, apply_eigenbasis, map_smul]
  have hwk := congrFun he k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.permMatrix_mulVec,
    Function.comp_apply] at hwk
  simp only [OrthonormalBasis.coe_toBasis, apply_eigenbasis, hwk, op_mixture,
    LinearMap.sum_apply, LinearMap.smul_apply, hterm, smul_smul, ← Finset.sum_smul,
    Complex.ofReal_sum, Complex.ofReal_mul]
  rfl

/-- Operator form of spectral majorization with explicit normalized weights. -/
theorem majorize_iff_exists_sum_unitary_conj (ρ σ : Density H) :
    ρ.Majorize σ ↔ ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (U : ι → unitary (Operator H)),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
        ρ.op = ∑ i, (p i : ℂ) • ((U i).val * σ.op * star (U i).val) := by
  constructor
  · intro h
    obtain ⟨ι, _, p, U, hU, hp, hs, he⟩ := h.exists_mixture_map
    have hu (i : ι) : (U i).hom ∈ unitary (Operator H) :=
      Unitary.mem_iff.mpr ⟨congrArg Hom.hom (IsIsometry.comp_dagger_eq_id (U i)),
        congrArg Hom.hom (IsUnitary.dagger_comp_eq_id (U i))⟩
    exact ⟨ι, inferInstance, p, fun i => ⟨_, hu i⟩, hp, hs, congrArg Density.op he⟩
  · rintro ⟨ι, _, p, U, hp, hs, he⟩
    exact majorize_of_op_eq_sum_unitary_conj (U := U) hp hs he

end Qudit.Density

namespace Qudit.QuantumChannel

variable {H : Qudit}

/-- A random unitary channel acts by the corresponding mixture of unitary conjugates. -/
lemma op_map_randomUnitaryOfDistribution {ι : Type*} [Fintype ι] (p : Convexity.StdSimplex ℝ ι)
    (U : ι → unitary (Operator H)) (σ : Density H) :
    ((randomUnitaryOfDistribution p U).map σ).op =
      ∑ i, (p.weights i : ℂ) • ((U i).val * σ.op * star (U i).val) := by
  rw [op_map, toSuperoperator_randomUnitaryOfDistribution, LinearMap.sum_apply]
  rfl

end Qudit.QuantumChannel

namespace Qudit.Density

/-- A state is majorized by another iff a random unitary channel maps the latter to it. -/
theorem majorize_iff_exists_randomUnitary {H : Qudit} (ρ σ : Density H) :
    ρ.Majorize σ ↔ ∃ (ι : Type) (_ : Fintype ι) (p : Convexity.StdSimplex ℝ ι)
      (U : ι → unitary (Qudit.Operator H)),
      ρ = (Qudit.QuantumChannel.randomUnitaryOfDistribution p U).map σ := by
  constructor
  · intro h
    obtain ⟨ι, _, p, U, hp, hs, he⟩ := (majorize_iff_exists_sum_unitary_conj ρ σ).mp h
    refine ⟨ι, inferInstance, .ofWeights p hp hs, U, Density.ext ?_⟩
    rw [QuantumChannel.op_map_randomUnitaryOfDistribution]
    exact he
  · rintro ⟨ι, _, p, U, rfl⟩
    exact majorize_of_op_eq_sum_unitary_conj (U := U) p.weights_nonneg p.total_of_fintype
      (QuantumChannel.op_map_randomUnitaryOfDistribution p U σ)

end Qudit.Density
