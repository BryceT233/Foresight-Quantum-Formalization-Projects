/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.Sequential
public import FQFP.CQM.Qudit.Measurement.ClassicalRegister
import FQFP.CQM.Qudit.Channel.Dilation.Extension

/-!
# Preparing joint ensembles from a purification

An instrument on the purifying system can prepare any labelled family of joint
outputs whose average retained marginal is the original one. Store the label as
a quantum register, realize the extension by a channel and read the register.
The branch formula includes zero weights and allows different local dimensions.
-/

public section

open CategoryTheory MonoidalCategory

namespace Qudit

variable {A B C D : Qudit} {ι : Type*} [Fintype ι]

private lemma read_after_assoc [DecidableEq ι] (b : OrthonormalBasis ι ℂ D.state)
    (X : Operator (A ⊗ C)) (i j : ι) :
    Superoperator.tensor (LinearMap.id : Superoperator A A) ((Instrument.read C b).branch i)
      (Superoperator.relabel (TensorProduct.assocIsometry ℂ A.state C.state D.state)
        (Operator.tensor X (Operator.outer (b j) (b j)))) = if i = j then X else 0 := by
  induction X using Operator.tensor_induction_on with
  | htensor X Y =>
    rw [Superoperator.relabel_assoc_tensor, Superoperator.tensor_apply,
      Instrument.read_branch_tensor, LinearMap.id_apply]
    split
    · rfl
    · exact map_zero (Operator.tensorBilinear A C X)
  | hadd X Y hx hy =>
    have he (Z : Operator D) : Operator.tensor (X + Y) Z =
        Operator.tensor X Z + Operator.tensor Y Z :=
      map_add ((Operator.tensorBilinear (A ⊗ C) D).flip Z) X Y
    rw [he, map_add, map_add, hx, hy]
    split <;> simp

private lemma read_flagged (b : OrthonormalBasis ι ℂ D.state)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (τ : ι → Density (A ⊗ C)) (i : ι) :
    let σ := Density.flaggedMixture b p hp hs τ
    ((Instrument.read C b).tensorLeft (QuantumChannel.id A)).branch i
      (σ.map (α_ A C D).hom).op = (p i : ℂ) • (τ i).op := by
  classical
  intro σ
  change Superoperator.tensor (LinearMap.id : Superoperator A A) ((Instrument.read C b).branch i)
    (Superoperator.conjugate (H := (A ⊗ C) ⊗ D) (K := A ⊗ (C ⊗ D))
      (TensorProduct.assocIsometry ℂ A.state C.state D.state).toLinearMap σ.op) = _
  rw [← Superoperator.relabel_eq_conjugate]
  simp only [σ, Density.flaggedMixture, Density.op_mixture, Density.op_tensor,
    Density.op_pure, UnitState.coe_ofBasis, map_sum, map_smul, read_after_assoc]
  simp

/-- A measurement on the auxiliary part of a purification produces the specified
joint ensemble whenever its average marginal agrees with the retained state. -/
theorem UnitState.exists_instrument_of_marginal (ψ : UnitState (A ⊗ B))
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (τ : ι → Density (A ⊗ C))
    (h : (Density.pure ψ).partialTraceRight =
      Density.mixture p hp hs (fun i => (τ i).partialTraceRight)) :
    ∃ I : Instrument B C ι, ∀ i,
      (I.tensorLeft (QuantumChannel.id A)).branch i (Density.pure ψ).op =
        (p i : ℂ) • (τ i).op := by
  classical
  let D := std (Fintype.card ι)
  let b : OrthonormalBasis ι ℂ D.state :=
    (ZBasis (Fintype.card ι)).reindex (Fintype.equivFin ι).symm
  let σ := Density.flaggedMixture b p hp hs τ
  let ξ := σ.map (α_ A C D).hom
  have he : (Density.pure ψ).partialTraceRight = ξ.partialTraceRight := by
    have hu := congrArg Density.partialTraceRight
      (QuantumChannel.partialTraceRight_map_associator_inv ξ)
    rw [QuantumChannel.partialTraceRight_map_tensor, QuantumChannel.map_id,
      show ξ.map (α_ A C D).inv = σ from σ.map_hom_inv _,
      Density.partialTraceRight_flaggedMixture] at hu
    rw [← hu, h, ← QuantumChannel.map_partialTraceRight, QuantumChannel.map_mixture]
    rfl
  obtain ⟨Φ, hΦ⟩ := QuantumChannel.exists_channel_of_extension ψ ξ he
  refine ⟨(Instrument.read C b).preprocess Φ, fun i => ?_⟩
  have hb : (((Instrument.read C b).preprocess Φ).tensorLeft (QuantumChannel.id A)).branch i =
      ((Instrument.read C b).tensorLeft (QuantumChannel.id A)).branch i ∘ₗ
        ((QuantumChannel.id A).tensor Φ).toSuperoperator := by
    apply Operator.tensor_ext
    intro X Y
    change Superoperator.tensor (LinearMap.id : Superoperator A A)
        ((Instrument.read C b).branch i ∘ₗ Φ.toSuperoperator) (Operator.tensor X Y) =
      Superoperator.tensor (LinearMap.id : Superoperator A A) ((Instrument.read C b).branch i)
        (Superoperator.tensor (LinearMap.id : Superoperator A A) Φ.toSuperoperator
          (Operator.tensor X Y))
    simp only [Superoperator.tensor_apply, LinearMap.comp_apply, LinearMap.id_apply]
  rw [hb, LinearMap.comp_apply, ← QuantumChannel.op_map, hΦ]
  exact read_flagged b p hp hs τ i

end Qudit
