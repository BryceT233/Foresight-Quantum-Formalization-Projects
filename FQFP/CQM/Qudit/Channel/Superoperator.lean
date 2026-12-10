/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-
Physlib reference for linear maps on operators and their tensor product.
leanprover-community/physlib @ adccea9195c7c347a5f8cde1ddf6874f89ea6a9a
QuantumInfo/Channels/MatrixMap.lean

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Composite.Basic
public import Mathlib.LinearAlgebra.Contraction

/-!
# Linear maps between qudit operator spaces

Superoperators act on operators, separately from the pure processes of `Qudit`.
Their tensor product is transported through Mathlib's canonical `homTensorHomEquiv`.
No basis or positivity assumption is needed for these algebraic constructions.

## Main definitions and results

* `Qudit.Superoperator`: complex-linear maps between qudit operator spaces.
* `Qudit.Superoperator.tensor`: the canonical tensor product of superoperators.
* `Qudit.Superoperator.conjugate`: conjugation by a linear map and its adjoint.
* `Qudit.Superoperator.tensor_comp`: tensor products respect sequential composition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace Qudit

noncomputable section

/-- A complex-linear map between operator spaces. -/
abbrev Superoperator (H K : Qudit) := Operator H →ₗ[ℂ] Operator K

namespace Operator

/-- The canonical tensor equivalence for finite-dimensional operator spaces. -/
def tensorEquiv (H K : Qudit) :
    Operator H ⊗[ℂ] Operator K ≃ₗ[ℂ] Operator (H ⊗ K) :=
  homTensorHomEquiv ℂ H.state K.state H.state K.state

/-- The canonical equivalence sends a simple tensor to the product operator. -/
lemma tensorEquiv_tmul {H K : Qudit} (A : Operator H) (B : Operator K) :
    tensorEquiv H K (A ⊗ₜ B) = tensor A B := rfl

/-- Linear maps on composite operators are determined on product operators. -/
lemma tensor_ext {H K : Qudit} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f g : Operator (H ⊗ K) →ₗ[ℂ] V}
    (h : ∀ A B, f (tensor A B) = g (tensor A B)) : f = g := by
  apply (LinearMap.cancel_right (tensorEquiv H K).surjective).mp
  exact TensorProduct.ext' h

/-- Every operator on a composite space is a finite sum of product operators. -/
lemma tensor_induction_on {H K : Qudit} (A : Operator (H ⊗ K))
    {p : Operator (H ⊗ K) → Prop} (htensor : ∀ B C, p (tensor B C))
    (hadd : ∀ B C, p B → p C → p (B + C)) : p A := by
  obtain ⟨x, rfl⟩ := (tensorEquiv H K).surjective A
  induction x using TensorProduct.inductionOn with
  | tmul B C => exact htensor B C
  | add x y hx hy => simpa only [map_add] using hadd _ _ hx hy

/-- Linear maps on a left-associated triple are determined on triple product operators. -/
lemma tensor_ext_threefold {H K L : Qudit} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f g : Operator ((H ⊗ K) ⊗ L) →ₗ[ℂ] V}
    (h : ∀ A B C, f (tensor (tensor A B) C) = g (tensor (tensor A B) C)) : f = g := by
  apply tensor_ext
  intro AB C
  let t := (tensorBilinear (H ⊗ K) L).flip C
  have ht : f.comp t = g.comp t := tensor_ext (fun A B => h A B C)
  exact LinearMap.congr_fun ht AB

end Operator

namespace Superoperator

variable {H K L M N P : Qudit}

/-- Interpret a linear map between categorical endomorphism spaces as a qudit superoperator. -/
def endLinearEquiv (H K : Qudit) :
    (End H →ₗ[ℂ] End K) ≃ₗ[ℂ] Superoperator H K :=
  (endAlgEquiv H).toLinearEquiv.arrowCongr (endAlgEquiv K).toLinearEquiv

/-- Interpretation commutes with applying a superoperator to a categorical operator. -/
@[simp] lemma endLinearEquiv_apply (Φ : End H →ₗ[ℂ] End K)
    (A : End H) :
    endLinearEquiv H K Φ A.asHom.hom = (Φ A).asHom.hom := by
  change endAlgEquiv K (Φ ((endAlgEquiv H).symm (endAlgEquiv H A))) = endAlgEquiv K (Φ A)
  rw [AlgEquiv.symm_apply_apply]

/-- Tensor two superoperators using the canonical operator tensor equivalences. -/
def tensor (Φ : Superoperator H K) (Ψ : Superoperator L M) :
    Superoperator (H ⊗ L) (K ⊗ M) :=
  (Operator.tensorEquiv K M).toLinearMap ∘ₗ TensorProduct.map Φ Ψ ∘ₗ
    (Operator.tensorEquiv H L).symm.toLinearMap

/-- The tensor product of superoperators as a complex bilinear map. -/
def tensorBilinear (H K L M : Qudit) : Superoperator H K →ₗ[ℂ] Superoperator L M →ₗ[ℂ]
    Superoperator (H ⊗ L) (K ⊗ M) :=
  let tensorMap :=
    TensorProduct.mapBilinear (RingHom.id ℂ) (Operator H) (Operator L) (Operator K) (Operator M)
  tensorMap.compr₂ₛₗ ((Operator.tensorEquiv H L).arrowCongr (Operator.tensorEquiv K M)).toLinearMap

/-- Evaluating the bilinear map tensors the two superoperators. -/
lemma tensorBilinear_apply (Φ : Superoperator H K) (Ψ : Superoperator L M) :
    tensorBilinear H K L M Φ Ψ = tensor Φ Ψ := rfl

/-- A product superoperator acts separately on product operators. -/
lemma tensor_apply (Φ : Superoperator H K) (Ψ : Superoperator L M)
    (A : Operator H) (B : Operator L) :
    tensor Φ Ψ (Operator.tensor A B) = Operator.tensor (Φ A) (Ψ B) := by
  change Operator.tensorEquiv K M
    (TensorProduct.map Φ Ψ ((Operator.tensorEquiv H L).symm
      (Operator.tensorEquiv H L (A ⊗ₜ B)))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul, Operator.tensorEquiv_tmul]

/-- Applying a superoperator on the retained factor commutes with discarding the other factor. -/
lemma partialTraceRight_tensor_id (Φ : Superoperator H K) (R : Qudit) :
    (Operator.partialTraceRight : Superoperator (K ⊗ R) K) ∘ₗ
        tensor Φ (LinearMap.id : Superoperator R R) =
      Φ ∘ₗ (Operator.partialTraceRight : Superoperator (H ⊗ R) H) := by
  apply Operator.tensor_ext
  intro A B
  simp only [LinearMap.comp_apply, tensor_apply, LinearMap.id_apply,
    Operator.partialTraceRight_tensor, map_smul]

/-- Tensoring identity superoperators gives the identity. -/
lemma tensor_id_id (H K : Qudit) :
    tensor (LinearMap.id : Superoperator H H) (LinearMap.id : Superoperator K K) =
      LinearMap.id := by
  apply Operator.tensor_ext
  intro A B
  rw [tensor_apply]
  rfl

/-- Tensor products commute with composition of superoperators. -/
lemma tensor_comp (Φ : Superoperator H K) (Ψ : Superoperator L M)
    (Φ' : Superoperator K N) (Ψ' : Superoperator M P) :
    tensor (Φ' ∘ₗ Φ) (Ψ' ∘ₗ Ψ) = tensor Φ' Ψ' ∘ₗ tensor Φ Ψ := by
  apply Operator.tensor_ext
  intro A B
  simp only [tensor_apply, LinearMap.comp_apply]

/-- Tensoring distributes over a finite sum in its first argument. -/
lemma tensor_sum_left {ι : Type*} (s : Finset ι) (Φ : ι → Superoperator H K)
    (Ψ : Superoperator L M) : tensor (∑ i ∈ s, Φ i) Ψ = ∑ i ∈ s, tensor (Φ i) Ψ :=
  (tensorBilinear H K L M).map_sum₂ s Φ Ψ

/-- Tensoring distributes over a finite sum in its second argument. -/
lemma tensor_sum_right {ι : Type*} (s : Finset ι) (Φ : Superoperator H K)
    (Ψ : ι → Superoperator L M) : tensor Φ (∑ i ∈ s, Ψ i) = ∑ i ∈ s, tensor Φ (Ψ i) :=
  map_sum (tensorBilinear H K L M Φ) Ψ s

/-- Tensoring distributes over subtraction in its first argument. -/
lemma tensor_sub_left (Φ Φ' : Superoperator H K) (Ψ : Superoperator L M) :
    tensor (Φ - Φ') Ψ = tensor Φ Ψ - tensor Φ' Ψ :=
  map_sub ((tensorBilinear H K L M).flip Ψ) Φ Φ'

/-- The adjoint of tensor insertion contracts against the inserted vector. -/
lemma adjoint_tensorInsertion_apply {C : Qudit} (v : C.state) (x : H.state) (y : C.state) :
    ((TensorProduct.mk ℂ H.state C.state).flip v).adjoint (x ⊗ₜ y) = inner ℂ v y • x := by
  apply ext_inner_left ℂ
  intro z
  rw [LinearMap.adjoint_inner_right]
  simp [TensorProduct.inner_tmul, inner_smul_right, mul_comm]

/-- Conjugation by an arbitrary linear process, without a normalization requirement. -/
def conjugate (f : H.state →ₗ[ℂ] K.state) : Superoperator H K where
  toFun A := f ∘ₗ A ∘ₗ f.adjoint
  map_add' A B := by simp [LinearMap.comp_add, LinearMap.add_comp]
  map_smul' c A := by simp [LinearMap.comp_smul, LinearMap.smul_comp]

/-- Conjugation acts by the process and its adjoint. -/
lemma conjugate_apply (f : H.state →ₗ[ℂ] K.state) (A : Operator H) :
    conjugate f A = f ∘ₗ A ∘ₗ f.adjoint := rfl

/-- Taking the trace of a conjugation inserts the adjoint square on the input space. -/
lemma trace_conjugate (f : H.state →ₗ[ℂ] K.state) (A : Operator H) :
    (conjugate f A).trace = Operator.trace ((f.adjoint ∘ₗ f) * A) :=
  LinearMap.trace_comp_cycle' A f f.adjoint

/-- The underlying linear map of a categorical dagger conjugation. -/
lemma hom_dagger_comp_comp (f : H ⟶ K) (A : H ⟶ H) :
    (f† ≫ A ≫ f).hom = conjugate f.hom A.hom := by
  rw [hom_comp, hom_comp, hom_dagger, conjugate_apply, LinearMap.comp_assoc]

/-- Conjugation by the identity is the identity superoperator. -/
lemma conjugate_id (H : Qudit) :
    conjugate (LinearMap.id : Operator H) = LinearMap.id := by
  ext A x
  simp [conjugate]

/-- Conjugations respect sequential composition of the underlying linear processes. -/
lemma conjugate_comp (f : H.state →ₗ[ℂ] K.state) (g : K.state →ₗ[ℂ] L.state) :
    conjugate (g ∘ₗ f) = conjugate g ∘ₗ conjugate f := by
  ext A x
  simp only [conjugate_apply, LinearMap.comp_apply, LinearMap.adjoint_comp]

/-- Product processes induce product conjugations. -/
lemma conjugate_tensor (f : H.state →ₗ[ℂ] K.state) (g : L.state →ₗ[ℂ] M.state) :
    conjugate (TensorProduct.map f g) = tensor (conjugate f) (conjugate g) := by
  apply Operator.tensor_ext
  intro A B
  rw [tensor_apply]
  change TensorProduct.map f g ∘ₗ TensorProduct.map A B ∘ₗ
    (TensorProduct.map f g).adjoint =
      TensorProduct.map (f ∘ₗ A ∘ₗ f.adjoint) (g ∘ₗ B ∘ₗ g.adjoint)
  rw [TensorProduct.adjoint_map, TensorProduct.map_comp, TensorProduct.map_comp]

/-- Tracing out the right output replaces its conjugation by an adjoint-square weight. -/
lemma partialTraceRight_conjugate_tensor (f : H.state →ₗ[ℂ] K.state)
    (g : L.state →ₗ[ℂ] M.state) (A : Operator (H ⊗ L)) :
    Operator.partialTraceRight (conjugate (TensorProduct.map f g) A) =
      conjugate f (Operator.partialTraceRight
        (Operator.oneTensorHom H L (g.adjoint ∘ₗ g) * A)) := by
  have h : Operator.partialTraceRight ∘ₗ conjugate (TensorProduct.map f g) =
      conjugate f ∘ₗ Operator.partialTraceRight ∘ₗ
        LinearMap.mulLeft ℂ (Operator.oneTensorHom H L (g.adjoint ∘ₗ g)) := by
    apply Operator.tensor_ext
    intro B C
    simp only [LinearMap.comp_apply, conjugate_tensor, tensor_apply,
      Operator.partialTraceRight_tensor, trace_conjugate, LinearMap.mulLeft_apply,
      Operator.oneTensorHom_apply, Operator.tensor_mul_tensor, one_mul, map_smul]
  exact LinearMap.congr_fun h A

/-- Tracing out the left output replaces its conjugation by an adjoint-square weight. -/
lemma partialTraceLeft_conjugate_tensor (f : H.state →ₗ[ℂ] K.state)
    (g : L.state →ₗ[ℂ] M.state) (A : Operator (H ⊗ L)) :
    Operator.partialTraceLeft (conjugate (TensorProduct.map f g) A) =
      conjugate g (Operator.partialTraceLeft
        (Operator.tensorOneHom H L (f.adjoint ∘ₗ f) * A)) := by
  have h : Operator.partialTraceLeft ∘ₗ conjugate (TensorProduct.map f g) =
      conjugate g ∘ₗ Operator.partialTraceLeft ∘ₗ
        LinearMap.mulLeft ℂ (Operator.tensorOneHom H L (f.adjoint ∘ₗ f)) := by
    apply Operator.tensor_ext
    intro B C
    simp only [LinearMap.comp_apply, conjugate_tensor, tensor_apply,
      Operator.partialTraceLeft_tensor, trace_conjugate, LinearMap.mulLeft_apply,
      Operator.tensorOneHom_apply, Operator.tensor_mul_tensor, one_mul, map_smul]
  exact LinearMap.congr_fun h A

open DaggerCategory in
/-- With an isometry on the right, the left marginal evolves by the left map alone. -/
lemma partialTraceRight_conjugate_tensorHom (f : H ⟶ K) (g : L ⟶ M) [IsIsometry g]
    (A : Operator (H ⊗ L)) :
    Operator.partialTraceRight (conjugate (f ⊗ₘ g).hom A) =
      conjugate f.hom (Operator.partialTraceRight A) := by
  rw [hom_tensorHom, partialTraceRight_conjugate_tensor, hom_adjoint_comp_of_isIsometry,
    show (LinearMap.id : Operator L) = 1 from rfl, map_one, one_mul]

open DaggerCategory in
/-- With an isometry on the left, the right marginal evolves by the right map alone. -/
lemma partialTraceLeft_conjugate_tensorHom (f : H ⟶ K) (g : L ⟶ M) [IsIsometry f]
    (A : Operator (H ⊗ L)) :
    Operator.partialTraceLeft (conjugate (f ⊗ₘ g).hom A) =
      conjugate g.hom (Operator.partialTraceLeft A) := by
  rw [hom_tensorHom, partialTraceLeft_conjugate_tensor, hom_adjoint_comp_of_isIsometry,
    show (LinearMap.id : Operator H) = 1 from rfl, map_one, one_mul]

/-- Isometric change of coordinates on operator spaces. -/
def relabel (e : H.state ≃ₗᵢ[ℂ] K.state) : Superoperator H K :=
  e.toLinearEquiv.conj.toLinearMap

/-- Isometric relabeling as an equivalence of operator star algebras. -/
def relabelEquiv (e : H.state ≃ₗᵢ[ℂ] K.state) : Operator H ≃⋆ₐ[ℂ] Operator K :=
  .ofAlgEquiv (e.toLinearEquiv.conjAlgEquiv ℂ) fun A => by
    change e.toLinearMap ∘ₗ A.adjoint ∘ₗ e.symm.toLinearMap =
      (e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap).adjoint
    simp only [LinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm,
      LinearIsometryEquiv.symm_symm, LinearMap.comp_assoc]

/-- Forgetting the multiplicative and adjoint structure gives the relabeling superoperator. -/
lemma relabelEquiv_apply (e : H.state ≃ₗᵢ[ℂ] K.state) (A : Operator H) :
    relabelEquiv e A = relabel e A := rfl

/-- Isometric relabeling agrees with conjugation by the isometry. -/
lemma relabel_eq_conjugate (e : H.state ≃ₗᵢ[ℂ] K.state) :
    relabel e = conjugate e.toLinearMap := by
  ext A x
  simp [relabel, conjugate, LinearEquiv.conj_apply_apply,
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]

/-- Isometric relabeling preserves operator positivity. -/
lemma isPositive_relabel (e : H.state ≃ₗᵢ[ℂ] K.state) {A : Operator H}
    (hA : A.IsPositive) : (relabel e A).IsPositive := by
  rw [relabel_eq_conjugate]
  exact hA.conj_adjoint e.toLinearMap

/-- The left unit constraint scales the right factor by the value of the scalar operator at one. -/
lemma relabel_lid_tensor (A : ℂ →ₗ[ℂ] ℂ) (B : Operator H) :
    relabel (TensorProduct.lidIsometry ℂ H.state) (Operator.tensor (H := 𝟙_ Qudit) A B) =
      A 1 • B := by
  ext x
  change TensorProduct.lid ℂ H.state
    (TensorProduct.map A B ((TensorProduct.lid ℂ H.state).symm x)) = A 1 • B x
  rw [TensorProduct.lid_symm_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul]

/-- The right unit constraint scales the left factor by the value of the scalar operator at one. -/
lemma relabel_rid_tensor (A : Operator H) (B : ℂ →ₗ[ℂ] ℂ) :
    relabel (TensorProduct.ridIsometry ℂ H.state) (Operator.tensor (K := 𝟙_ Qudit) A B) =
      B 1 • A := by
  ext x
  change TensorProduct.rid ℂ H.state
    (TensorProduct.map A B ((TensorProduct.rid ℂ H.state).symm x)) = B 1 • A x
  rw [TensorProduct.rid_symm_apply, TensorProduct.map_tmul, TensorProduct.rid_tmul]

/-- Removing the left tensor unit commutes with applying a superoperator on the right. -/
lemma relabel_lid_comp_tensor (Φ : Superoperator H K) :
    relabel (TensorProduct.lidIsometry ℂ K.state) ∘ₗ
        tensor (LinearMap.id : Superoperator (𝟙_ Qudit) (𝟙_ Qudit)) Φ =
      Φ ∘ₗ relabel (TensorProduct.lidIsometry ℂ H.state) := by
  apply Operator.tensor_ext
  intro A B
  simp only [LinearMap.comp_apply, tensor_apply, LinearMap.id_apply, relabel_lid_tensor, map_smul]

/-- Removing the right tensor unit commutes with applying a superoperator on the left. -/
lemma relabel_rid_comp_tensor (Φ : Superoperator H K) :
    relabel (TensorProduct.ridIsometry ℂ K.state) ∘ₗ
        tensor Φ (LinearMap.id : Superoperator (𝟙_ Qudit) (𝟙_ Qudit)) =
      Φ ∘ₗ relabel (TensorProduct.ridIsometry ℂ H.state) := by
  apply Operator.tensor_ext
  intro A B
  simp only [LinearMap.comp_apply, tensor_apply, LinearMap.id_apply, relabel_rid_tensor, map_smul]

/-- Swapping the factors of an operator swaps its product components. -/
lemma relabel_comm_tensor (A : Operator H) (B : Operator K) :
    relabel (TensorProduct.commIsometry ℂ H.state K.state) (Operator.tensor A B) =
      Operator.tensor B A := by
  apply TensorProduct.ext'
  intro x y
  change (TensorProduct.comm ℂ H.state K.state)
    (TensorProduct.map A B (TensorProduct.comm ℂ K.state H.state (x ⊗ₜ y))) = _
  rw [TensorProduct.comm_tmul, TensorProduct.map_tmul, TensorProduct.comm_tmul]
  rfl

/-- Swapping the output systems of a tensor product swaps the corresponding superoperators. -/
lemma relabel_comm_comp_tensor (Φ : Superoperator H K) (Ψ : Superoperator L M) :
    relabel (TensorProduct.commIsometry ℂ K.state M.state) ∘ₗ tensor Φ Ψ =
      tensor Ψ Φ ∘ₗ relabel (TensorProduct.commIsometry ℂ H.state L.state) := by
  apply Operator.tensor_ext
  intro A B
  simp only [LinearMap.comp_apply, tensor_apply, relabel_comm_tensor]

/-- Reassociation of operator products agrees with Hilbert-space reassociation. -/
lemma relabel_assoc_tensor (A : Operator H) (B : Operator K) (C : Operator L) :
    relabel (TensorProduct.assocIsometry ℂ H.state K.state L.state)
      (Operator.tensor (Operator.tensor A B) C) =
      Operator.tensor A (Operator.tensor B C) := by
  apply LinearMap.ext
  intro x
  change (TensorProduct.assoc ℂ H.state K.state L.state)
    (TensorProduct.map (TensorProduct.map A B) C
      ((TensorProduct.assoc ℂ H.state K.state L.state).symm x)) = _
  rw [← TensorProduct.map_map_assoc, LinearEquiv.apply_symm_apply]
  rfl

/-- Reassociation commutes with the tensor product of three superoperators. -/
lemma relabel_assoc_comp_tensor (Φ : Superoperator H K) (Ψ : Superoperator L M)
    (Γ : Superoperator N P) :
    relabel (TensorProduct.assocIsometry ℂ K.state M.state P.state) ∘ₗ tensor (tensor Φ Ψ) Γ =
      tensor Φ (tensor Ψ Γ) ∘ₗ
        relabel (TensorProduct.assocIsometry ℂ H.state L.state N.state) := by
  apply Operator.tensor_ext_threefold
  intro A B C
  simp only [LinearMap.comp_apply, tensor_apply, relabel_assoc_tensor]

/-- Discarding a composite right factor agrees with two successive partial traces. -/
lemma partialTraceRight_relabel_assoc (H K L : Qudit) :
    (Operator.partialTraceRight : Superoperator (H ⊗ (K ⊗ L)) H) ∘ₗ
        relabel (TensorProduct.assocIsometry ℂ H.state K.state L.state) =
      (Operator.partialTraceRight : Superoperator (H ⊗ K) H) ∘ₗ
        (Operator.partialTraceRight : Superoperator ((H ⊗ K) ⊗ L) (H ⊗ K)) := by
  apply Operator.tensor_ext_threefold
  intro A B C
  simp only [LinearMap.comp_apply, relabel_assoc_tensor, Operator.partialTraceRight_tensor,
    Operator.trace_tensor, map_smul, smul_smul, mul_comm]

/-- Discarding the first factor after reassociation retains the other two factors. -/
lemma partialTraceLeft_relabel_assoc (H K L : Qudit) :
    (Operator.partialTraceLeft : Superoperator (H ⊗ (K ⊗ L)) (K ⊗ L)) ∘ₗ
        relabel (TensorProduct.assocIsometry ℂ H.state K.state L.state) =
      tensor (Operator.partialTraceLeft : Superoperator (H ⊗ K) K)
        (LinearMap.id : Superoperator L L) := by
  apply Operator.tensor_ext_threefold
  intro A B C
  simp only [LinearMap.comp_apply, relabel_assoc_tensor, tensor_apply,
    Operator.partialTraceLeft_tensor, LinearMap.id_apply]
  exact (TensorProduct.map_smul_left _ _ _).symm

/-- Inverse reassociation of operator products. -/
lemma relabel_assoc_symm_tensor (A : Operator H) (B : Operator K) (C : Operator L) :
    relabel (TensorProduct.assocIsometry ℂ H.state K.state L.state).symm
      (Operator.tensor A (Operator.tensor B C)) =
      Operator.tensor (Operator.tensor A B) C := by
  apply LinearMap.ext
  intro x
  change (TensorProduct.assoc ℂ H.state K.state L.state).symm
    (TensorProduct.map A (TensorProduct.map B C)
      ((TensorProduct.assoc ℂ H.state K.state L.state) x)) = _
  rw [← TensorProduct.map_map_assoc_symm, LinearEquiv.symm_apply_apply]
  rfl

/-- Tensoring identities on two ancillary factors agrees with reassociation. -/
lemma tensor_id_assoc (Φ : Superoperator H K) (L M : Qudit) :
    tensor (tensor Φ (LinearMap.id : Superoperator L L))
        (LinearMap.id : Superoperator M M) =
      relabel (TensorProduct.assocIsometry ℂ K.state L.state M.state).symm ∘ₗ
        tensor Φ (LinearMap.id : Superoperator (L ⊗ M) (L ⊗ M)) ∘ₗ
        relabel (TensorProduct.assocIsometry ℂ H.state L.state M.state) := by
  apply Operator.tensor_ext_threefold
  intro A B C
  simp only [tensor_apply, LinearMap.id_apply, LinearMap.comp_apply,
    relabel_assoc_tensor, relabel_assoc_symm_tensor]

/-- Tensoring on the left is tensoring on the right conjugated by swaps. -/
lemma id_tensor_eq_comm (Φ : Superoperator H K) (L : Qudit) :
    tensor (LinearMap.id : Superoperator L L) Φ =
      relabel (TensorProduct.commIsometry ℂ K.state L.state) ∘ₗ
        tensor Φ (LinearMap.id : Superoperator L L) ∘ₗ
        relabel (TensorProduct.commIsometry ℂ L.state H.state) := by
  apply Operator.tensor_ext
  intro A B
  simp only [tensor_apply, LinearMap.id_apply, LinearMap.comp_apply, relabel_comm_tensor]

end Superoperator

end

end Qudit
