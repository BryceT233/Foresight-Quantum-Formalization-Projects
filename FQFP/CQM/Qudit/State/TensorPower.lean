/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg, Leonardo A. Lessa, Rodolfo R. Soldati
-/

/-
leanprover-community/physlib @ 101e93cf91f0304f5ab9bfbfdec6cebcc031f7cd
QuantumInfo/ResourceTheory/FreeState.lean: tensor powers of states and their product law.
-/

/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/ProductStateCode.lean: product inputs with one density per site.
-/

/-
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Superoperator
public import FQFP.CQM.Qudit.TensorRegister

/-!
# Independent states on tensor powers

The power counts physical sites. The append map concatenates two
consecutive blocks, preserving their order.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory DaggerCategory

namespace Qudit

/-- Concatenate consecutive blocks, preserving site order. -/
def tensorCopiesAppend (H : Qudit) : (a b : ℕ) →
    tensorCopies H a ⊗ tensorCopies H b ⟶ tensorCopies H (b + a)
  | 0, b => (λ_ (tensorCopies H b)).hom
  | a + 1, b => (α_ H (tensorCopies H a) (tensorCopies H b)).hom ≫
      (𝟙 H ⊗ₘ tensorCopiesAppend H a b)

instance (H : Qudit) (a b : ℕ) : IsUnitary (tensorCopiesAppend H a b) := by
  induction a with
  | zero => change IsUnitary (λ_ (tensorCopies H b)).hom; infer_instance
  | succ a ih =>
    have : IsUnitary (tensorCopiesAppend H a b) := ih
    change IsUnitary ((α_ H (tensorCopies H a) (tensorCopies H b)).hom ≫
      (𝟙 H ⊗ₘ tensorCopiesAppend H a b))
    infer_instance

namespace Density

variable {H K L M : Qudit}

/-- Isometric evolution of a product state acts independently on its two factors. -/
lemma map_tensor (ρ : Density H) (σ : Density K) (f : H ⟶ L) (g : K ⟶ M)
    [IsIsometry f] [IsIsometry g] :
    (ρ.tensor σ).map (f ⊗ₘ g) = (ρ.map f).tensor (σ.map g) := by
  apply Density.ext
  change Superoperator.conjugate (f ⊗ₘ g).hom (Operator.tensor ρ.op σ.op) = _
  rw [hom_tensorHom, Superoperator.conjugate_tensor, Superoperator.tensor_apply]
  rfl

/-- Reassociation preserves the factors of a product state. -/
lemma map_associator_tensor (ρ : Density H) (σ : Density K) (τ : Density L) :
    ((ρ.tensor σ).tensor τ).map (α_ H K L).hom = ρ.tensor (σ.tensor τ) := by
  apply Density.ext
  change Superoperator.conjugate (α_ H K L).hom.hom (Operator.tensor
    (Operator.tensor ρ.op σ.op) τ.op) = _
  rw [hom_hom_associator, ← TensorProduct.toLinearEquiv_assocIsometry]
  exact (DFunLike.congr_fun (Superoperator.relabel_eq_conjugate _).symm _).trans
    (Superoperator.relabel_assoc_tensor _ _ _)

/-- The unique normalized state on the empty register. -/
def tensorUnit : Density (𝟙_ Qudit) :=
  Density.pure ⟨(1 : ℂ), by change inner ℂ (1 : ℂ) 1 = 1; simp⟩

/-- The operator of the empty register state is the identity. -/
lemma op_tensorUnit : tensorUnit.op = 1 := by
  apply LinearMap.ext
  intro z
  change Operator.outer (H := 𝟙_ Qudit) (1 : ℂ) (1 : ℂ) z = z
  simp [Operator.outer_apply]

/-- Product state with a possibly different density at each site. -/
def product : {m : ℕ} → (Fin m → Density H) → Density (Qudit.tensorCopies H m)
  | 0, _ => Density.tensorUnit
  | m + 1, ρ => (ρ 0).tensor (product (m := m) (Fin.tail ρ))

/-- The independent input on exactly the given number of sites. -/
def tensorCopies (ρ : Density H) : (n : ℕ) → Density (Qudit.tensorCopies H n)
  | 0 => tensorUnit
  | n + 1 => ρ.tensor (ρ.tensorCopies n)

/-- A constant product family is the corresponding tensor power, including the empty block. -/
lemma product_const (ρ : Density H) (n : ℕ) :
    product (fun _ : Fin n => ρ) = ρ.tensorCopies n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Density.tensor ρ) ih

/-- Removing the unit from a one-site register recovers its density state. -/
lemma tensorCopies_one_map (ρ : Density H) : (ρ.tensorCopies 1).map (ρ_ H).hom = ρ := by
  apply Density.ext
  change Superoperator.conjugate (ρ_ H).hom.hom (Operator.tensor ρ.op tensorUnit.op) = _
  rw [hom_hom_rightUnitor, ← TensorProduct.toLinearEquiv_ridIsometry, op_tensorUnit]
  exact (DFunLike.congr_fun (Superoperator.relabel_eq_conjugate _).symm _).trans
    (by simp [Superoperator.relabel_rid_tensor])

/-- Adding the tensor unit to a one-site state is unitary transport. -/
lemma tensorCopies_one_eq_map (ρ : Density H) : ρ.tensorCopies 1 = ρ.map (ρ_ H).inv := by
  calc
    _ = ((ρ.tensorCopies 1).map (ρ_ H).hom).map (ρ_ H).inv :=
      (map_hom_inv (ρ_ H) (ρ.tensorCopies 1)).symm
    _ = _ := congrArg (fun σ => σ.map (ρ_ H).inv) ρ.tensorCopies_one_map

/-- Reinserting the unit after unitarily removing it recovers the register state. -/
lemma tensorCopies_one_of_map (ρ : Density (Qudit.tensorCopies H 1)) :
    (ρ.map (ρ_ H).hom).tensorCopies 1 = ρ :=
  (ρ.map (ρ_ H).hom).tensorCopies_one_eq_map.trans (map_hom_inv (ρ_ H) ρ)

/-- Appending adjacent blocks of an independent state gives the larger independent state. -/
lemma tensorCopies_append (ρ : Density H) (a b : ℕ) :
    ((ρ.tensorCopies a).tensor (ρ.tensorCopies b)).map (tensorCopiesAppend H a b) =
      ρ.tensorCopies (b + a) := by
  induction a with
  | zero =>
    apply Density.ext
    change Superoperator.conjugate (λ_ (Qudit.tensorCopies H b)).hom.hom
      (Operator.tensor tensorUnit.op (ρ.tensorCopies b).op) = _
    rw [hom_hom_leftUnitor, ← TensorProduct.toLinearEquiv_lidIsometry, op_tensorUnit]
    exact (DFunLike.congr_fun (Superoperator.relabel_eq_conjugate _).symm _).trans
      (by simp [Superoperator.relabel_lid_tensor])
  | succ a ih =>
    change (((ρ.tensor (ρ.tensorCopies a)).tensor (ρ.tensorCopies b)).map
      ((α_ H (Qudit.tensorCopies H a) (Qudit.tensorCopies H b)).hom ≫
        (𝟙 H ⊗ₘ tensorCopiesAppend H a b))) = ρ.tensor (ρ.tensorCopies (b + a))
    rw [map_comp, map_associator_tensor, map_tensor, map_id, ih]

end Density

end Qudit
