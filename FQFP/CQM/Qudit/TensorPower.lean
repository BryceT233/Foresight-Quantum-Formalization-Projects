/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-
Physlib reference for composition of maps acting on tensor factors.
leanprover-community/physlib @ adccea9195c7c347a5f8cde1ddf6874f89ea6a9a
QuantumInfo/Channels/MatrixMap.lean
QuantumInfo/Channels/CPTP.lean

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Superoperator
public import FQFP.CQM.Qudit.State.Composite.Register

/-!
# Local operators on a finite tensor power

A nonempty register with `n` adjacent pairs has `n + 1` sites. The site and adjacent-pair
embeddings preserve products and adjoints, the local form of the finite tensor product
composition law used by Physlib QuantumInfo.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Qudit

noncomputable section

/-- Embed the operators of one site into the full tensor power. -/
def siteOp (H : Qudit) (n : ℕ) (i : Fin (n + 1)) :
    Operator H →⋆ₐ[ℂ] Operator (tensorCopies H (n + 1)) :=
  registerSiteOp (fun _ => H) i

/-- The product vector with the specified factor at each site of a nonempty register. -/
def productVector (H : Qudit) (n : ℕ) (v : Fin (n + 1) → H.state) :
    (tensorCopies H (n + 1)).state :=
  registerVector (fun _ => H) v

/-- The inner product of two product vectors factors into the local inner products. -/
theorem inner_productVector (H : Qudit) (n : ℕ) (v w : Fin (n + 1) → H.state) :
    inner ℂ (productVector H n v) (productVector H n w) = ∏ i, inner ℂ (v i) (w i) :=
  inner_registerVector (fun _ => H) v w

/-- A product of local unit vectors is a unit state on the nonempty register. -/
def UnitState.productVector {H : Qudit} (n : ℕ) (v : Fin (n + 1) → UnitState H) :
    UnitState (tensorCopies H (n + 1)) := registerProduct (fun _ => H) v

/-- The vector underlying a normalized product is the product of the underlying vectors. -/
theorem UnitState.coe_productVector {H : Qudit} (n : ℕ) (v : Fin (n + 1) → UnitState H) :
    (UnitState.productVector n v).val = Qudit.productVector H n (fun i => (v i).val) := rfl

/-- A one-site operator changes exactly the corresponding factor of a product vector. -/
theorem siteOp_productVector (H : Qudit) (n : ℕ) (i : Fin (n + 1))
    (A : Operator H) (v : Fin (n + 1) → H.state) :
    siteOp H n i A (productVector H n v) =
      productVector H n (Function.update v i (A (v i))) :=
  registerSiteOp_registerVector (fun _ => H) i A v

/-- Operators acting at distinct sites commute on the tensor power. -/
theorem commute_siteOp {H : Qudit} (n : ℕ) {i j : Fin (n + 1)} (h : i ≠ j)
    (A B : Operator H) : Commute (siteOp H n i A) (siteOp H n j B) := by
  induction n with
  | zero => exact (h (Fin.ext (by lia))).elim
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (h rfl).elim
      | succ j => exact Operator.commute_tensor_one_one_tensor A (siteOp H n j B)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (Operator.commute_tensor_one_one_tensor B (siteOp H n i A)).symm
      | succ j => exact (ih (fun he => h (congrArg Fin.succ he))).map (Operator.oneTensorHom H _)

/-- Embed a two-site operator on the first two sites, reassociating the spectators. -/
def firstPairOp (H : Qudit) : (n : ℕ) →
    Operator (H ⊗ H) →⋆ₐ[ℂ] Operator (tensorCopies H (n + 1 + 1))
  | n =>
    let K := tensorCopies H n
    (Superoperator.relabelEquiv (H := (H ⊗ H) ⊗ K) (K := H ⊗ (H ⊗ K))
      (TensorProduct.assocIsometry ℂ H.state H.state K.state)).toStarAlgHom.comp
      (Operator.tensorOneHom (H ⊗ H) K)

/-- Embed a gate at adjacent sites `j.castSucc` and `j.succ`. -/
def adjacentOp (H : Qudit) : (n : ℕ) → Fin n →
    Operator (H ⊗ H) →⋆ₐ[ℂ] Operator (tensorCopies H (n + 1))
  | 0, j => j.elim0
  | n + 1, j => Fin.cases (firstPairOp H n)
      (fun k => (Operator.oneTensorHom H (tensorCopies H (n + 1))).comp (adjacentOp H n k)) j

/-- A product on the first pair acts separately on the first two sites. -/
theorem firstPairOp_tensor (H : Qudit) (n : ℕ) (A B : Operator H) :
    firstPairOp H n (Operator.tensor A B) =
      siteOp H (n + 1) 0 A * siteOp H (n + 1) (Fin.succ 0) B :=
  (Superoperator.relabel_assoc_tensor A B (1 : Operator (tensorCopies H n))).trans
    (LinearMap.rTensor_comp_lTensor _ A (siteOp H n 0 B)).symm

/-- A first-pair operator acting only on the left endpoint is a one-site operator. -/
theorem firstPairOp_left (H : Qudit) (n : ℕ) (A : Operator H) :
    firstPairOp H n (Operator.tensorOneHom H H A) = siteOp H (n + 1) 0 A := by
  rw [Operator.tensorOneHom_apply, firstPairOp_tensor, map_one, mul_one]

/-- A first-pair operator acting only on the right endpoint is a one-site operator. -/
theorem firstPairOp_right (H : Qudit) (n : ℕ) (A : Operator H) :
    firstPairOp H n (Operator.oneTensorHom H H A) = siteOp H (n + 1) (Fin.succ 0) A := by
  rw [Operator.oneTensorHom_apply, firstPairOp_tensor, map_one, one_mul]

/-- A product on an adjacent pair acts separately on its two endpoints. -/
theorem adjacentOp_tensor (H : Qudit) (n : ℕ) (j : Fin n) (A B : Operator H) :
    adjacentOp H n j (Operator.tensor A B) = siteOp H n j.castSucc A * siteOp H n j.succ B := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    cases j using Fin.cases with
    | zero => exact firstPairOp_tensor H n A B
    | succ j =>
      exact (congrArg (Operator.oneTensorHom H _) (ih j)).trans (map_mul _ _ _)

/-- Restricting an adjacent pair to its left endpoint selects that site. -/
theorem adjacentOp_left (H : Qudit) (n : ℕ) (j : Fin n) (A : Operator H) :
    adjacentOp H n j (Operator.tensor A 1) = siteOp H n j.castSucc A := by
  rw [adjacentOp_tensor, map_one, mul_one]

/-- Restricting an adjacent pair to its right endpoint selects that site. -/
theorem adjacentOp_right (H : Qudit) (n : ℕ) (j : Fin n) (A : Operator H) :
    adjacentOp H n j (Operator.tensor 1 A) = siteOp H n j.succ A := by
  rw [adjacentOp_tensor, map_one, one_mul]

end

end Qudit
