/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for product states and the action of a gate on one site.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/HSpace/LocalGate.lean
Qhl/Logic/ForRule.lean
Qhl/Program/LocalConjugation.lean (operator lifting along a register path)

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.CQM.Qudit.State.Composite.Register
public import FQFP.QuantumProgram.Circuit.Basic

/-!
# Finite registers of heterogeneous qudits

Each position in a finite family determines a static register path in its tensor product.
Lifting a gate along the path changes just that factor of a product state. The empty family
has the tensor unit as its memory and scalar one as its product vector.
-/

@[expose] public section

open CategoryTheory MonoidalCategory DaggerCategory Qudit
open scoped TensorProduct

namespace QuantumProgram

noncomputable section

/-- Tensor the sites in order, with the monoidal unit for the empty register. -/
def tensorMemory {n : ℕ} (D : Fin n → Qudit) := Qudit.tensorRegister D

/-- Ordered memory of `n` qubits, including the tensor unit for an empty register. -/
abbrev qubitMemory (n : ℕ) := tensorMemory (fun _ : Fin n => Qubit)

/-- The path to the indicated site of a finite tensor register. -/
def Register.site : {n : ℕ} → (D : Fin n → Qudit) → (i : Fin n) → Register (tensorMemory D) (D i)
  | 0, _, i => i.elim0
  | _ + 1, D, i => Fin.cases (.left .whole) (fun j => .right (site (Fin.tail D) j)) i

/-- Assemble a family of normalized local vectors in the same order as the register. -/
def registerProductState {n : ℕ} (D : Fin n → Qudit) (v : (i : Fin n) → UnitState (D i)) :
    UnitState (tensorMemory D) := UnitState.registerProduct D v

/-- The first site's state tensors with the product of the remaining sites. -/
theorem registerProductState_succ {n : ℕ} (D : Fin (n + 1) → Qudit) (v : (i : Fin (n + 1)) →
    UnitState (D i)) : registerProductState D v =
      (v 0).tensor (registerProductState (Fin.tail D) (Fin.tail v)) := rfl

namespace Register

variable {H A : Qudit}

/-- Extend an operator by identities along the register path, preserving its star algebra. -/
def liftOperator : {H A : Qudit} → Register H A → Operator A →⋆ₐ[ℂ] Operator H
  | _, _, .whole => StarAlgHom.id ℂ _
  | _, _, .left r => (Operator.tensorOneHom _ _).comp r.liftOperator
  | _, _, .right r => (Operator.oneTensorHom _ _).comp r.liftOperator

/-- The operator embedding acts on a morphism by the circuit's register extension. -/
theorem liftOperator_hom (r : Register H A) (f : A ⟶ A) :
    r.liftOperator f.hom = (r.liftHom f).hom := by
  induction r with
  | whole => rfl
  | left r ih => exact congrArg (Operator.tensorOneHom _ _) (ih f)
  | right r ih => exact congrArg (Operator.oneTensorHom _ _) (ih f)

/-- Lifting along a site's register path agrees with its tensor-factor embedding. -/
theorem liftOperator_site {n : ℕ} (D : Fin n → Qudit) (i : Fin n) (A : Operator (D i)) :
    (site D i).liftOperator A = registerSiteOp D i A := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg (Operator.oneTensorHom _ _) (ih (Fin.tail D) j A)

end Register

/-- A one-site isometry transports precisely its local factor of a product state. -/
theorem Register.liftHom_site_productState {n : ℕ} (D : Fin n → Qudit) (i : Fin n)
    (U : D i ⟶ D i) [IsIsometry U] (v : (j : Fin n) → UnitState (D j)) :
    ((site D i).liftHom U) (registerProductState D v).val =
      (registerProductState D (Function.update v i (UnitState.map U (v i)))).val := by
  change ((site D i).liftHom U).hom (registerVector D _) = registerVector D _
  rw [← liftOperator_hom, liftOperator_site]
  refine (registerSiteOp_registerVector D i U.hom (fun j => (v j).val)).trans ?_
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h]

/-- A lifted isometric endomorphism acts on the selected factor of a product state. -/
theorem Register.liftEnd_site_productState {n : ℕ} (D : Fin n → Qudit) (i : Fin n)
    (A : End (D i)) [IsIsometry A.asHom] (v : (j : Fin n) → UnitState (D j)) :
    ((site D i).liftEnd A).asHom (registerProductState D v).val =
      (registerProductState D (Function.update v i (UnitState.map A.asHom (v i)))).val :=
  liftHom_site_productState D i A.asHom v

/-- A local eigenvalue is also the eigenvalue on a product with arbitrary spectator factors. -/
theorem Register.liftHom_site_productState_eigen {n : ℕ} (D : Fin n → Qudit) (i : Fin n)
    (U : D i ⟶ D i) (v : (j : Fin n) → UnitState (D j)) {z : ℂ}
    (hv : U (v i).val = z • (v i).val) :
    ((site D i).liftHom U) (registerProductState D v).val = z • (registerProductState D v).val := by
  change ((site D i).liftHom U).hom (registerVector D _) = z • registerVector D _
  rw [← liftOperator_hom, liftOperator_site]
  refine (registerSiteOp_registerVector D i U.hom (fun j => (v j).val)).trans ?_
  change registerVector D (Function.update (fun j => (v j).val) i (U (v i).val)) = _
  rw [hv]
  exact registerVector_update_smul D i (fun j => (v j).val) z

/-- Extending a local operator preserves its eigenvalue on a product with spectator factors. -/
theorem Register.liftEnd_site_productState_eigen {n : ℕ} (D : Fin n → Qudit) (i : Fin n)
    (A : End (D i)) (v : (j : Fin n) → UnitState (D j)) {z : ℂ}
    (hv : A.asHom (v i).val = z • (v i).val) :
    ((site D i).liftEnd A).asHom (registerProductState D v).val =
      z • (registerProductState D v).val :=
  liftHom_site_productState_eigen D i A.asHom v hv

end

end QuantumProgram
