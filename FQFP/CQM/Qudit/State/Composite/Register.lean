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

The site operator specializes the finite tensor-factor embeddings from
leanprover-community/physlib @ adccea9195c7c347a5f8cde1ddf6874f89ea6a9a
QuantumInfo/Channels/MatrixMap.lean and QuantumInfo/Channels/CPTP.lean.
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg

Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.CQM.Qudit.State.Composite.Basic
public import FQFP.CQM.Qudit.TensorRegister

/-!
# Product vectors and single-site operators on finite tensor registers

The factors may have different dimensions. The empty tensor product has vector one.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Qudit

/-- Assemble the local vectors in register order. -/
def registerVector : {n : ℕ} → (D : Fin n → Qudit) →
    ((i : Fin n) → (D i).state) → (tensorRegister D).state
  | 0, _, _ => (1 : ℂ)
  | _ + 1, D, v => v 0 ⊗ₜ[ℂ] registerVector (Fin.tail D) (Fin.tail v)

/-- Inner products factor over the sites, including the empty register. -/
theorem inner_registerVector {n : ℕ} (D : Fin n → Qudit) (v w : (i : Fin n) → (D i).state) :
    inner ℂ (registerVector D v) (registerVector D w) = ∏ i, inner ℂ (v i) (w i) := by
  induction n with
  | zero => change inner ℂ (1 : ℂ) 1 = _; simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    exact (TensorProduct.inner_tmul ℂ (v 0) (w 0) _ _).trans
      (congrArg (inner ℂ (v 0) (w 0) * ·) (ih (Fin.tail D) (Fin.tail v) (Fin.tail w)))

/-- Scaling one local vector scales the entire tensor product by the same scalar. -/
theorem registerVector_update_smul {n : ℕ} (D : Fin n → Qudit) (i : Fin n)
    (v : (j : Fin n) → (D j).state) (z : ℂ) :
    registerVector D (Function.update v i (z • v i)) = z • registerVector D v := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [registerVector, Function.update_self, Fin.tail_update_zero]
      exact TensorProduct.smul_tmul' ..
    | succ j =>
      simp only [registerVector, Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j)),
        Fin.tail_update_succ]
      exact (congrArg (fun w => v 0 ⊗ₜ[ℂ] w) (ih (Fin.tail D) j (Fin.tail v))).trans
        (TensorProduct.tmul_smul ..)

/-- Tensor a family of normalized states in register order. -/
def UnitState.registerProduct {n : ℕ} (D : Fin n → Qudit) (v : (i : Fin n) → UnitState (D i)) :
    UnitState (tensorRegister D) :=
  ⟨registerVector D (fun i => (v i).val), by
    change inner ℂ _ _ = 1
    rw [inner_registerVector]
    simp only [UnitState.inner_self, Finset.prod_const_one]⟩

/-- Embed the operators of one site by tensoring identities on the other sites. -/
def registerSiteOp : {n : ℕ} → (D : Fin n → Qudit) → (i : Fin n) →
    Operator (D i) →⋆ₐ[ℂ] Operator (tensorRegister D)
  | 0, _, i => i.elim0
  | _ + 1, D, i => Fin.cases (Operator.tensorOneHom (D 0) (tensorRegister (Fin.tail D)))
      (fun j => (Operator.oneTensorHom (D 0) _).comp (registerSiteOp (Fin.tail D) j)) i

/-- A single-site operator updates its own factor of a product vector. -/
theorem registerSiteOp_registerVector {n : ℕ} (D : Fin n → Qudit) (i : Fin n)
    (A : Operator (D i)) (v : (j : Fin n) → (D j).state) :
    registerSiteOp D i A (registerVector D v) =
      registerVector D (Function.update v i (A (v i))) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change Operator.tensor A 1 (_ ⊗ₜ[ℂ] _) = _
      rw [Operator.tensor_apply, registerVector, Function.update_self, Fin.tail_update_zero]
      rfl
    | succ j =>
      change Operator.tensor 1 (registerSiteOp (Fin.tail D) j A) (_ ⊗ₜ[ℂ] _) = _
      conv_rhs => rw [registerVector]
      rw [Operator.tensor_apply, Fin.tail_update_succ,
        Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j))]
      exact congrArg (fun w => v 0 ⊗ₜ[ℂ] w) (ih (Fin.tail D) j A (Fin.tail v))

end Qudit
