/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.TensorPower
public import FQFP.QuantumProgram.Register.Ordered

/-!
# Local operators in ordered homogeneous registers

Ordered lifting agrees with the physical site and adjacent-pair embeddings.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Qudit
open scoped TensorProduct

namespace QuantumProgram

variable {H : Qudit}

/-- Add the trailing unit to a three-site operator given on a bare tensor product. -/
def tripleOperatorEquiv (H : Qudit) : Operator (H ⊗ (H ⊗ H)) ≃⋆ₐ[ℂ]
    Operator (tensorCopies H 3) :=
  let e := (TensorProduct.ridIsometry ℂ H.state).symm.lTensor H.state
  Superoperator.relabelEquiv (e.lTensor H.state)

/-- The homogeneous site embedding is the corresponding ordered-memory site embedding. -/
theorem siteOp_eq_register_site (e : ℕ) (i : Fin (e + 1)) (A : Operator H) :
    siteOp H e i A = (Register.site (fun _ => H) i).liftOperator A := by
  induction e with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by lia)
    rfl
  | succ e ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg (Operator.tensor 1) (ih i)

/-- A product of two local operators lifts to the product of their physical site operators. -/
theorem orderedLift_firstPairOp_tensor {n : ℕ} (r : Fin 2 ↪ Fin n) (A B : Operator H) :
    orderedLift (fun _ => H) r (firstPairOp H 0 (Operator.tensor A B)) =
      (Register.site (fun _ => H) (r 0)).liftOperator A *
        (Register.site (fun _ => H) (r 1)).liftOperator B := by
  calc
    _ = orderedLift (fun _ => H) r (Operator.tensor A (Operator.tensor B 1)) :=
      congrArg (orderedLift (fun _ => H) r)
        (Superoperator.relabel_assoc_tensor A B (1 : Operator (𝟙_ Qudit)))
    _ = _ := (orderedLift_tensor (fun _ => H) r A (Operator.tensor B 1)).trans
      (congrArg (_ * ·)
        ((orderedLift_tensor (fun _ => H) ((Fin.succEmb 1).trans r) B 1).trans
          (by rw [map_one, mul_one]; rfl)))

/-- A gate on an ordered adjacent pair agrees with the physical pair embedding. -/
theorem orderedLift_adjacentOp {e : ℕ} (r : Fin 2 ↪ Fin (e + 1)) (j : Fin e)
    (h₀ : r 0 = j.castSucc) (h₁ : r 1 = j.succ) (A : Operator (H ⊗ H)) :
    orderedLift (fun _ => H) r (firstPairOp H 0 A) = adjacentOp H e j A := by
  induction A using Operator.tensor_induction_on with
  | htensor X Y =>
    rw [orderedLift_firstPairOp_tensor, h₀, h₁, ← siteOp_eq_register_site,
      ← siteOp_eq_register_site]
    nth_rw 1 [← adjacentOp_left H e j X, ← adjacentOp_right H e j Y]
    exact (map_mul (adjacentOp H e j) _ _).symm.trans
      (congrArg (adjacentOp H e j) (by rw [Operator.tensor_mul_tensor, mul_one, one_mul]))
  | hadd X Y hX hY =>
    let F := (orderedLift (fun _ => H) r).comp (firstPairOp H 0)
    exact (map_add F X Y).trans
      ((congrArg₂ (· + ·) hX hY).trans (map_add (adjacentOp H e j) X Y).symm)

end QuantumProgram
