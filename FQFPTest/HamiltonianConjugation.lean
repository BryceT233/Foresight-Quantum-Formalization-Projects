/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Error.HamiltonianConjugation

/-!
# Trace-norm remainder for Hamiltonian rotations
-/

open CategoryTheory MonoidalCategory Qudit

noncomputable section

-- A negative time reverses the linear term. The input is |0⟩⟨1| tensored with a qutrit identity.
example (K : selfAdjoint (Operator Qubit)) :
    let R := std 3
    let X := Operator.tensorOneHom Qubit R (Operator.outer (ithKet (0 : Fin 2)) (ithKet 1))
    let B := Operator.tensorOneHom Qubit R (hamiltonianGenerator K)
    LinearMap.traceNorm
      ((QuantumChannel.ofUnitary (hamiltonianRotation K (-1))).toSuperoperator.amplify R X -
        X + (B * X - X * B)) ≤ 2 * ‖K.val‖ ^ 2 * LinearMap.traceNorm X := by
  dsimp only
  simpa only [neg_one_smul, sub_neg_eq_add, neg_one_sq, mul_one] using
    traceNorm_amplify_hamiltonianRotation_sub_linear_le K (std 3) (-1)
      (Operator.tensorOneHom Qubit (std 3) (Operator.outer (ithKet (0 : Fin 2)) (ithKet 1)))

example {H : Qudit} (K : selfAdjoint (Operator H)) (R : Qudit) (X : Operator (H ⊗ R)) :
    ((QuantumChannel.ofUnitary (hamiltonianRotation K 0)).toSuperoperator.amplify R X) = X := by
  apply sub_eq_zero.mp
  apply (LinearMap.traceNorm_eq_zero_iff _).mp
  apply le_antisymm _ (LinearMap.traceNorm_nonneg _)
  simpa using traceNorm_amplify_hamiltonianRotation_sub_linear_le K R 0 X

#print axioms Qudit.traceNorm_amplify_hamiltonianRotation_sub_linear_le
