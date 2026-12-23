/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Structured
public import FQFP.Analysis.CStarAlgebra.UnitaryError

/-! # Operator error of structured circuits

The cost of a repeat charges its body once per execution, even when the circuit
is interpreted without expanding the body into a list.
-/

public section

namespace QuantumProgram.StructuredCircuit

variable {Gate A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

/-- Per-gate operator errors add in execution order, with multiplicity under repetition. -/
theorem denote_error_le (c : StructuredCircuit Gate) (V U : Gate → unitary A)
    (δ : Gate → ℝ) (h : ∀ g, ‖(V g : A) - U g‖ ≤ δ g) :
    ‖(c.denote V).val - (c.denote U).val‖ ≤ c.weightedCost δ := by
  induction c with
  | skip => simp [denote, weightedCost]
  | gate g => exact h g
  | seq p q hp hq =>
    rw [denote, denote, weightedCost, add_comm]
    exact (TrotterError.unitary_mul_error ..).trans (add_le_add hq hp)
  | «repeat» n p hp =>
    rw [denote, denote, weightedCost, nsmul_eq_mul]
    exact (CStarRing.norm_pow_sub_pow_le (p.denote V) (p.denote U) n).trans
      (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))

end QuantumProgram.StructuredCircuit
