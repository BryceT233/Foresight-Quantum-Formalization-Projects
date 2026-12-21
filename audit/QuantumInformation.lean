/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Channel.Capacity.ProductStateCapacity
import FQFP.QuantumProgram.Circuit.CliffordT.BorrowedAncilla

/-! # Check operational coding rates and coherent reuse of a borrowed wire -/

open Qudit Filter Topology

namespace FQFP.Audit

variable {H K : Qudit}

/-- The supremum over rates with vanishing worst-message error equals the supremum
of the entropy difference over single-use input ensembles. -/
theorem productInputCapacity (Φ : QuantumChannel H K) :
    sSup {R : ℝ | ∃ c : (n : ℕ) → ProductStateCode H K n (Fin ⌈Real.exp (n * R)⌉₊),
      Tendsto (fun n => ⨆ i, 1 - (c n).decode.probability
        ((Φ.tensorCopies n).map (Density.product ((c n).encode i))) (some i)) atTop (𝓝 0)} =
    sSup {s : ℝ | ∃ (α : Type) (_ : Fintype α) (e : Ensemble H α),
      (Φ.map e.mix).vonNeumannEntropy -
        ∑ a, e.weight a * (Φ.map (e.state a)).vonNeumannEntropy = s} := by
  simp_rw [← Ensemble.mix_map]
  exact Φ.productStateCapacity_eq_holevoChi

/-- At every nonnegative rate below the information of a particular ensemble the
requested integer message counts can be met without an asymptotic rate loss. -/
theorem reliableProductInputs (Φ : QuantumChannel H K) {α : Type} [Fintype α]
    (e : Ensemble H α) {R : ℝ} (hR : 0 ≤ R)
    (hlt : R < (Φ.map e.mix).vonNeumannEntropy -
      ∑ a, e.weight a * (Φ.map (e.state a)).vonNeumannEntropy) :
    ∃ c : (n : ℕ) → ProductStateCode H K n (Fin ⌈Real.exp (n * R)⌉₊),
      Tendsto (fun n => (c n).maxError Φ) atTop (𝓝 0) := by
  rw [← Ensemble.mix_map] at hlt
  exact Φ.achievesProductStateRate_of_lt_holevoChi hR
    (lt_of_lt_of_le hlt (Φ.le_holevoChi e))

open CategoryTheory MonoidalCategory QuantumProgram QuantumProgram.CliffordT

/-- The gate list changes only the target, adding the product of the three controls.
The borrowed wire can hold either bit, and every basis vector has amplitude one. -/
theorem borrowedGateAction (x : Fin 5 → Fin 2) :
    borrowedThreeControlledX.length = 4 ∧
    borrowedThreeControlledX.countP (Instruction.isGate .toffoli) = 4 ∧
    denote borrowedThreeControlledX (registerBasis (ZBasis 2) 5 x) =
      registerBasis (ZBasis 2) 5
        (Function.update x 3 (x 0 * (x 1 * x 2) + x 3)) := by
  obtain ⟨hl, hc⟩ := borrowedThreeControlledX_cost
  refine ⟨hl, hc, ?_⟩
  have he : denote borrowedThreeControlledX =
      orderedLift (fun _ => Qubit) Fin.castSuccEmb threeControlledX.toOperator :=
    borrowedThreeControlledX_correct
  rw [he, threeControlledX_basis]
  rfl

/-- Even if the caller holds an entangled reference, the implementation agrees with
acting on only the four data wires and leaving the fifth untouched. -/
theorem borrowedGateWithReference (v : (qubitMemory 5 ⊗ H).state) :
    Operator.tensor (denote borrowedThreeControlledX) (1 : Operator H) v =
      Operator.tensor (orderedLift (fun _ => Qubit) Fin.castSuccEmb threeControlledX.toOperator)
        (1 : Operator H) v :=
  borrowedThreeControlledX_correct.withReference v

end FQFP.Audit
