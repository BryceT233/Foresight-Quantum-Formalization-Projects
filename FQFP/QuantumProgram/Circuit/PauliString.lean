/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/PauliExpansion.lean: Hermitian expansion in the register basis.
AxQM/Core/PauliTrotterCapstoneBudget.lean: multiply the step cost by the repetition count.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Register.PauliString
public import FQFP.QuantumProgram.Circuit.Trotter

/-! # Pauli Hamiltonians on tensor registers and certified Lie–Trotter programs -/

@[expose] public noncomputable section

open Qudit Qudit.PauliString NormedSpace

namespace QuantumProgram.PauliString

variable {n : ℕ}

/-- Single Pauli rotation in the exponential gate model. -/
def rotation (g : Fin n → Fin 4) (t : ℝ) : UnitaryProgram (RegisterSpace n) :=
  hamiltonianGate (term g 1) t

/-- Enumerate Pauli words once per slice. -/
def words (n : ℕ) : Fin (4 ^ n) ≃ (Fin n → Fin 4) := finFunctionFinEquiv.symm

/-- Ordered term family supplied to the general simulation algorithm. -/
def terms (a : (Fin n → Fin 4) → ℝ) (i : Fin (4 ^ n)) :=
  term (words n i) (a (words n i))

/-- Every self-adjoint register operator admits a real Pauli decomposition. -/
theorem exists_terms (A : selfAdjoint (Operator (RegisterSpace n))) :
    ∃ a : (Fin n → Fin 4) → ℝ, ∑ i, (terms a i).val = A.val := by
  let b := registerBasis (ZBasis 2) n
  let M := LinearMap.toMatrix b.toBasis b.toBasis A.val
  have hm : M.IsHermitian := by
    unfold M
    rw [Matrix.IsHermitian, ← LinearMap.toMatrix_adjoint b b,
      show A.val.adjoint = A.val from A.property]
  obtain ⟨a, ha⟩ := exists_real_pauliString_expansion hm
  refine ⟨a, ?_⟩
  have h := congrArg (Matrix.toLin b.toBasis b.toBasis) ha
  rw [map_sum] at h
  simp only [map_smul, M, Matrix.toLin_toMatrix] at h
  exact ((words n).sum_comp (fun g => (a g : ℂ) • toOperator g)).trans h.symm

/-- The gate list grouped into slices. The count is in Pauli exponential gates. -/
def slices (a : (Fin n → Fin 4) → ℝ) (t ε : ℝ) : List (List (UnitaryProgram (RegisterSpace n))) :=
  let r := trotterSteps (terms a) t ε
  List.replicate r ((List.finRange (4 ^ n)).map fun i => hamiltonianGate (terms a i) (t / r))

/-- One Pauli expansion works at every time and tolerance, with the steps selected
from the actual commutator bound for that expansion. -/
theorem exists_simulation (A : selfAdjoint (Operator (RegisterSpace n))) :
    ∃ a : (Fin n → Fin 4) → ℝ, ∀ t ε : ℝ, 0 < ε →
      let gs := slices a t ε
      ‖(UnitaryProgram.sequence (gs.map UnitaryProgram.sequence)).toOperator -
        exp (((-Complex.I) * (t : ℂ)) • A.val)‖ ≤ ε ∧
        gs.flatten.length = trotterSteps (terms a) t ε * 4 ^ n := by
  obtain ⟨a, ha⟩ := exists_terms A
  refine ⟨a, fun t ε hε => ?_⟩
  dsimp only [slices]
  rw [List.map_replicate]
  constructor
  · rw [← ha]
    exact trotterSimulation_error_le (terms a) t hε
  · simp

end QuantumProgram.PauliString
