/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/PauliExpansion.lean: Hermitian Pauli terms in the register basis.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.LinearAlgebra.Matrix.PauliString
public import FQFP.QuantumProgram.Register.Permutation

/-! # Pauli operators on qubit registers -/

@[expose] public noncomputable section

open Qudit Qudit.PauliString

namespace QuantumProgram.PauliString

variable {n : ℕ}

/-- The register used for an n-site Pauli operator. -/
abbrev RegisterSpace (n : ℕ) := qubitMemory n

/-- Pauli product in the actual register basis, without flattening wire indices. -/
def toOperator (g : Fin n → Fin 4) : Operator (RegisterSpace n) :=
  let b := (registerBasis (ZBasis 2) n).toBasis
  (pauliString g).toLin b b

lemma toOperator_zero : toOperator (0 : Fin n → Fin 4) = 1 := by
  change toOperator (fun _ : Fin n => 0) = 1
  simp only [toOperator, pauliString_const_zero, Matrix.toLin_one]
  rfl

lemma adjoint_toOperator (g : Fin n → Fin 4) : (toOperator g).adjoint = toOperator g := by
  let b := registerBasis (ZBasis 2) n
  exact ((pauliString g).toLin_conjTranspose b b).symm.trans
    (congrArg (Matrix.toLin b.toBasis b.toBasis) (pauliString_isHermitian g))

/-- A real-weighted Pauli term, including the identity term for global phase. -/
def term (g : Fin n → Fin 4) (a : ℝ) : selfAdjoint (Operator (RegisterSpace n)) :=
  ⟨(a : ℂ) • toOperator g, by
    change star ((a : ℂ) • toOperator g) = _
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, show star (toOperator g) = _ from
      adjoint_toOperator g]⟩

end QuantumProgram.PauliString
