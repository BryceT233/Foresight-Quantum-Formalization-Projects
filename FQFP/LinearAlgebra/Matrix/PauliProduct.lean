/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/CheckMatrix.lean: pauliMul, pauliMulPhase, pauliString_mul_eq_smul,
checkRow and its product law. Here mulIndex acts on words and checkRow pairs bits per site.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.LinearAlgebra.Matrix.PauliGenerators
public import Mathlib.Data.ZMod.Basic

/-! # Multiplication and binary check rows of Pauli strings

Nielsen and Chuang, §10.5.1, Proposition 10.3. The row forgets the phase,
which is retained separately in the matrix product.
-/

@[expose] public noncomputable section

open Complex

namespace Qudit.PauliString

variable {n : ℕ}

/-- The product letter after removing the scalar phase. -/
def pauliMul : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

/-- Scalar phase of a single-site product in I, X, Y, Z order. -/
def pauliMulPhase : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, 1, I, -I], ![1, -I, 1, I], ![1, I, -I, 1]]

/-- The order of the two letters fixes the sign of the imaginary phase. -/
theorem pauli_mul (a b : Fin 4) :
    pauli a * pauli b = pauliMulPhase a b • pauli (pauliMul a b) := by
  fin_cases a <;> fin_cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMul, pauliMulPhase, pauli])

/-- Product word modulo scalar phases. -/
def mulIndex (g h : Fin n → Fin 4) : Fin n → Fin 4 := fun i => pauliMul (g i) (h i)

/-- The phases multiply over the sites. -/
theorem pauliString_mul (g h : Fin n → Fin 4) :
    pauliString g * pauliString h =
      (∏ i, pauliMulPhase (g i) (h i)) • pauliString (mulIndex g h) := by
  ext x y
  simp only [pauliString_mul_apply, pauli_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, pauliString_apply, mulIndex]

/-- Every phase-free Pauli word squares to the identity. -/
theorem pauliString_mul_self (g : Fin n → Fin 4) : pauliString g * pauliString g = 1 := by
  have hp (a : Fin 4) : pauliMulPhase a a = 1 := by fin_cases a <;> rfl
  have hi : mulIndex g g = fun _ => 0 := by
    funext i
    exact (show ∀ a, pauliMul a a = 0 by decide) (g i)
  simp [pauliString_mul, hp, hi, pauliString_const_zero]

/-- The X and Z bits of each letter, with Y contributing both bits. -/
def checkRow (g : Fin n → Fin 4) : Fin n → ZMod 2 × ZMod 2 :=
  fun i => ![(0, 0), (1, 0), (1, 1), (0, 1)] (g i)

/-- Multiplication modulo phase is addition over the binary field. -/
theorem checkRow_mulIndex (g h : Fin n → Fin 4) :
    checkRow (mulIndex g h) = checkRow g + checkRow h := by
  funext i
  simp only [checkRow, mulIndex, Pi.add_apply]
  generalize g i = a
  generalize h i = b
  fin_cases a <;> fin_cases b <;> decide

end Qudit.PauliString
