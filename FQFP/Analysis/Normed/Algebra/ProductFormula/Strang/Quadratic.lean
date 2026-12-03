/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Recording the first two physical degrees of a Strang step

A three by three strictly upper triangular matrix carries one copy of a
generator on each adjacent diagonal. Its products record degree two on the
remaining diagonal and annihilate every word of length three. The physical Strang
step on these matrices is exactly the unsplit exponential at every width.
-/

@[expose] public noncomputable section

namespace TrotterError

open NormedSpace Matrix
open scoped Matrix.Norms.Operator

variable {A : Type*} [Ring A] [Algebra ℚ A]
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Place a generator on both first superdiagonals. -/
def firstSuperdiagonal : A →ₗ[ℚ] Matrix (Fin 3) (Fin 3) A where
  toFun x := !![0, x, 0; 0, 0, x; 0, 0, 0]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c x := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Place a product of two generators on the second superdiagonal. -/
def secondSuperdiagonal (x : A) : Matrix (Fin 3) (Fin 3) A :=
  !![0, 0, x; 0, 0, 0; 0, 0, 0]

/-- Products of adjacent-diagonal generators record their ordered product. -/
theorem firstSuperdiagonal_mul (a b : A) :
    firstSuperdiagonal a * firstSuperdiagonal b = secondSuperdiagonal (a * b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [firstSuperdiagonal, secondSuperdiagonal, Matrix.mul_apply, Fin.sum_univ_succ]

/-- A third letter kills a second-diagonal term on the left. -/
theorem firstSuperdiagonal_mul_second (a b : A) :
    firstSuperdiagonal a * secondSuperdiagonal b = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [firstSuperdiagonal, secondSuperdiagonal, Matrix.mul_apply, Fin.sum_univ_succ]

/-- A third letter kills a second-diagonal term on the right. -/
theorem secondSuperdiagonal_mul_first (a b : A) :
    secondSuperdiagonal a * firstSuperdiagonal b = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [firstSuperdiagonal, secondSuperdiagonal, Matrix.mul_apply, Fin.sum_univ_succ]

private def triangularUnit (a b : A) : Matrix (Fin 3) (Fin 3) A :=
  1 + firstSuperdiagonal a + secondSuperdiagonal b

private theorem triangularUnit_mul (a b c d : A) :
    triangularUnit a b * triangularUnit c d = triangularUnit (a + c) (b + d + a * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triangularUnit, firstSuperdiagonal, secondSuperdiagonal, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply, add_assoc, add_comm, add_left_comm]

section Normed

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [NormedAlgebra ℚ B] [CompleteSpace B]

omit [CompleteSpace B] in
private theorem smul_first (r : ℝ) (x : B) :
    r • firstSuperdiagonal x = firstSuperdiagonal (r • x) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [firstSuperdiagonal]

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
private theorem exp_first (a : B) :
    exp (firstSuperdiagonal a) = triangularUnit a ((2 : ℚ)⁻¹ • (a * a)) := by
  have h₃ : firstSuperdiagonal a ^ 3 = 0 := by
    rw [pow_succ, sq, firstSuperdiagonal_mul, secondSuperdiagonal_mul_first]
  rw [exp_eq_tsum ℚ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 3)]
  · norm_num [Finset.sum_range_succ, Nat.factorial, sq, firstSuperdiagonal_mul, triangularUnit]
    ext i j; fin_cases i <;> fin_cases j <;> simp [secondSuperdiagonal]
  · intro j hj
    have h : 3 ≤ j := not_lt.mp (Finset.mem_range.not.mp hj)
    rw [pow_eq_zero_of_le h h₃, smul_zero]

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
private theorem sandwich_first (a b : B) :
    exp (firstSuperdiagonal ((2 : ℚ)⁻¹ • a)) * exp (firstSuperdiagonal b) *
      exp (firstSuperdiagonal ((2 : ℚ)⁻¹ • a)) = exp (firstSuperdiagonal (a + b)) := by
  simp only [exp_first, triangularUnit_mul]
  congr 1
  · module
  · simp only [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, smul_add]
    module

omit [CompleteSpace B] in
/-- Strang is exact after recording physical degrees one and two. -/
theorem suzuki2_firstSuperdiagonal {m : ℕ} (H : Fin m → B) (t : ℝ) :
    suzuki2 (firstSuperdiagonal ∘ H) t = exp (t • firstSuperdiagonal (∑ i, H i)) := by
  induction m with
  | zero => simp [suzuki2]
  | succ m ih =>
    rw [suzuki2, Fin.sum_univ_succ, show (fun i : Fin m ↦ (firstSuperdiagonal ∘ H) i.succ) =
      firstSuperdiagonal ∘ (fun i : Fin m ↦ H i.succ) from rfl, ih]
    simp only [Function.comp_apply, smul_first, smul_add]
    have hh : (t / 2) • H 0 = (2 : ℚ)⁻¹ • (t • H 0) := by
      rw [← Rat.cast_smul_eq_qsmul ℝ, smul_smul]
      push_cast
      congr 1
      ring
    rw [hh]
    exact sandwich_first (t • H 0) (t • ∑ i : Fin m, H i.succ)

end Normed

end TrotterError
