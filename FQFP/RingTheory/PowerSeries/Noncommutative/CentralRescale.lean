/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Central rescaling of noncommutative power series

Substituting `c * X` for `X` multiplies the degree-`n` coefficient by `c ^ n`.
The substitution is multiplicative when the scalar acts centrally.
-/

@[expose] public noncomputable section

namespace PowerSeries

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Substitution of a central scalar multiple of the variable. -/
def centralRescale (c : R) : PowerSeries A →+* PowerSeries A where
  toFun p := mk fun n ↦ c ^ n • coeff n p
  map_zero' := by ext n; simp
  map_one' := by ext n; cases n <;> simp [coeff_one]
  map_add' p q := by ext n; simp [smul_add]
  map_mul' p q := by
    ext n
    simp only [coeff_mk, coeff_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.mp hij]

@[simp]
theorem coeff_centralRescale (c : R) (p : PowerSeries A) (n : ℕ) :
    coeff n (centralRescale c p) = c ^ n • coeff n p := by
  simp [centralRescale]

@[simp]
theorem constantCoeff_centralRescale (c : R) (p : PowerSeries A) :
    constantCoeff (centralRescale c p) = constantCoeff p := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_centralRescale, pow_zero, one_smul,
    coeff_zero_eq_constantCoeff_apply]

@[simp]
theorem centralRescale_zero (p : PowerSeries A) :
    centralRescale (0 : R) p = C (constantCoeff p) := by
  ext n
  cases n <;> simp [coeff_C]

end PowerSeries

namespace PowerSeries

variable {A : Type*} [Ring A]

/-- A power series with constant coefficient one, as a unit. -/
def unitOfConstantCoeffOne (p : PowerSeries A) (hp : constantCoeff p = 1) :
    (PowerSeries A)ˣ where
  val := p
  inv := invOfUnit p 1
  val_inv := mul_invOfUnit p 1 hp
  inv_val := invOfUnit_mul p 1 hp

@[simp]
theorem coe_unitOfConstantCoeffOne (p : PowerSeries A) (hp : constantCoeff p = 1) :
    (unitOfConstantCoeffOne p hp : PowerSeries A) = p := rfl

@[simp]
theorem constantCoeff_inv_unitOfConstantCoeffOne (p : PowerSeries A)
    (hp : constantCoeff p = 1) :
    constantCoeff (↑(unitOfConstantCoeffOne p hp)⁻¹ : PowerSeries A) = 1 := by
  change constantCoeff (invOfUnit p 1) = 1
  simp

end PowerSeries
