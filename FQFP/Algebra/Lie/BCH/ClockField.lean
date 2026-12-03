/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Lie.BCH.Compatibility.SymmetricRecurrence
public import FQFP.Algebra.Lie.BCH.SymmetricCoefficients
public import FQFP.RingTheory.PowerSeries.Noncommutative.AdjointLogarithm

/-!
# Strang logarithms with a translating clock

The clock differentiates the coefficient algebra. A constant-speed transport plus left
multiplication acts on clock-dependent states. The bracket of two such transports is
multiplication, and the cubic logarithm of the alternating two-field sweep is precisely
the physical cubic term times the cube of the clock density.
-/

@[expose] public noncomputable section

namespace FQFP

open PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- Transport at rational speed combined with a multiplication operator. -/
def clockField (D : Module.End ℚ A) (b : ℚ) (x : A) : Module.End ℚ A :=
  b • D + Algebra.lmul ℚ A x

private theorem clockField_apply (D : Module.End ℚ A) (b : ℚ) (x u : A) :
    clockField D b x u = b • D u + x * u := rfl

/-- The derivative terms acting on the state cancel in a bracket of two clock fields. -/
theorem lie_clockField (D : Module.End ℚ A)
    (hD : ∀ u v, D (u * v) = D u * v + u * D v) (b c : ℚ) (x y : A) :
    ⁅clockField D b x, clockField D c y⁆ =
      Algebra.lmul ℚ A (b • D y - c • D x + ⁅x, y⁆) := by
  ext u
  change clockField D b x (clockField D c y u) - clockField D c y (clockField D b x u) =
    (b • D y - c • D x + (x * y - y * x)) * u
  simp only [clockField_apply, map_add, map_smul, hD, smul_add, smul_smul,
    add_mul, sub_mul, smul_mul_assoc, mul_assoc]
  rw [mul_comm b c]
  abel

/-- Truncating a palindromic logarithm just before degree `2*q` preserves all product
coefficients through degree `2*q`, including for formal differential operators. -/
theorem coeff_formalExp_trunc_log_palindrome (l : List A) (hl : l.reverse = l)
    (q n : ℕ) (hn : n ≤ 2 * q) :
    coeff n (formalExp ((trunc (2 * q) (formalLog (expListSeries l)) : Polynomial A))) =
      expListTerm l n := by
  conv_rhs =>
    rw [← coeff_expListSeries, ← formalExp_formalLog (expListSeries l) (by simp [expListSeries])]
  apply coeff_formalExp_congr
  intro i _ hi
  rw [Polynomial.coeff_coe, coeff_trunc]
  split_ifs with h
  · rfl
  · have he : i = 2 * q := by lia
    rw [coeff_formalLog_expListSeries, he, expListLogCoeff_eq_zero_of_reverse_eq l hl _
      (even_two_mul q)]

private theorem exponentialCurve_sum_smul (D : A) (b : List ℚ) :
    expListSeries (b.map (· • D)) = exponentialCurve (b.sum • D) := by
  let p := monomial 1 D
  have hp : constantCoeff p = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [p, coeff_monomial]
  have hs (r : ℚ) : r • p = monomial 1 (r • D) := by
    ext n
    simp only [p, coeff_monomial, coeff_smul]
    split_ifs <;> simp
  induction b with
  | nil => simp [expListSeries_nil, exponentialCurve_zero]
  | cons a b ih =>
    rw [List.map_cons, expListSeries_cons_eq_exponentialCurve, ih, List.sum_cons,
      ← formalExp_monomial_one, ← formalExp_monomial_one, ← hs, ← hs,
      formalExp_add_smul p hp, hs, formalExp_monomial_one]

/-- At every degree above one the logarithm of a product of clock transports acts
by multiplication by its value on the constant state one. -/
theorem expListLogCoeff_clockField_eq_lmul {ι : Type*} (D : Module.End ℚ A)
    (hD : ∀ u v, D (u * v) = D u * v + u * D v)
    (b : ι → ℚ) (x : ι → A) (l : List ι) (n : ℕ) (hn : 1 < n) :
    let P := expListLogCoeff (l.map fun i ↦ clockField D (b i) (x i)) n
    P = Algebra.lmul ℚ A (P 1) := by
  let right : A →ₗ[ℚ] Module.End ℚ A := (LinearMap.mul ℚ A).flip
  let X i := clockField D (b i) (x i)
  let Y i := LieAlgebra.ad ℚ (Module.End ℚ A) (X i)
  have he (i : ι) (v : A) : right ((b i • D) v) = Y i (right v) := by
    ext a
    change a * (b i • D v) = clockField D (b i) (x i) (a * v) -
      clockField D (b i) (x i) a * v
    simp only [clockField_apply, hD, smul_add, add_mul, smul_mul_assoc, mul_smul_comm,
      mul_assoc]
    abel
  have hz : expListLogCoeff (l.map fun i ↦ b i • D) n = 0 := by
    change expListLogCoeff (l.map ((· • D) ∘ b)) n = 0
    rw [← coeff_formalLog_expListSeries, ← List.map_map,
      exponentialCurve_sum_smul, ← formalExp_monomial_one, formalLog_formalExp]
    · simp [coeff_monomial, show n ≠ 1 by lia]
    · rw [← coeff_zero_eq_constantCoeff_apply]; simp [coeff_monomial]
  let P := expListLogCoeff (l.map X) n
  have hc (v : A) : ⁅P, right v⁆ = 0 := by
    have hh := expListLogCoeff_intertwines right _ Y he l n v
    rw [hz, LinearMap.zero_apply, map_zero] at hh
    change 0 = expListLogCoeff (l.map ((LieAlgebra.ad ℚ (Module.End ℚ A)) ∘ X)) n _ at hh
    rw [← List.map_map, expListLogCoeff_ad] at hh
    exact hh.symm
  ext v
  have h := LinearMap.congr_fun (hc v) 1
  change P (1 * v) - P 1 * v = 0 at h
  change P v = P 1 * v
  simpa only [one_mul] using sub_eq_zero.mp h

/-- The two cubic Strang brackets share an inner commutator. -/
theorem symmetricBchCubicLieTerm_factored {B : Type*} [LieRing B] [LieAlgebra ℚ B] (a b : B) :
    symmetricBchCubicLieTerm a b = (-1 / 24 : ℚ) • ⁅⁅b, a⁆, a + (2 : ℚ) • b⁆ := by
  simp only [symmetricBchCubicLieTerm, lie_add, lie_smul, smul_add, smul_smul]
  rw [show (-1 / 24 : ℚ) * 2 = -1 / 12 by norm_num]

/-- The binary cubic on opposite clock directions is a single physical bracket;
the differential operators acting on the state cancel. -/
theorem symmetricBchCubicLieTerm_clockField (D : Module.End ℚ A)
    (hD : ∀ u v, D (u * v) = D u * v + u * D v) (b : ℚ) (x y : A) :
    symmetricBchCubicLieTerm (clockField D (2 * b) x) (clockField D (-b) y) =
      Algebra.lmul ℚ A ((-1 / 24 : ℚ) •
        ⁅(-b) • D x - (2 * b) • D y + ⁅y, x⁆, x + (2 : ℚ) • y⁆) := by
  have he : clockField D (2 * b) x + (2 : ℚ) • clockField D (-b) y =
      Algebra.lmul ℚ A (x + (2 : ℚ) • y) := by
    simp only [clockField, map_add, map_smul, smul_add]
    module
  rw [symmetricBchCubicLieTerm_factored, he, lie_clockField D hD, map_smul]
  congr 1
  exact ((Algebra.lmul ℚ A).toLieHom.map_lie _ _).symm

/-- In a two-term Strang sweep the clock speeds are `-2` and `1`. Its cubic logarithm
contains no derivatives of the common scalar density. -/
theorem expListLogCoeff_clockField_three {R : Type*} [CommRing R] [Algebra R A]
    (D : Module.End ℚ A) (hD : ∀ u v, D (u * v) = D u * v + u * D v)
    (g g' : R) (x y : A) (hx : D (g • x) = g' • x) (hy : D (g • y) = g' • y) :
    let X := clockField D (-2) (g • x)
    let Y := clockField D 1 (g • y)
    expListLogCoeff [(2 : ℚ)⁻¹ • X, Y, (2 : ℚ)⁻¹ • X] 3 =
      Algebra.lmul ℚ A (g ^ 3 • symmetricBchCubicLieTerm x y) := by
  dsimp only
  rw [← symmetricBchLieCoeff_eq_expListLogCoeff, symmetricBchLieCoeff_three]
  let X := clockField D (-2) (g • x)
  let Y := clockField D 1 (g • y)
  have hsum : X + (2 : ℚ) • Y = Algebra.lmul ℚ A (g • (x + (2 : ℚ) • y)) := by
    unfold X Y clockField
    rw [smul_add g, smul_comm g (2 : ℚ), map_add, map_smul (Algebra.lmul ℚ A) (2 : ℚ)]
    simp only [one_smul, smul_add, neg_smul]
    abel
  change symmetricBchCubicLieTerm X Y = _
  rw [symmetricBchCubicLieTerm_factored, hsum, lie_clockField D hD, hx, hy, one_smul]
  rw [← AlgHom.toLieHom_apply (Algebra.lmul ℚ A) (g • (x + (2 : ℚ) • y)),
    ← AlgHom.toLieHom_apply (Algebra.lmul ℚ A) (_ - _ + _), ← LieHom.map_lie]
  simp only [AlgHom.toLieHom_apply, ← map_smul (Algebra.lmul ℚ A),
    symmetricBchCubicLieTerm_factored]
  congr 1
  have he : g' • x - (-2 : ℚ) • g' • y = g' • (x + (2 : ℚ) • y) := by
    rw [smul_add, smul_comm g' (2 : ℚ)]
    simp [neg_smul]
  rw [he, add_lie]
  simp only [lie_smul, smul_lie, lie_self, smul_zero, zero_add]
  rw [smul_comm (-(1 : ℚ) / 24) g, smul_comm (-(1 : ℚ) / 24) g,
    smul_comm (-(1 : ℚ) / 24) g, smul_smul, smul_smul]
  ring_nf

end FQFP
