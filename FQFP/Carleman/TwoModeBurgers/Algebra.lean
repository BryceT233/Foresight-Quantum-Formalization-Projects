/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.RingTheory.MvPolynomial.Derivation
public import Mathlib.Basic.Real.Basic

/-!
# The two-mode Burgers polynomial vector field

The model has coordinates `a` and `b` with equations
`a' = -α a + β a b` and `b' = -γ b - β a²`. Here `MvPolynomial.X 0`
represents `a` and `MvPolynomial.X 1` represents `b`. The Lie derivative
is `MvPolynomial.mkDerivation ℝ (vectorField α γ β)`.

## Main definitions

* `TwoModeBurgers.vectorField`: the quadratic vector field.
* `TwoModeBurgers.energy`: the Euclidean energy observable.

## Main results

* `TwoModeBurgers.coeff_pow_mul_pow_mul`: coefficients after multiplying by `aᵏ bˡ`.
* `TwoModeBurgers.lieDerivation_pow_mul_pow`: the full action on `aⁱbʲ`.
-/

@[expose] public section

noncomputable section

namespace TwoModeBurgers

open MvPolynomial

/-- The polynomial right-hand side of the two-mode system. -/
def vectorField (α γ β : ℝ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![C (-α) * X 0 + C β * X 0 * X 1,
    C (-γ) * X 1 + C (-β) * X 0 ^ 2]

/-- Half the sum of the squares of the state coordinates. -/
def energy : MvPolynomial (Fin 2) ℝ := C (1 / 2 : ℝ) * (X 0 ^ 2 + X 1 ^ 2)

/-- The energy is homogeneous of degree two in the state coordinates. -/
lemma isHomogeneous_energy : energy.IsHomogeneous 2 :=
  ((isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)).C_mul _

private lemma half_mul_two : (C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) * 2 = 1 := by
  simpa only [map_mul, map_one, map_ofNat] using
    congrArg (fun x : ℝ ↦ (C x : MvPolynomial (Fin 2) ℝ)) (show (1 / 2 : ℝ) * 2 = 1 by norm_num)

/-- The nonlinear terms cancel from the Lie derivative of energy. -/
theorem lieDerivation_energy (α γ β : ℝ) :
    (mkDerivation ℝ (vectorField α γ β)) energy =
      -C α * X 0 ^ 2 - C γ * X 1 ^ 2 := by
  simp only [energy, Derivation.leibniz, map_add, Derivation.leibniz_pow,
    Nat.add_one_sub_one, pow_one, mkDerivation_X, vectorField,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, neg_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, derivation_C,
    mul_zero, add_zero]
  rw [← mul_add, ← mul_assoc, half_mul_two, one_mul]
  ring

/-- Equal damping rates give an exact one-dimensional energy closure. -/
theorem lieDerivation_energy_of_equal_damping (α β : ℝ) :
    (mkDerivation ℝ (vectorField α α β)) energy = -C (2 * α) * energy := by
  have hscale : -C (2 * α) * C (1 / 2 : ℝ) = (-C α : MvPolynomial (Fin 2) ℝ) := by
    simp only [← map_neg, ← map_mul]
    congr 1
    ring
  rw [lieDerivation_energy, energy, ← mul_assoc, hscale]
  ring

/-- Both components of the vector field have total degree at most two. -/
lemma vectorField_totalDegree_le_two (α γ β : ℝ) (i : Fin 2) :
    (vectorField α γ β i).totalDegree ≤ 2 := by
  have hlin (c : ℝ) (j : Fin 2) : (C c * X j).totalDegree ≤ 2 :=
    (isHomogeneous_C_mul_X c j).totalDegree_le.trans (by decide)
  fin_cases i
  · exact (totalDegree_add _ _).trans (max_le (hlin _ _)
      ((isHomogeneous_C_mul_X β 0).mul (isHomogeneous_X ℝ 1)).totalDegree_le)
  · exact (totalDegree_add _ _).trans (max_le (hlin _ _)
      (isHomogeneous_C_mul_X_pow (-β) 0 2).totalDegree_le)

/-- One Lie derivative raises total degree by at most one. -/
theorem lieDerivation_totalDegree_le (α γ β : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    ((mkDerivation ℝ (vectorField α γ β)) p).totalDegree ≤ p.totalDegree + 1 := by
  simpa using
    totalDegree_mkDerivation_le (vectorField α γ β) 2
      (vectorField_totalDegree_le_two α γ β) p

/-- Each Lie derivative increases the total degree by at most one. -/
theorem lieIterate_totalDegree_le (α γ β : ℝ) (n : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    (((mkDerivation ℝ (vectorField α γ β))^[n]) (p)).totalDegree ≤ p.totalDegree + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := lieDerivation_totalDegree_le α γ β (((mkDerivation ℝ (vectorField α γ β))^[n]) (p))
    lia

/-- Both coordinate iterates have degree at most `n + 1`. -/
theorem lieIterate_coordinate_totalDegree_le (α γ β : ℝ) (n : ℕ) :
    (((mkDerivation ℝ (vectorField α γ β))^[n])
      (X 0 : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ n + 1 ∧
      (((mkDerivation ℝ (vectorField α γ β))^[n])
        (X 1 : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ n + 1 := by
  have ha := lieIterate_totalDegree_le α γ β n (X 0 : MvPolynomial (Fin 2) ℝ)
  have hb := lieIterate_totalDegree_le α γ β n (X 1 : MvPolynomial (Fin 2) ℝ)
  simpa [totalDegree_X, Nat.add_comm] using And.intro ha hb

/-! ## Lie derivatives of two-mode monomials -/

/-- A two-mode monomial exponent is reconstructed from its two coordinates. -/
lemma index_decompose (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext k
  fin_cases k <;> simp

/-- The total degree of a two-mode monomial is the sum of its two exponents. -/
lemma index_degree (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

/-- The monomial with exponents `i` and `j` has total degree `i + j`. -/
lemma degree_exponent_pair (i j : ℕ) :
    (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j).degree = i + j := by
  simp [index_degree]

variable {R : Type*} [CommSemiring R]

/-- The product of the two coordinate powers is the monomial with their exponent pair. -/
lemma pow_mul_pow_eq_monomial (i j : ℕ) :
    (X 0 : MvPolynomial (Fin 2) R) ^ i * X 1 ^ j =
      monomial (Finsupp.single 0 i + Finsupp.single 1 j) 1 := by
  simp only [X_pow_eq_monomial, monomial_mul_monomial, mul_one]

/-- A scaled coordinate monomial has its coefficient at the matching exponent pair. -/
lemma coeff_C_mul_pow_mul_pow (c : R) (i j k l : ℕ) :
    (C c * ((X 0 : MvPolynomial (Fin 2) R) ^ i * X 1 ^ j)).coeff
        (Finsupp.single 0 k + Finsupp.single 1 l) =
      if i = k ∧ j = l then c else 0 := by
  have hpair : (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 l =
      Finsupp.single 0 i + Finsupp.single 1 j) ↔ i = k ∧ j = l := by
    rw [eq_comm, Finsupp.ext_iff, Fin.forall_fin_two]
    simp
  simp only [pow_mul_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial, hpair]

/-- Multiplication by `aᵏ bˡ` shifts both exponents. A coefficient below either shift is zero. -/
lemma coeff_pow_mul_pow_mul (p : MvPolynomial (Fin 2) R) (k l i j : ℕ) :
    (X 0 ^ k * X 1 ^ l * p).coeff (Finsupp.single 0 i + Finsupp.single 1 j) =
      if k ≤ i ∧ l ≤ j then p.coeff (Finsupp.single 0 (i - k) + Finsupp.single 1 (j - l))
      else 0 := by
  have hsub : (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) -
      (Finsupp.single 0 k + Finsupp.single 1 l) =
        Finsupp.single 0 (i - k) + Finsupp.single 1 (j - l) := by
    ext t
    fin_cases t <;> simp
  rw [pow_mul_pow_eq_monomial, coeff_monomial_mul', hsub]
  simp [Finsupp.le_def, Fin.forall_fin_two]

/-- Multiplying by `aᵏ` shifts the first exponent by `k`. -/
lemma coeff_first_pow_mul (p : MvPolynomial (Fin 2) R) (k i j : ℕ) :
    (X 0 ^ k * p).coeff (Finsupp.single 0 i + Finsupp.single 1 j) =
      if k ≤ i then p.coeff (Finsupp.single 0 (i - k) + Finsupp.single 1 j) else 0 := by
  simpa using coeff_pow_mul_pow_mul p k 0 i j

/-- Multiplying by `bᵏ` shifts the second exponent by `k`. -/
lemma coeff_second_pow_mul (p : MvPolynomial (Fin 2) R) (k i j : ℕ) :
    (X 1 ^ k * p).coeff (Finsupp.single 0 i + Finsupp.single 1 j) =
      if k ≤ j then p.coeff (Finsupp.single 0 i + Finsupp.single 1 (j - k)) else 0 := by
  simpa using coeff_pow_mul_pow_mul p 0 k i j

/-- The Lie derivative of `aⁱbʲ`; the final term vanishes when `j = 0`. -/
theorem lieDerivation_pow_mul_pow (α γ β : ℝ) (i j : ℕ) :
    (mkDerivation ℝ (vectorField α γ β))
        ((X 0 : MvPolynomial (Fin 2) ℝ) ^ i * X 1 ^ j) =
      -C (α * (i : ℝ) + γ * (j : ℝ)) * X 0 ^ i * X 1 ^ j +
        C (β * (i : ℝ)) * X 0 ^ i * X 1 ^ (j + 1) -
          C (β * (j : ℝ)) * X 0 ^ (i + 2) * X 1 ^ (j - 1) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow,
    mkDerivation_X, mkDerivation_X]
  simp only [vectorField, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg]
  cases i <;> cases j <;>
    simp only [Nat.succ_sub_one, Nat.cast_succ, Nat.cast_zero, nsmul_eq_mul, pow_zero,
      map_add, map_mul, map_natCast, map_zero, map_one] <;> ring

end TwoModeBurgers
