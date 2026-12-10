/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.RingTheory.MvPolynomial.Derivation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-!
# The two-mode Burgers polynomial vector field

The model has coordinates `a` and `b` with equations
`a' = -α a + β a b` and `b' = -γ b - β a²`. Here `MvPolynomial.X 0`
represents `a` and `MvPolynomial.X 1` represents `b`. The Lie derivative
is `MvPolynomial.mkDerivation ℝ (vectorField α γ β)`.

## Main definitions

* `TwoModeBurgers.vectorField`: the quadratic vector field.
* `TwoModeBurgers.energy`: the Euclidean energy observable.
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

end TwoModeBurgers
