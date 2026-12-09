/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Carleman.TwoModeBurgers.Obstruction
public import FQFP.Carleman.TwoModeBurgers.Closure

/-!
# Anisotropic energy leading coefficients

The first Lie derivative of energy has degree two. Its later iterates have a
nonzero `a²b^(n-1)` coefficient when the damping rates differ.
-/

@[expose] public section

noncomputable section

namespace TwoModeBurgers

open MvPolynomial

/-- The second energy derivative has two damping terms and a cubic coupling term. -/
lemma lieDerivation_second_energy (α γ β : ℝ) :
    (mkDerivation ℝ (vectorField α γ β))
        ((mkDerivation ℝ (vectorField α γ β)) energy) =
      C (2 * α ^ 2) * X 0 ^ 2 + C (2 * γ ^ 2) * X 1 ^ 2 +
        C (2 * β * (γ - α)) * X 0 ^ 2 * X 1 := by
  rw [lieDerivation_energy]
  simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow,
    Nat.add_one_sub_one, pow_one, mkDerivation_X, vectorField,
    Matrix.cons_val_zero, Matrix.cons_val_one, derivation_C,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, map_neg,
    mul_zero, map_mul, map_pow, map_ofNat]
  ring

/-- The first energy derivative remains quadratic. -/
lemma lieDerivation_energy_totalDegree_le_two (α γ β : ℝ) :
    ((mkDerivation ℝ (vectorField α γ β)) energy).totalDegree ≤ 2 := by
  simp only [lieDerivation_energy, sub_eq_add_neg, ← neg_mul, ← map_neg]
  have hquad (a : ℝ) (i : Fin 2) : (C a * X i ^ 2).totalDegree ≤ 2 := by
    rw [C_eq_algebraMap, ← Algebra.smul_def]
    exact (totalDegree_smul_le a (X i ^ 2)).trans_eq (totalDegree_X_pow i 2)
  exact (totalDegree_add _ _).trans (max_le (hquad (-α) 0) (hquad (-γ) 1))

/-- After the first step, each energy iterate gains at most one degree. -/
theorem lieIterate_energy_totalDegree_le (α γ β : ℝ) (n : ℕ) :
    (((mkDerivation ℝ (vectorField α γ β))^[n + 1]) (energy)).totalDegree ≤ n + 2 := by
  rw [Function.iterate_succ_apply, Nat.add_comm n 2]
  exact (lieIterate_totalDegree_le α γ β n _).trans
    (Nat.add_le_add_right (lieDerivation_energy_totalDegree_le_two α γ β) n)

private lemma coefficient_lieIterate_energy_base (α γ β : ℝ) :
    (((mkDerivation ℝ (vectorField α γ β))^[2]) energy).coeff
      (Finsupp.single 0 2 + Finsupp.single 1 1) = 2 * β * (γ - α) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, lieDerivation_second_energy]
  have hcubic : (X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 * X 1 =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 := by
    simpa only [pow_one] using (pow_mul_pow_eq_monomial (R := ℝ) 2 1)
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_assoc, coeff_C_mul,
    hcubic, coeff_X_pow, coeff_monomial]
  simp [Finsupp.ext_iff, Fin.forall_fin_two]

/-- The `a²b^(n+1)` coefficient of the `(n+2)`nd energy iterate. -/
theorem coefficient_lieIterate_energy (α γ β : ℝ) (n : ℕ) :
    (((mkDerivation ℝ (vectorField α γ β))^[n + 2]) energy).coeff
      (Finsupp.single 0 2 + Finsupp.single 1 (n + 1)) =
      2 ^ (n + 1) * β ^ (n + 1) * (γ - α) := by
  calc
    _ = (2 * β) ^ n * (((mkDerivation ℝ (vectorField α γ β))^[2]) energy).coeff
          (Finsupp.single 0 2 + Finsupp.single 1 1) := by
      rw [Function.iterate_succ_apply _ (n + 1), Function.iterate_succ_apply _ 1,
        Function.iterate_one]
      simpa only [Nat.add_comm 1 n] using coefficient_two_lieIterate_of_totalDegree_le
        α γ β n 1 _ (lieDerivation_energy_totalDegree_le_two α γ β)
    _ = _ := by
      rw [coefficient_lieIterate_energy_base, mul_pow]
      ring

/-- Anisotropic damping gives every later energy iterate its maximal degree. -/
theorem lieIterate_energy_totalDegree (α γ β : ℝ) (hβ : β ≠ 0)
    (hαγ : α ≠ γ) (n : ℕ) :
    (((mkDerivation ℝ (vectorField α γ β))^[n + 2]) (energy)).totalDegree = n + 3 := by
  have hcoeff : (((mkDerivation ℝ (vectorField α γ β))^[n + 2]) energy).coeff
      (Finsupp.single 0 2 + Finsupp.single 1 (n + 1)) ≠ 0 := by
    rw [coefficient_lieIterate_energy]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ hβ)) (sub_ne_zero.mpr (Ne.symm hαγ))
  have hlow := add_le_totalDegree_of_coeff_ne_zero hcoeff
  have hhigh := lieIterate_energy_totalDegree_le α γ β (n + 1)
  lia

/-- Unequal damping precludes a finite invariant polynomial closure of energy. -/
theorem no_finite_polynomial_closure_energy (α γ β : ℝ) (hβ : β ≠ 0)
    (hαγ : α ≠ γ) :
    ¬ ∃ V : Submodule ℝ (MvPolynomial (Fin 2) ℝ),
      FiniteDimensional ℝ V ∧ energy ∈ V ∧
        ∀ p ∈ V, (mkDerivation ℝ (vectorField α γ β)) p ∈ V := by
  apply no_finite_polynomial_closure_of_unbounded_totalDegree
  intro N
  refine ⟨N + 2, ?_⟩
  rw [lieIterate_energy_totalDegree α γ β hβ hαγ]
  lia

/-- Under nonzero coupling, energy has a finite polynomial closure exactly at equal damping. -/
theorem energy_finite_polynomial_closure_iff (α γ β : ℝ) (hβ : β ≠ 0) :
    (∃ V : Submodule ℝ (MvPolynomial (Fin 2) ℝ),
      FiniteDimensional ℝ V ∧ energy ∈ V ∧
        ∀ p ∈ V, (mkDerivation ℝ (vectorField α γ β)) p ∈ V) ↔ α = γ := by
  constructor
  · intro h
    by_contra hαγ
    exact no_finite_polynomial_closure_energy α γ β hβ hαγ h
  · rintro rfl
    obtain ⟨V, hfin, _, henergy, hV⟩ := energy_has_finite_polynomial_closure α β
    exact ⟨V, hfin, henergy, hV⟩

end TwoModeBurgers
