/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Carleman.TwoModeBurgers.EnergyLeading
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivation

/-!
# Polynomial functions of the energy

The paper studies the Krylov closure of `P(E)` for every one-variable real
polynomial `P`. Here `Polynomial.aeval energy P` represents that observable;
the coordinate polynomial ring and its derivation use Mathlib's APIs directly.
The hypothesis `0 < P.natDegree` is exactly the paper's nonconstant condition.

## Main results

* `coefficient_lieIterate_polynomial_energy` gives a nonzero leading
  coefficient for every nonconstant `P` under anisotropic damping.
* `polynomial_energy_krylov_finite` and `polynomial_energy_krylov_infinite`
  state the paper's finite/infinite Krylov dichotomy directly.
* `polynomial_energy_finite_closure_iff` gives the finite-closure dichotomy.
-/

@[expose] public section

noncomputable section

namespace TwoModeBurgers

open MvPolynomial

/-- In the equal-damping case, each energy power is a Lie-derivative eigenvector. -/
lemma lieDerivation_energy_pow (α β : ℝ) (k : ℕ) :
    (mkDerivation ℝ (vectorField α α β)) (energy ^ k) =
      C (-(2 * α * (k : ℝ))) * energy ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Derivation.leibniz_pow, lieDerivation_energy_of_equal_damping]
    simp only [Nat.succ_sub_one, smul_eq_mul, nsmul_eq_mul, map_neg, map_mul, map_natCast, pow_succ]
    ring

/-- Every polynomial function of energy has finite polynomial closure at equal damping. -/
theorem polynomial_energy_has_finite_closure (α β : ℝ) (P : Polynomial ℝ) :
    ∃ V : Submodule ℝ (MvPolynomial (Fin 2) ℝ),
      FiniteDimensional ℝ V ∧ Polynomial.aeval energy P ∈ V ∧
        ∀ p ∈ V, (mkDerivation ℝ (vectorField α α β)) p ∈ V := by
  let s : Finset (MvPolynomial (Fin 2) ℝ) :=
    (Finset.range (P.natDegree + 1)).image (energy ^ ·)
  let V := Submodule.span ℝ (s : Set (MvPolynomial (Fin 2) ℝ))
  have hpow {k : ℕ} (hk : k ≤ P.natDegree) : energy ^ k ∈ V := by
    apply Submodule.subset_span
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by lia), rfl⟩
  have hP : Polynomial.aeval energy P ∈ V := by
    rw [Polynomial.aeval_eq_sum_range]
    apply Submodule.sum_mem
    intro k hk
    exact V.smul_mem _ (hpow (by simpa using hk))
  refine ⟨V, inferInstance, hP, ?_⟩
  change Set.MapsTo (mkDerivation ℝ (vectorField α α β)).toLinearMap
    (Submodule.span ℝ (s : Set (MvPolynomial (Fin 2) ℝ))) V
  rw [Set.mapsTo_iff_image_subset, Submodule.image_span_subset]
  intro q hq
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq
  change (mkDerivation ℝ (vectorField α α β)) (energy ^ k) ∈ V
  rw [lieDerivation_energy_pow, C_mul']
  exact V.smul_mem _ (Submodule.subset_span hq)

private lemma energy_pow_pure_coefficient (r : ℕ) :
    (energy ^ r).coeff
        (Finsupp.single 0 0 + Finsupp.single 1 (2 * r)) =
          (1 / 2 : ℝ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp : energy ^ (r + 1) =
        C (1 / 2 : ℝ) * X 0 ^ 2 * energy ^ r +
          C (1 / 2 : ℝ) * X 1 ^ 2 * energy ^ r := by
      rw [pow_succ, energy]
      ring
    rw [hp]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_assoc, coeff_C_mul]
    rw [show 2 * (r + 1) = 2 * r + 2 by lia, coeff_first_pow_mul, coeff_second_pow_mul,
      ite_eq_right (by decide : ¬ 2 ≤ 0), ite_eq_left (by lia : 2 ≤ 2 * r + 2),
      Nat.add_sub_cancel, ih]
    simp [pow_succ']

private lemma polynomial_energy_top_coefficient (P : Polynomial ℝ)
    (e : Fin 2 →₀ ℕ) (he : e.degree = 2 * P.natDegree) :
    (Polynomial.aeval energy P).coeff e =
      P.coeff P.natDegree * (energy ^ P.natDegree).coeff e := by
  rw [Polynomial.aeval_eq_sum_range, coeff_sum]
  simp only [coeff_smul]
  apply Finset.sum_eq_single_of_mem P.natDegree (Finset.self_mem_range_succ _)
  intro k _ hne
  have hd : e.degree ≠ 2 * k := by lia
  simp [(isHomogeneous_energy.pow k).coeff_eq_zero hd]

private lemma polynomial_energy_pure_top_coefficient (P : Polynomial ℝ) :
    (Polynomial.aeval energy P).coeff
        (Finsupp.single 0 0 + Finsupp.single 1 (2 * P.natDegree)) =
          P.leadingCoeff * (1 / 2 : ℝ) ^ P.natDegree := by
  rw [polynomial_energy_top_coefficient P _ (by simp),
    energy_pow_pure_coefficient, Polynomial.coeff_natDegree]

private lemma polynomial_energy_totalDegree_le (P : Polynomial ℝ) :
    (Polynomial.aeval energy P).totalDegree ≤ 2 * P.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  apply totalDegree_finsetSum_le
  intro k hk
  exact (totalDegree_smul_le _ _).trans ((isHomogeneous_energy.pow k).totalDegree_le.trans
    (Nat.mul_le_mul_left 2 (Finset.mem_range_succ_iff.mp hk)))

private lemma totalDegree_mul_lieDerivation_energy_le (α γ β : ℝ)
    (q : MvPolynomial (Fin 2) ℝ) :
    (q * (mkDerivation ℝ (vectorField α γ β)) energy).totalDegree ≤ q.totalDegree + 2 :=
  (totalDegree_mul _ _).trans
    (Nat.add_le_add_left (lieDerivation_energy_totalDegree_le_two α γ β) _)

private lemma lieDerivation_polynomial_energy_totalDegree_le (α γ β : ℝ)
    (P : Polynomial ℝ) :
    ((mkDerivation ℝ (vectorField α γ β))
      (Polynomial.aeval energy P)).totalDegree ≤ 2 * P.natDegree := by
  by_cases hr : 0 < P.natDegree
  · rw [Derivation.comp_aeval_eq]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply]
    apply (totalDegree_mul_lieDerivation_energy_le α γ β _).trans
    have hpoly := polynomial_energy_totalDegree_le P.derivative
    have hder := Polynomial.natDegree_derivative_le P
    lia
  · have hzero : P.natDegree = 0 := by lia
    rw [Polynomial.eq_C_of_natDegree_eq_zero hzero]
    simp

private lemma lieIterate_two_polynomial_energy (α γ β : ℝ) (P : Polynomial ℝ) :
    (((mkDerivation ℝ (vectorField α γ β))^[2])
      (Polynomial.aeval energy P)) =
      (mkDerivation ℝ (vectorField α γ β))
          (Polynomial.aeval energy P.derivative) *
        (mkDerivation ℝ (vectorField α γ β)) energy +
      Polynomial.aeval energy P.derivative *
        (mkDerivation ℝ (vectorField α γ β))
          ((mkDerivation ℝ (vectorField α γ β)) energy) := by
  change (mkDerivation ℝ (vectorField α γ β))
    ((mkDerivation ℝ (vectorField α γ β)) (Polynomial.aeval energy P)) = _
  rw [Derivation.comp_aeval_eq]
  simp only [Algebra.smul_def, Algebra.algebraMap_self_apply,
    Derivation.leibniz]
  ring

private lemma coeff_mul_second_energy (α γ β : ℝ)
    (q : MvPolynomial (Fin 2) ℝ) (j : ℕ) (hq : q.totalDegree ≤ j) :
    (q * ((mkDerivation ℝ (vectorField α γ β))
      ((mkDerivation ℝ (vectorField α γ β)) energy))).coeff
        (Finsupp.single 0 2 + Finsupp.single 1 (j + 1)) =
      2 * β * (γ - α) * q.coeff
        (Finsupp.single 0 0 + Finsupp.single 1 j) := by
  have hzero (c : ℝ) (i : Fin 2) :
      (q * (C c * X i ^ 2)).coeff
        (Finsupp.single 0 2 + Finsupp.single 1 (j + 1)) = 0 := by
    apply coefficient_eq_zero_of_totalDegree_lt
    apply (totalDegree_mul _ _).trans_lt
    have hquad := (isHomogeneous_C_mul_X_pow c i 2).totalDegree_le
    lia
  rw [lieDerivation_second_energy, mul_add, mul_add]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hzero,
    zero_add]
  have hcubic : q * (C (2 * β * (γ - α)) * X 0 ^ 2 * X 1) =
      C (2 * β * (γ - α)) * (X 0 ^ 2 * X 1 ^ 1 * q) := by ring
  rw [hcubic, coeff_C_mul, coeff_pow_mul_pow_mul]
  simp

private lemma coefficient_lieIterate_polynomial_energy_two (α γ β : ℝ)
    (P : Polynomial ℝ) (hr : 0 < P.natDegree) :
    (((mkDerivation ℝ (vectorField α γ β))^[2])
      (Polynomial.aeval energy P)).coeff
        (Finsupp.single 0 2 + Finsupp.single 1 (2 * P.natDegree - 1)) =
      2 * β * (γ - α) * (P.natDegree : ℝ) * P.coeff P.natDegree *
        (1 / 2 : ℝ) ^ (P.natDegree - 1) := by
  have hfirstzero :
      ((mkDerivation ℝ (vectorField α γ β))
          (Polynomial.aeval energy P.derivative) *
        (mkDerivation ℝ (vectorField α γ β)) energy).coeff
          (Finsupp.single 0 2 + Finsupp.single 1 (2 * P.natDegree - 1)) = 0 := by
    apply coefficient_eq_zero_of_totalDegree_lt
    apply (totalDegree_mul_lieDerivation_energy_le α γ β _).trans_lt
    have hq := lieDerivation_polynomial_energy_totalDegree_le α γ β P.derivative
    rw [Polynomial.natDegree_derivative] at hq
    lia
  have hQcoeff : (Polynomial.aeval energy P.derivative).coeff
      (Finsupp.single 0 0 + Finsupp.single 1 (2 * (P.natDegree - 1))) =
        (P.natDegree : ℝ) * P.coeff P.natDegree *
          (1 / 2 : ℝ) ^ (P.natDegree - 1) := by
    rw [Polynomial.coeff_natDegree, ← Polynomial.natDegree_derivative P,
      polynomial_energy_pure_top_coefficient,
      Polynomial.leadingCoeff_derivative, mul_comm P.leadingCoeff]
  have hQdegree := polynomial_energy_totalDegree_le P.derivative
  rw [Polynomial.natDegree_derivative] at hQdegree
  rw [lieIterate_two_polynomial_energy, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, hfirstzero, show 2 * P.natDegree - 1 = 2 * (P.natDegree - 1) + 1 by lia,
    coeff_mul_second_energy α γ β _ _ hQdegree, hQcoeff]
  ring

/-- The highest `a²b^j` coefficient in every later iterate of `P(E)`. -/
theorem coefficient_lieIterate_polynomial_energy (α γ β : ℝ)
    (P : Polynomial ℝ) (hr : 0 < P.natDegree) (n : ℕ) :
    (((mkDerivation ℝ (vectorField α γ β))^[n + 2])
      (Polynomial.aeval energy P)).coeff
        (Finsupp.single 0 2 + Finsupp.single 1 (2 * P.natDegree + n - 1)) =
      (2 * β) ^ n *
        (2 * β * (γ - α) * (P.natDegree : ℝ) * P.coeff P.natDegree *
          (1 / 2 : ℝ) ^ (P.natDegree - 1)) := by
  have hdeg := lieDerivation_polynomial_energy_totalDegree_le α γ β P
  have hindex : 2 * P.natDegree - 1 + n = 2 * P.natDegree + n - 1 := by lia
  rw [← hindex, coefficient_two_lieIterate_add_of_totalDegree_le α γ β 1 n _ _ (by
    simp only [Function.iterate_one]
    lia), coefficient_lieIterate_polynomial_energy_two α γ β P hr]

/-- For nonzero coupling and unequal damping, the later iterates of a
nonconstant polynomial in energy have strictly increasing degrees. -/
theorem lieIterate_polynomial_energy_totalDegree (α γ β : ℝ)
    (hβ : β ≠ 0) (hαγ : α ≠ γ) (P : Polynomial ℝ)
    (hr : 0 < P.natDegree) (n : ℕ) :
    (((mkDerivation ℝ (vectorField α γ β))^[n + 2])
      (Polynomial.aeval energy P)).totalDegree =
        2 * P.natDegree + n + 1 := by
  have hP := Polynomial.ne_zero_of_natDegree_gt hr
  have hseed :
      (((mkDerivation ℝ (vectorField α γ β))^[2])
        (Polynomial.aeval energy P)).coeff
          (Finsupp.single 0 2 + Finsupp.single 1 (2 * P.natDegree - 1)) ≠ 0 := by
    rw [coefficient_lieIterate_polynomial_energy_two α γ β P hr]
    have hdeg : (P.natDegree : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    simp [hβ, sub_ne_zero.mpr hαγ.symm, hdeg, hP]
  have hdeg := lieDerivation_polynomial_energy_totalDegree_le α γ β P
  exact (lieIterate_add_totalDegree_eq_of_coefficient_two_ne_zero α γ β hβ 1 n
    (2 * P.natDegree - 1) (Polynomial.aeval energy P) (by
      simp only [Function.iterate_one]
      lia) hseed).trans (by lia)

/-- Nonconstant `P(E)` has no finite invariant polynomial closure when the
damping rates differ and the coupling is nonzero. -/
theorem no_finite_polynomial_closure_polynomial_energy (α γ β : ℝ)
    (hβ : β ≠ 0) (hαγ : α ≠ γ) (P : Polynomial ℝ)
    (hr : 0 < P.natDegree) :
    ¬ ∃ V : Submodule ℝ (MvPolynomial (Fin 2) ℝ),
      FiniteDimensional ℝ V ∧ Polynomial.aeval energy P ∈ V ∧
        ∀ p ∈ V, (mkDerivation ℝ (vectorField α γ β)) p ∈ V := by
  apply no_finite_polynomial_closure_of_unbounded_totalDegree
  intro N
  refine ⟨N + 2, ?_⟩
  rw [lieIterate_polynomial_energy_totalDegree α γ β hβ hαγ P hr]
  lia

/-- Every polynomial of energy has a finite-dimensional Krylov space at equal damping. -/
theorem polynomial_energy_krylov_finite (α β : ℝ) (P : Polynomial ℝ) :
    FiniteDimensional ℝ
      (Submodule.span ℝ (Set.range (fun n : ℕ =>
        ((mkDerivation ℝ (vectorField α α β))^[n])
          (Polynomial.aeval energy P)))) :=
  (finiteDimensional_span_lieIterate_iff _ _ _ _).2 (polynomial_energy_has_finite_closure α β P)

/-- The polynomial Krylov space of a nonconstant `P(E)` is infinite-dimensional
under anisotropic damping and nonzero coupling. -/
theorem polynomial_energy_krylov_infinite (α γ β : ℝ)
    (hβ : β ≠ 0) (hαγ : α ≠ γ) (P : Polynomial ℝ)
    (hr : 0 < P.natDegree) :
    ¬ FiniteDimensional ℝ
      (Submodule.span ℝ (Set.range (fun n : ℕ =>
        ((mkDerivation ℝ (vectorField α γ β))^[n])
          (Polynomial.aeval energy P)))) :=
  fun h ↦ no_finite_polynomial_closure_polynomial_energy α γ β hβ hαγ P hr
    ((finiteDimensional_span_lieIterate_iff _ _ _ _).1 h)

/-- A nonconstant polynomial of energy has finite polynomial closure exactly
when the damping rates agree, under nonzero coupling. -/
theorem polynomial_energy_finite_closure_iff (α γ β : ℝ)
    (hβ : β ≠ 0) (P : Polynomial ℝ) (hr : 0 < P.natDegree) :
    (∃ V : Submodule ℝ (MvPolynomial (Fin 2) ℝ),
      FiniteDimensional ℝ V ∧ Polynomial.aeval energy P ∈ V ∧
        ∀ p ∈ V, (mkDerivation ℝ (vectorField α γ β)) p ∈ V) ↔ α = γ := by
  constructor
  · intro h
    by_contra hαγ
    exact no_finite_polynomial_closure_polynomial_energy α γ β hβ hαγ P hr h
  · rintro rfl
    exact polynomial_energy_has_finite_closure α β P

end TwoModeBurgers
