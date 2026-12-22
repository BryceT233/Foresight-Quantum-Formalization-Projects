/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Carleman.TwoModeBurgers.Obstruction

/-!
# Finite polynomial closure of the two-mode energy

When both damping rates agree, the energy observable is an eigenvector of the
Lie derivative. Its one-generator span is therefore a finite invariant space.

When the coupling is nonzero and the damping rates differ, the `(n + 2)`nd Lie
derivative has a nonzero `a²b^(n+1)` coefficient. The resulting unbounded degree
growth gives the converse in `energy_finite_polynomial_closure_iff`.
-/

@[expose] public section

noncomputable section

namespace TwoModeBurgers

open MvPolynomial

/-- In the equal-damping model, energy is a Lie-derivative eigenvector. -/
lemma lieDerivation_energy_eq_smul (α β : ℝ) :
    (mkDerivation ℝ (vectorField α α β)) energy = (-(2 * α)) • energy := by
  rw [lieDerivation_energy_of_equal_damping]
  simp [Algebra.smul_def]

/-- Energy is a nonzero polynomial observable. -/
lemma energy_ne_zero : energy ≠ 0 := by
  intro h
  have he := congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ aeval ![(1 : ℝ), 0] p) h
  norm_num [energy] at he

/-- The invariant energy span has dimension exactly one. -/
theorem finrank_energy_span : Module.finrank ℝ (ℝ ∙ energy) = 1 :=
  finrank_span_singleton energy_ne_zero

/-- The energy span is preserved by the equal-damping Lie derivative. -/
theorem energy_span_invariant (α β : ℝ) (p : MvPolynomial (Fin 2) ℝ)
    (hp : p ∈ ℝ ∙ energy) : (mkDerivation ℝ (vectorField α α β)) p ∈ ℝ ∙ energy := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hp
  rw [Derivation.map_smul, lieDerivation_energy_eq_smul, smul_smul]
  exact Submodule.mem_span_singleton.mpr ⟨r * (-(2 * α)), rfl⟩

/-- Equal damping gives an exact finite polynomial closure of energy. -/
theorem energy_has_finite_polynomial_closure (α β : ℝ) :
    ∃ V : Submodule ℝ (MvPolynomial (Fin 2) ℝ),
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V = 1 ∧ energy ∈ V ∧
        ∀ p ∈ V, (mkDerivation ℝ (vectorField α α β)) p ∈ V := by
  refine ⟨ℝ ∙ energy, ?_, finrank_energy_span,
    Submodule.mem_span_singleton_self _, ?_⟩
  · infer_instance
  · exact energy_span_invariant α β

/-! ## Leading coefficients under unequal damping -/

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
  rw [lieDerivation_energy, neg_mul]
  exact ((isHomogeneous_C_mul_X_pow α 0 2).neg.sub
    (isHomogeneous_C_mul_X_pow γ 1 2)).totalDegree_le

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
  simp only [AddMonoidAlgebra.coeff_add, add_apply, mul_assoc, coeff_C_mul,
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
      simpa only [Nat.add_comm 1 n] using coefficient_two_lieIterate_add_of_totalDegree_le
        α γ β 1 n 1 energy (lieDerivation_energy_totalDegree_le_two α γ β)
    _ = _ := by
      rw [coefficient_lieIterate_energy_base, mul_pow]
      ring

/-- Anisotropic damping gives every later energy iterate its maximal degree. -/
theorem lieIterate_energy_totalDegree (α γ β : ℝ) (hβ : β ≠ 0)
    (hαγ : α ≠ γ) (n : ℕ) :
    (((mkDerivation ℝ (vectorField α γ β))^[n + 2]) (energy)).totalDegree = n + 3 := by
  have hseed : (((mkDerivation ℝ (vectorField α γ β))^[2]) energy).coeff
      (Finsupp.single 0 2 + Finsupp.single 1 1) ≠ 0 := by
    rw [coefficient_lieIterate_energy_base]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hβ) (sub_ne_zero.mpr hαγ.symm)
  simpa only [Nat.add_comm 1 n] using
    lieIterate_add_totalDegree_eq_of_coefficient_two_ne_zero α γ β hβ 1 n 1 energy
      (lieDerivation_energy_totalDegree_le_two α γ β) hseed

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
