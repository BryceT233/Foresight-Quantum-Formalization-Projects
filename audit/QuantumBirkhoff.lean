/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Channel.QuantumBirkhoff

/-! # Check the dimension threshold for unital channels and the odd-dimensional witness -/

open Qudit Qudit.QuantumChannel Convexity
open scoped Matrix

namespace FQFP.Audit

/-- A single distribution and one family of unitaries work on every operator. -/
theorem unitalQubitDecomposition {H : Qudit} (hd : Module.finrank ℂ H.state = 2)
    (Φ : QuantumChannel H H) (h : Φ.toSuperoperator 1 = 1) :
    ∃ (ι : Type) (_ : Fintype ι) (p : StdSimplex ℝ ι) (U : ι → unitary (Operator H)),
      ∀ X : Operator H, Φ.toSuperoperator X =
        ∑ i, (p.weights i : ℂ) • ((U i).val * X * star (U i).val) := by
  obtain ⟨ι, _, p, U, rfl⟩ := (isRandomUnitary_iff_isUnital_of_finrank_eq_two hd).mpr
    (show Φ.IsUnital from h)
  refine ⟨ι, inferInstance, p, U, fun X => ?_⟩
  rw [toSuperoperator_randomUnitaryOfDistribution, LinearMap.sum_apply]
  rfl

/-- Check the normalization and the plain transpose on the entire operator space. -/
theorem oddWernerHolevo {H : Qudit} {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ H.state)
    (hn : 3 ≤ n) (ho : Odd n) :
    ∃ Φ : QuantumChannel H H, Φ.IsUnital ∧ ¬ Φ.IsRandomUnitary ∧
      ∀ X : Operator H, ((n : ℂ) - 1) • LinearMap.toMatrixOrthonormal b (Φ.toSuperoperator X) =
        X.trace • (1 : Matrix (Fin n) (Fin n) ℂ) - (LinearMap.toMatrixOrthonormal b X)ᵀ := by
  have h : 1 < n := by lia
  refine ⟨wernerHolevo b h, isUnital_wernerHolevo b h,
    not_isRandomUnitary_wernerHolevo b h ho, fun X => ?_⟩
  rw [toMatrix_wernerHolevo, smul_inv_smul₀ (sub_ne_zero.mpr (by exact_mod_cast h.ne'))]

/-- The first failure occurs in dimension three and persists in every higher dimension. -/
theorem unitalCounterexampleIff (H : Qudit) :
    (∃ Φ : QuantumChannel H H, Φ.IsUnital ∧ ¬ Φ.IsRandomUnitary) ↔
      3 ≤ Module.finrank ℂ H.state := by
  refine ⟨?_, exists_isUnital_not_isRandomUnitary⟩
  rintro ⟨Φ, hu, hn⟩
  by_contra! h
  exact hn ((forall_isUnital_isRandomUnitary_iff H).mpr (by lia) Φ hu)

end FQFP.Audit
