/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.ProductFormula
public import FQFP.CQM.Qudit.State.Spectral.EnergyProjection

/-!
# Propagation of error on an invariant input subspace
-/

public section

namespace CStarRing

/-- Error measured after right multiplication by an invariant input operator accumulates
at most linearly under repeated unitary steps. Only the exact step needs to commute with it. -/
theorem norm_pow_sub_pow_mul_le {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    (V U : unitary A) {P : A} (h : Commute (U : A) P) (r : ℕ) :
    ‖((V : A) ^ r - (U : A) ^ r) * P‖ ≤ r * ‖((V : A) - U) * P‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he : ((V : A) ^ (r + 1) - (U : A) ^ (r + 1)) * P =
        (V : A) * (((V : A) ^ r - (U : A) ^ r) * P) +
          (((V : A) - U) * P) * (U : A) ^ r := by
      rw [mul_assoc ((V : A) - U), ← (h.pow_left r).eq, ← mul_assoc]
      rw [pow_succ' (V : A), pow_succ' (U : A)]
      noncomm_ring
    rw [he, Nat.cast_succ, add_mul, one_mul]
    apply (norm_add_le ..).trans
    rw [norm_coe_unitary_mul, ← SubmonoidClass.coe_pow U r, norm_mul_coe_unitary]
    simpa only [SubmonoidClass.coe_pow] using add_le_add_left ih ‖((V : A) - U) * P‖

end CStarRing

namespace Qudit

/-- The right-projected operator error bounds the error on each supported input vector. -/
theorem norm_apply_le_of_fixed_input {S : Qudit} (A P : Operator S) {v : S.state}
    (hv : P v = v) : ‖A v‖ ≤ ‖A * P‖ * ‖v‖ := by
  simpa only [LinearMap.coe_toContinuousLinearMap', mul_apply_eq_comp, hv,
    Operator.norm_toContinuousLinearMap] using (LinearMap.toContinuousLinearMap (A * P)).le_opNorm v

/-- Repeating an approximate step on the low-energy subspace of a Hamiltonian. -/
theorem norm_pow_sub_exactEvolution_mul_energyProjection_le {S : Qudit} {Γ : ℕ}
    (A : Fin Γ → Operator S) (hA : ∀ i, star (A i) = -(A i)) (H : Operator S)
    (hH : H.IsSymmetric) (hgen : ∑ i, A i = (-Complex.I) • H)
    (V : unitary (Operator S)) (E t : ℝ) {r : ℕ} (hr : 0 < r) :
    ‖((V : Operator S) ^ r - ↑(exactEvolution A hA t)) * Operator.energyProjection H hH E‖ ≤
      r * ‖((V : Operator S) - ↑(exactEvolution A hA (t / r))) *
        Operator.energyProjection H hH E‖ := by
  rw [exactEvolution_eq_pow_of_div A hA t hr, SubmonoidClass.coe_pow]
  apply CStarRing.norm_pow_sub_pow_mul_le
  change Commute (NormedSpace.exp ((t / r) • ∑ i, A i)) _
  rw [hgen, ← Complex.coe_smul, smul_smul]
  exact Operator.commute_exp_smul_energyProjection hH E _

end Qudit
