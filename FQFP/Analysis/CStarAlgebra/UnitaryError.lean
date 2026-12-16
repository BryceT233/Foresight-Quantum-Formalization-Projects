/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Error propagation for unitary products

Multiplication on either side by a unitary preserves norms, including in the
zero algebra. A right factor commuting with the exact evolution can be kept
inside the error throughout the telescoping argument.
-/

public section

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

/-- The errors of two successive unitary factors add in operator norm. -/
theorem TrotterError.unitary_mul_error (a b c d : unitary A) :
    ‖((a * b : unitary A) : A) - (c * d : unitary A)‖ ≤ ‖(a : A) - c‖ + ‖(b : A) - d‖ := by
  change ‖(a : A) * b - (c : A) * d‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((a : A) * d) _).trans_eq ?_
  rw [← mul_sub, ← sub_mul, CStarRing.norm_coe_unitary_mul, CStarRing.norm_mul_coe_unitary,
    add_comm]

namespace CStarRing

/-- Error measured after right multiplication by an invariant input operator accumulates
at most linearly under repeated unitary steps. Only the exact step needs to commute with it. -/
theorem norm_pow_sub_pow_mul_le (V U : unitary A) {P : A} (h : Commute (U : A) P) (r : ℕ) :
    ‖((V : A) ^ r - (U : A) ^ r) * P‖ ≤ r * ‖((V : A) - U) * P‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he : ((V : A) ^ (r + 1) - (U : A) ^ (r + 1)) * P =
        (V : A) * (((V : A) ^ r - (U : A) ^ r) * P) +
          (((V : A) - U) * P) * (U : A) ^ r := by
      rw [mul_assoc ((V : A) - U), ← (h.pow_left r).eq, ← mul_assoc,
        ← mul_assoc ((V : A) - U), ← add_mul, mul_sub, sub_mul (V : A), sub_add_sub_cancel,
        pow_succ', pow_succ']
    rw [he, Nat.cast_succ, add_mul, one_mul]
    refine (norm_add_le ..).trans ?_
    rw [norm_coe_unitary_mul, norm_mul_mem_unitary _ (pow_mem U.property r)]
    exact add_le_add_left ih _

/-- Repeating unitary steps increases the norm error by at most the step count. -/
theorem norm_pow_sub_pow_le (V U : unitary A) (r : ℕ) :
    ‖(V : A) ^ r - (U : A) ^ r‖ ≤ r * ‖(V : A) - U‖ := by
  simpa only [mul_one] using norm_pow_sub_pow_mul_le V U (Commute.one_right _) r

end CStarRing
