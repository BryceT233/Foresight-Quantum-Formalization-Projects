/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Generator
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Adjoint symmetry of the modified sweep generator

Reflection across the real axis followed by adjunction preserves entire functions.
Its negative fixed space is a rational Lie algebra stable under differentiation.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP
open scoped ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A]
  [CompleteSpace A] [StarRing A] [NormedStarGroup A] [StarModule ℂ A]

private def reflectedSkew : LieSubalgebra ℚ (entireClockAlgebra A) where
  carrier := {f | ∀ z, star (f.val (conj z)) = -f.val z}
  zero_mem' := by simp
  add_mem' := by
    intro f h hf hh z
    change star (f.val (conj z) + h.val (conj z)) = -(f.val z + h.val z)
    simp [hf z, hh z, add_comm]
  smul_mem' := by
    intro c f hf z
    change star (c • f.val (conj z)) = -(c • f.val z)
    simp [hf z]
  lie_mem' := by
    intro f h hf hh z
    change star (f.val (conj z) * h.val (conj z) - h.val (conj z) * f.val (conj z)) =
      -(f.val z * h.val z - h.val z * f.val z)
    simp [hf z, hh z]

private theorem clockDerivative_mem_reflectedSkew (f : entireClockAlgebra A)
    (hf : f ∈ reflectedSkew) : clockDerivative A f ∈ reflectedSkew := by
  have he : star ∘ f.val ∘ conj = -f.val := funext hf
  intro z
  have hd := congrFun (deriv_star_conj (f := f.val)) z
  rw [he] at hd
  exact hd.symm.trans deriv.fun_neg

/-- The clock corrections at every positive order are skew-adjoint for real auxiliary time. -/
theorem star_sweepCorrection_real (H : List A) (hH : ∀ x ∈ H, star x = -x)
    (n : ℕ) (hn : 0 < n) (s : ℝ) :
    star ((sweepCorrection H n).val s) = -(sweepCorrection H n).val s := by
  have hm := strangClockCorrection_mem (clockDerivative A) clockDerivative_mul
    reflectedSkew clockDerivative_mem_reflectedSkew (-1) (H.map sweepClockPotential) (by
      intro f hf
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
      intro z
      change star (sweepDensity (conj z) • x) = -(sweepDensity z • x)
      simp [sweepDensity, star_smul, hH x hx, ← Complex.exp_conj]) n hn
  change ∀ z, star ((sweepCorrection H n).val (conj z)) = -(sweepCorrection H n).val z at hm
  simpa using hm (s : ℂ)

/-- Every finite comparison generator is skew-adjoint for real clock and step. -/
theorem star_sweepComparisonGenerator_real (H : List A) (hH : ∀ x ∈ H, star x = -x)
    (q : ℕ) (s δ : ℝ) :
    star (sweepComparisonGenerator H q s δ) = -sweepComparisonGenerator H q s δ := by
  have hs : star H.sum = -H.sum := by
    induction H with
    | nil => simp
    | cons x l ih =>
      rw [List.sum_cons, star_add, hH x List.mem_cons_self,
        ih (fun a ha ↦ hH a (List.mem_cons_of_mem _ ha))]
      abel
  simp [sweepComparisonGenerator, star_smul, hs, star_sweepCorrection_real H hH,
    sweepDensity, ← Complex.exp_conj, Finset.sum_neg_distrib, add_comm]

end TrotterError
