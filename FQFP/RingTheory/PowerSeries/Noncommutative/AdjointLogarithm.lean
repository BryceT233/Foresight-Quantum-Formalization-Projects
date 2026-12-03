/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.RingTheory.PowerSeries.Noncommutative.Conjugation
public import FQFP.RingTheory.PowerSeries.Noncommutative.Palindromic

/-!
# Adjoint representation of the logarithm of an exponential product

Exponentiating the adjoints acts by conjugation by the original ordered product.
Taking formal logarithms gives coefficientwise naturality for the adjoint
representation, including for products of any length.
-/

@[expose] public noncomputable section

namespace FQFP

open PowerSeries Finset

attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A] [Algebra ℚ A]

private theorem action_exp_ad (W V : PowerSeries A) (hW : constantCoeff W = 0) :
    seriesLinearAction (formalExp (adjointSeries W)) V =
      formalExp W * V * formalExp (-W) := adjointSeriesApply_exp W V hW

/-- Adjoint exponentials act by conjugation in the specified order. -/
theorem seriesLinearAction_expListSeries_ad (l : List A) (V : PowerSeries A) :
    seriesLinearAction (expListSeries (l.map (LieAlgebra.ad ℚ A))) V =
      expListSeries l * V * expListSeries (l.reverse.map Neg.neg) := by
  induction l with
  | nil => simp [expListSeries_nil]
  | cons a l ih =>
    rw [List.map_cons, expListSeries_cons_eq_exponentialCurve, seriesLinearAction_mul, ih,
      ← formalExp_monomial_one, ← adjointSeries_monomial_one, action_exp_ad]
    · simp [expListSeries_cons_eq_exponentialCurve, expListSeries_append, ← map_neg,
        formalExp_monomial_one, expListSeries_nil, mul_assoc]
    · rw [← coeff_zero_eq_constantCoeff_apply]; simp [coeff_monomial]

/-- Every homogeneous logarithm coefficient commutes with the adjoint representation. -/
theorem expListLogCoeff_ad (l : List A) (n : ℕ) :
    expListLogCoeff (l.map (LieAlgebra.ad ℚ A)) n =
      LieAlgebra.ad ℚ A (expListLogCoeff l n) := by
  let W := formalLog (expListSeries l)
  have hc : constantCoeff (expListSeries l) = 1 := by simp [expListSeries]
  have hw : constantCoeff W = 0 := constantCoeff_formalLog _
  have hx : formalExp W = expListSeries l := formalExp_formalLog _ hc
  have hi : formalExp (-W) = expListSeries (l.reverse.map Neg.neg) := by
    rw [← formalLog_eq_neg_of_mul_eq_one _ _ hc (expListSeries_mul_reverse_neg l)]
    exact formalExp_formalLog _ (by simp [expListSeries])
  have ha (V : PowerSeries A) :
      seriesLinearAction (expListSeries (l.map (LieAlgebra.ad ℚ A))) V =
        seriesLinearAction (formalExp (adjointSeries W)) V := by
    rw [seriesLinearAction_expListSeries_ad, action_exp_ad _ _ hw, hx, hi]
  have hfaith (P : PowerSeries (Module.End ℚ A)) (a : A) (k : ℕ) :
      coeff k (seriesLinearAction P (C a)) = coeff k P a := by
    rw [coeff_seriesLinearAction, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_eq_single k]
    · simp
    · intro i hi hin
      simp [coeff_C, show k - i ≠ 0 by have := mem_range.mp hi; lia]
    · simp
  have h : expListSeries (l.map (LieAlgebra.ad ℚ A)) = formalExp (adjointSeries W) := by
    ext k a
    simpa only [hfaith] using congrArg (coeff k) (ha (C a))
  rw [← coeff_formalLog_expListSeries, h, formalLog_formalExp _ (constantCoeff_adjointSeries _ hw),
    coeff_adjointSeries, coeff_formalLog_expListSeries]

/-- Intertwining every factor intertwines the logarithmic coefficients of the product. -/
theorem expListLogCoeff_intertwines {V W ι : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (T : V →ₗ[ℚ] W) (x : ι → Module.End ℚ V) (y : ι → Module.End ℚ W)
    (h : ∀ i v, T (x i v) = y i (T v)) (l : List ι) (n : ℕ) (v : V) :
    T (expListLogCoeff (l.map x) n v) = expListLogCoeff (l.map y) n (T v) := by
  let S : Subalgebra ℚ (Module.End ℚ V × Module.End ℚ W) :=
    { carrier := {p | ∀ a, T (p.1 a) = p.2 (T a)}
      add_mem' := fun ha hb a ↦ (map_add T _ _).trans (congrArg₂ (· + ·) (ha a) (hb a))
      mul_mem' := fun ha hb a ↦ (ha _).trans (congrArg _ (hb a))
      algebraMap_mem' := fun r a ↦ by
        change T (r • a) = r • T a
        exact map_smul T r a }
  let f (i : ι) : S := ⟨(x i, y i), h i⟩
  let P := expListLogCoeff (l.map f) n
  have hx := map_expListLogCoeff ((AlgHom.fst ℚ _ _).comp S.val) (l.map f) n
  have hy := map_expListLogCoeff ((AlgHom.snd ℚ _ _).comp S.val) (l.map f) n
  change P.val.1 = _ at hx
  change P.val.2 = _ at hy
  have he := P.property v
  change T (P.val.1 v) = P.val.2 (T v) at he
  rw [hx, hy, List.map_map, List.map_map] at he
  exact he

end FQFP
