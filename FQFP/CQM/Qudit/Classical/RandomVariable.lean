/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-
leanprover-community/physlib @ 75b21373e4186e9ba004fcd09d7dc6b23001565c
QuantumInfo/ClassicalInfo/Distribution.lean: random variables, mapping their values,
relabeling outcomes, and expectation as a convex combination.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Classical.Distribution
public import Mathlib.Geometry.Convex.ConvexSpace.Module

/-!
# Classical random variables

A finitely supported distribution on the outcomes and a value at each outcome determine
a random variable. Its expectation is defined whenever the values belong to a convex space.
-/

@[expose] public noncomputable section

open Convexity

namespace Qudit

/-- A classical random variable with outcomes in `I` and values in `X`. -/
structure ClassicalRandomVariable (I X : Type*) where
  /-- Distribution on the outcome alphabet. -/
  distribution : StdSimplex ℝ I
  /-- The value observed at each outcome. -/
  value : I → X

namespace ClassicalRandomVariable

universe u

variable {I J : Type*} {X Y : Type u}

instance : Functor (ClassicalRandomVariable I) where
  map f v := ⟨v.distribution, f ∘ v.value⟩

instance : LawfulFunctor (ClassicalRandomVariable I) where
  map_const := rfl
  id_map _ := rfl
  comp_map _ _ _ := rfl

/-- Relabel the outcomes, transporting the distribution and the observed values together. -/
def reindex (e : I ≃ J) : ClassicalRandomVariable I X ≃ ClassicalRandomVariable J X where
  toFun v := ⟨StdSimplex.mapEquiv e v.distribution, v.value ∘ e.symm⟩
  invFun v := ⟨(StdSimplex.mapEquiv e).symm v.distribution, v.value ∘ e⟩
  left_inv v := by simp [Function.comp_def]
  right_inv v := by simp [Function.comp_def]

/-- Relabeling outcomes commutes with applying a function to the values. -/
theorem reindex_map (e : I ≃ J) (f : X → Y) (v : ClassicalRandomVariable I X) :
    reindex e (f <$> v) = f <$> reindex e v := rfl

/-- Expectation is the convex combination of the observed values. -/
def expectation [ConvexSpace ℝ X] (v : ClassicalRandomVariable I X) : X :=
  v.distribution.iConvexComb v.value

/-- The value at an outcome of probability one is the expectation. -/
theorem expectation_of_weights_eq_one [ConvexSpace ℝ X] (v : ClassicalRandomVariable I X)
    {i : I} (hi : v.distribution.weights i = 1) : v.expectation = v.value i := by
  simp [expectation, v.distribution.eq_single_of_weights_eq_one hi]

/-- Relabeling the outcome alphabet preserves expectation. -/
@[simp] theorem expectation_reindex [ConvexSpace ℝ X] (e : I ≃ J)
    (v : ClassicalRandomVariable I X) :
    (reindex e v).expectation = v.expectation := by
  simp [expectation, reindex, StdSimplex.mapEquiv, Function.comp_def]

/-- For a coin the expectation is the binary convex combination of its two values. -/
theorem expectation_coin [ConvexSpace ℝ X] (t : Set.Icc (0 : ℝ) 1) (x y : X) :
    (mk (.coin t) ![x, y]).expectation =
      convexCombPair (t : ℝ) (1 - t) t.property.1 (sub_nonneg.mpr t.property.2)
        (add_sub_cancel ..) x y :=
  (convexCombPair_def ..).symm

/-- For real values on a finite alphabet, expectation is the probability-weighted sum. -/
theorem expectation_eq_sum [Fintype I] (v : ClassicalRandomVariable I ℝ) :
    v.expectation = ∑ i, v.distribution.weights i * v.value i := by
  simp [expectation, Finsupp.sum_fintype]

/-- A real random variable that is nonnegative on its support has nonnegative expectation. -/
theorem expectation_nonneg (v : ClassicalRandomVariable I ℝ)
    (h : ∀ i, v.distribution.weights i ≠ 0 → 0 ≤ v.value i) : 0 ≤ v.expectation := by
  rw [expectation, iConvexComb_eq_sum, Finsupp.sum]
  exact Finset.sum_nonneg fun i hi =>
    mul_nonneg (v.distribution.weights_nonneg i) (h i (Finsupp.mem_support_iff.mp hi))

end ClassicalRandomVariable

end Qudit
