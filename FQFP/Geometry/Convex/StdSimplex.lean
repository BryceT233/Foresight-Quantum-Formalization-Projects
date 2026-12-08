/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Probability weights on a finite type

A normalized family of nonnegative weights on a finite index type gives a standard simplex point.
-/

@[expose] public section

namespace Convexity.StdSimplex

variable {R ι : Type*} [PartialOrder R] [Semiring R] [Fintype ι]

/-- Bundle nonnegative weights of total one on a finite type. -/
noncomputable def ofWeights (w : ι → R) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    StdSimplex R ι where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg i := by simpa using hw i
  total := by simpa [Finsupp.sum_fintype] using hs

@[simp] theorem weights_ofWeights (w : ι → R) (hw hs) (i : ι) :
    (ofWeights w hw hs).weights i = w i := rfl

end Convexity.StdSimplex
