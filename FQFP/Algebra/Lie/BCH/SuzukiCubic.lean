/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Algebra.Ring.Defs

/-!
# Cubic cancellation for the five Suzuki stages

Four stages have weight `p` and the middle stage has weight `1 - 4p`.
Their cubic errors cancel when the sum of the cubed weights vanishes.
-/

@[expose] public section

namespace FQFP.BCH

/-- The sum of cubes of the five Strang coefficients. -/
def suzukiCubicCoeff {K : Type*} [CommRing K] (p : K) : K :=
  4 * p ^ 3 + (1 - 4 * p) ^ 3

/-- The five Strang coefficients satisfy the Suzuki cubic cancellation condition. -/
def IsSuzukiCubic {K : Type*} [CommRing K] (p : K) : Prop := suzukiCubicCoeff p = 0

end FQFP.BCH
