/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic

/-!
# Real scalars on a complete normed `ℚ`-algebra

A complete normed ring `𝔸` with a `NormedAlgebra ℚ 𝔸` structure carries a `NormedAlgebra ℝ 𝔸`
structure, and that structure is unique.

## Main results

* Mathlib's `normedAlgebraReal` constructs `NormedAlgebra ℝ 𝔸` by extending the continuous ring
  homomorphism `algebraMap ℚ 𝔸` along the dense inclusion `ℚ → ℝ`.

Use `open scoped RealScalar` to synthesize the canonical real structure from the rational
structure and completeness. This opt-in instance has low priority, so an existing real
structure is preferred. State real-time bounds with the ambient real algebra.
`NormedAlgebra.real_induction` lets their proofs use a construction over rational scalars.

-/

@[expose] public noncomputable section

namespace RealScalar

attribute [scoped instance 100] normedAlgebraReal

end RealScalar

/-- To prove a property of a real Banach algebra structure, it suffices to prove it for
the unique real structure extending each rational Banach algebra structure. -/
@[elab_as_elim]
theorem NormedAlgebra.real_induction {A : Type*} [NormedRing A] [CompleteSpace A]
    (N : NormedAlgebra ℝ A) {motive : NormedAlgebra ℝ A → Prop}
    (rat : ∀ [NormedAlgebra ℚ A], motive (normedAlgebraReal A)) : motive N := by
  let := N
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact Subsingleton.elim (normedAlgebraReal A) N ▸ rat
