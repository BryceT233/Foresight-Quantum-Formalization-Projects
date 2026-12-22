/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import TauCeti.LinearAlgebra.Charpoly.Comp
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Nonzero characteristic roots of a composite

Reversing the factors can change the multiplicity of zero when the ranks differ.
All other roots retain their multiplicities.
-/

public section

variable {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]

/-- Composites in opposite orders have the same nonzero characteristic roots. -/
theorem LinearMap.nonzero_roots_charpoly_comp_comm {M N : Type*}
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    (f ∘ₗ g).charpoly.roots.filter (· ≠ 0) = (g ∘ₗ f).charpoly.roots.filter (· ≠ 0) := by
  have h := congrArg (fun p : Polynomial R => p.roots.filter (· ≠ 0))
    (LinearMap.X_pow_finrank_mul_charpoly_comp_comm g f)
  simpa [Polynomial.roots_mul, LinearMap.charpoly_monic, Polynomial.Monic.ne_zero,
    Multiset.filter_nsmul, Multiset.filter_singleton] using h

/-- Rectangular matrix products agree on nonzero roots with multiplicity in either order. -/
theorem Matrix.nonzero_roots_charpoly_mul_comm {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ R) (B : Matrix κ ι R) :
    (A * B).charpoly.roots.filter (· ≠ 0) = (B * A).charpoly.roots.filter (· ≠ 0) := by
  simpa only [← Matrix.mulVecLin_mul, Matrix.charpoly_mulVecLin] using
    LinearMap.nonzero_roots_charpoly_comp_comm A.mulVecLin B.mulVecLin
