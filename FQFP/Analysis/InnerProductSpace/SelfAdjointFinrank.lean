/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/InnerProductSpace/SelfAdjointFinrank.lean: dimension via skew adjoints.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import TauCeti.Algebra.Star.SelfAdjoint.BaseChange
public import TauCeti.LinearAlgebra.Complex.Module

/-!
# Real dimension of Hermitian operators

TauCeti's dimension formula identifies the real finrank of the self-adjoint part with
the complex finrank of the ambient module. For operators the latter is a square.
-/

public section

/-- **The real dimension of the self-adjoint (Hermitian) operators on a finite-dimensional complex
inner product space `E` is `(finrank ℂ E)²`**:
`finrank ℝ (selfAdjoint (E →L[ℂ] E)) = (finrank ℂ E)²`.

The star on `E →L[ℂ] E` is the adjoint, so `selfAdjoint (E →L[ℂ] E)` is the space of Hermitian
operators. Applying `TauCeti.finrank_selfAdjoint_submodule_eq` reduces the claim to the complex
dimension `finrank ℂ (E →L[ℂ] E) = (finrank ℂ E)²`, computed via the linear equivalence with
`E →ₗ[ℂ] E` (`LinearMap.toContinuousLinearMap`, all linear maps on a finite-dimensional space being
continuous) and `Module.finrank_linearMap`. For `d = finrank ℂ E` this records the `d²` real degrees
of freedom of a Hermitian operator on a `d`-dimensional space — the ambient dimension in the
Carathéodory bound of Nielsen & Chuang, Exercise 12.11. -/
theorem finrank_real_selfAdjoint_continuousLinearMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    Module.finrank ℝ (selfAdjoint (E →L[ℂ] E)) = (Module.finrank ℂ E) ^ 2 := by
  change Module.finrank ℝ (selfAdjoint.submodule ℝ (E →L[ℂ] E)) = _
  rw [TauCeti.finrank_selfAdjoint_submodule_eq ℝ (E →L[ℂ] E)
    Complex.mem_range_algebraMap_of_isSelfAdjoint Complex.val_mk0_I_mem_skewAdjoint,
    ← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := E) (F' := E)).finrank_eq,
    Module.finrank_linearMap ℂ ℂ E E, sq]
