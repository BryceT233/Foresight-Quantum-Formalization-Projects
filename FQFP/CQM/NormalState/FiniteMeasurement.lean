/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.NormalState.Finite
public import FQFP.CQM.NormalState.MeasurementExtension
public import FQFP.CQM.Qudit.Measurement.Extension

/-!
# Extension of qudit measurements to Hilbert spaces

Passing from a qudit measurement to its bounded effects commutes with extension.
The extra outcome has probability zero for every embedded qudit state.
-/

public section

open CategoryTheory DaggerCategory

namespace Qudit.POVM

variable {H K : Qudit} {ι : Type*} [Fintype ι] (M : POVM H ι)

/-- Finite-dimensional and Hilbert-space extension give the same measurement. -/
theorem toNormalPOVM_extend (V : H ⟶ K) [IsIsometry V] :
    (M.extend V).toNormalPOVM = M.toNormalPOVM.extend (LIOfIsIsometry V) := by
  apply NormalState.POVM.ext
  funext i
  cases i <;> rfl

/-- Embedding in an arbitrary Hilbert space preserves the entire qudit law and
assigns probability zero to the complementary outcome. -/
theorem probability_toNormalPOVM_extend_map {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (V : H.state →ₗᵢ[ℂ] E)
    (ρ : Density H) (i : Option ι) :
    (M.toNormalPOVM.extend V).probability (ρ.toNormalState.map V) i =
      i.elim 0 (M.probability ρ) := by
  cases i with
  | none => exact M.toNormalPOVM.probability_extend_map_none V ρ.toNormalState
  | some i =>
    exact (M.toNormalPOVM.probability_extend_map_some V ρ.toNormalState i).trans
      (M.probability_toNormalPOVM ρ i)

end Qudit.POVM
