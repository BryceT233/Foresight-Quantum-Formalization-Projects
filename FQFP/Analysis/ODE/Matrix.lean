/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.ODE.Linear
public import FQFP.Analysis.Normed.Algebra.MatrixExponential
public import FQFP.LinearAlgebra.Matrix.Dual

/-!
# Finite-coordinate formulas for linear dual evolution

## Main results

* `LinearMap.dualTrajectory_matrix_exp`: the trajectory in any finite basis is a matrix
  exponential with the transposed generator.
-/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace LinearMap
variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]
  [Fintype ι] [DecidableEq ι]

/-- The forced dual evolution equation in basis coordinates uses the transposed generator. -/
lemma hasDerivAt_dual_coordinates_iff (B : Module.Basis ι ℝ E) (T : Module.End ℝ E)
    (Y : ℝ → Module.Dual ℝ E) (t : ℝ) (r : ι → ℝ) :
    HasDerivAt (fun s i ↦ Y s (B i))
        (((toMatrix B B T).transpose).mulVec (fun i ↦ Y t (B i)) + r) t ↔
      ∀ i, HasDerivAt (fun s ↦ Y s (B i)) (T.dualMap (Y t) (B i) + r i) t := by
  rw [hasDerivAt_pi]
  simp only [Pi.add_apply, dualMap_coordinates]

lemma dualTrajectory_matrix_exp (B : Module.Basis ι ℝ E) (T : Module.End ℝ E)
    (ℓ₀ : Module.Dual ℝ E) (Y : ℝ → Module.Dual ℝ E) (hinit : Y 0 = ℓ₀)
    (hode : ∀ t p, HasDerivAt (fun s => Y s p) (T.dualMap (Y t) p) t) (t : ℝ) :
    (fun i => Y t (B i)) =
      (NormedSpace.exp (t • (LinearMap.toMatrix B B T).transpose)).mulVec
        (fun i => ℓ₀ (B i)) := by
  let A := (LinearMap.toMatrix B B T).transpose
  let L := LinearMap.toContinuousLinearMap A.mulVecLin
  have hY (s : ℝ) : HasDerivAt (fun s i => Y s (B i)) (L (fun i => Y s (B i))) s := by
    simpa only [L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, A, add_zero] using
      (hasDerivAt_dual_coordinates_iff B T Y s 0).2 fun i ↦ by
        simpa only [Pi.zero_apply, add_zero] using hode s (B i)
  have heq : (fun s i ↦ Y s (B i)) =
      (fun s ↦ (NormedSpace.exp (s • A)).mulVec (fun i ↦ ℓ₀ (B i))) := by
    apply (L.existsUnique_trajectory (fun i ↦ ℓ₀ (B i))).unique
    · exact ⟨by simp [hinit], hY⟩
    · exact ⟨by simp, Matrix.hasDerivAt_exp_smul_mulVec A (fun i ↦ ℓ₀ (B i))⟩
  exact congrFun heq t

end LinearMap
