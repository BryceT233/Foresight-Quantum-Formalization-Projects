/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/BlochMatrix.lean: blochVector, exists_blochMatrix_of_isHermitian_trace_one,
blochMatrix_det and blochVector_blochMatrix guide Density.blochVector and its inverse laws.
AxQM/NC/Ch2/Exercise2_72.lean: State.exists_blochState and blochState_injective become
BlochBall.densityEquiv. The purity and boundary results blochState_purity and
blochState_isPure_iff_norm_one become purity_density and isPure_density_iff.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.BlochBall
public import FQFP.CQM.Qudit.State.PurityCriterion
import Mathlib.Analysis.Matrix.PosDef

/-!
# Mixed qubits in Bloch coordinates

Nielsen and Chuang, Exercise 2.72. The lower off-diagonal entry fixes the sign convention
for the second coordinate. The sphere represents precisely the pure densities.
-/

@[expose] public noncomputable section

open scoped ComplexOrder Matrix

namespace Qudit

private lemma qubit_entries (ρ : Density Qubit) :
    let M := ρ.toMatrix (ZBasis 2)
    (M 0 0).im = 0 ∧ M 1 1 = 1 - M 0 0 ∧ M 0 1 = star (M 1 0) := by
  have h := (ρ.posSemidef_toMatrix (ZBasis 2)).isHermitian
  have ht := ρ.trace_toMatrix (ZBasis 2)
  rw [Matrix.trace_fin_two] at ht
  exact ⟨Complex.conj_eq_iff_im.mp (h.apply 0 0), eq_sub_of_add_eq' ht, (h.apply 0 1).symm⟩

/-- Recover the Cartesian Bloch coordinates of an arbitrary qubit density. -/
def Density.blochVector (ρ : Density Qubit) : BlochBall :=
  let M := ρ.toMatrix (ZBasis 2)
  ⟨!₂[2 * (M 1 0).re, 2 * (M 1 0).im, 2 * (M 0 0).re - 1], by
    obtain ⟨h₀, h₁, h₂⟩ := qubit_entries ρ
    have hd := (ρ.posSemidef_toMatrix (ZBasis 2)).det_nonneg
    rw [Matrix.det_fin_two, h₁, h₂] at hd
    have hr := hd.1
    simp [Complex.mul_re, h₀] at hr
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [M]
    linarith only [hr]⟩

/-- Reconstructing the density from its coordinates recovers the original state. -/
theorem Density.density_blochVector (ρ : Density Qubit) : ρ.blochVector.density = ρ := by
  apply Density.ext
  apply (LinearMap.toMatrixOrthonormal (ZBasis 2)).injective
  change ρ.blochVector.density.toMatrix _ = ρ.toMatrix _
  rw [BlochBall.toMatrix_density]
  obtain ⟨h₀, h₁, h₂⟩ := qubit_entries ρ
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [BlochBall.matrix, Density.blochVector, h₀, h₁, h₂]
  ring

namespace BlochBall

/-- Reading the coordinates of a Bloch density recovers the original point. -/
theorem blochVector_density (r : BlochBall) : r.density.blochVector = r := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [Density.blochVector, toMatrix_density, matrix] <;> ring

/-- The closed Bloch ball parameterizes all qubit densities without redundancy. -/
def densityEquiv : BlochBall ≃ Density Qubit where
  toFun := density
  invFun := Density.blochVector
  left_inv := blochVector_density
  right_inv := Density.density_blochVector

/-- The squared Bloch radius determines the purity. -/
theorem purity_density (r : BlochBall) : r.density.purity = (1 + ‖r.val‖ ^ 2) / 2 := by
  rw [Density.purity, sq]
  change r.density.expectation r.density.op = _
  rw [expectation_density, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- Exactly the points on the boundary represent pure states. -/
theorem isPure_density_iff (r : BlochBall) : r.density.IsPure ↔ ‖r.val‖ = 1 := by
  rw [← Density.purity_eq_one_iff_isPure, purity_density]
  constructor
  · intro h
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    linarith
  · intro h
    rw [h]
    norm_num

end BlochBall

/-- The mixed-state coordinates extend the Bloch vector of a unit vector. -/
theorem Density.blochVector_pure (u : UnitState Qubit) :
    (Density.pure u).blochVector = BlochSphere.toBall u.blochVector := by
  rw [← u.density_blochVector, BlochBall.blochVector_density]

end Qudit
