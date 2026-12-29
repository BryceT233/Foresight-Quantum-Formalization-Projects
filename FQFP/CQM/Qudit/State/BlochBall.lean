/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/BlochMatrix.lean: the Pauli density matrix and its Gram positivity certificate.
AxQM/Postulates/API/BlochState.lean: density of a Bloch vector.
AxQM/Postulates/API/BlochStateMix.lean: affine mixtures of Bloch coordinates.
AxQM/Postulates/API/BlochHSOverlap.lean: the trace overlap in Cartesian coordinates.
AxQM/NC/Ch2/Exercise2_72.lean: blochState_zero_eq_maximallyMixed becomes density_zero,
using the computational-basis calculation from FQFP's depolarizing channel.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Pure.BlochSphere
public import FQFP.CQM.Qudit.State.Composite.Basic
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# The closed Bloch ball

Cartesian coordinates parameterize the density matrix in the computational basis.
On the boundary this construction agrees with the existing Bloch vector of a pure state.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Qudit

/-- Bloch coordinates for mixed qubits. -/
abbrev BlochBall : Type := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- A pure Bloch point belongs to the closed Bloch ball. -/
def BlochSphere.toBall (r : BlochSphere) : BlochBall :=
  ⟨r.val, Metric.sphere_subset_closedBall r.property⟩

namespace BlochBall

/-- The Pauli density matrix in the computational basis. -/
def matrix (r : BlochBall) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨(1 + r.val 2) / 2, 0⟩, ⟨r.val 0 / 2, -(r.val 1 / 2)⟩;
     ⟨r.val 0 / 2, r.val 1 / 2⟩, ⟨(1 - r.val 2) / 2, 0⟩]

/-- The closed ball bound ensures positivity of the Pauli density matrix. -/
lemma matrix_posSemidef (r : BlochBall) : r.matrix.PosSemidef := by
  let d : ℝ := (1 - ‖r.val‖ ^ 2) / 4
  have hd : 0 ≤ d := by
    have hr : ‖r.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using r.property
    dsimp [d]
    nlinarith [sq_nonneg ‖r.val‖, norm_nonneg r.val, mul_self_le_mul_self (norm_nonneg _) hr]
  have hgram : r.matrix = r.matrixᴴ * r.matrix + (d : ℂ) • 1 := by
    dsimp only [d]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    ext i j : 2
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [matrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring
  rw [hgram]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).add
    (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hd))

/-- The density of the qubit with these Bloch coordinates. -/
def density (r : BlochBall) : Density Qubit :=
  Density.ofMatrix (ZBasis 2) r.matrix (matrix_posSemidef r) (by
    apply Complex.ext <;> simp [Matrix.trace, matrix, Fin.sum_univ_two]
    ring)

/-- The computational coordinates of the constructed density. -/
lemma toMatrix_density (r : BlochBall) : r.density.toMatrix (ZBasis 2) = r.matrix :=
  Density.toMatrix_ofMatrix ..

/-- The center of the ball is the maximally mixed qubit. -/
theorem density_zero : density ⟨0, by simp⟩ = Density.maximallyMixed Qubit (by simp [Qubit]) := by
  apply Density.ext
  apply (LinearMap.toMatrixOrthonormal (ZBasis 2)).injective
  change (density ⟨0, by simp⟩).toMatrix _ = _
  rw [toMatrix_density, Density.op_maximallyMixed]
  change _ = LinearMap.toMatrix (ZBasis 2).toBasis (ZBasis 2).toBasis _
  rw [map_smul, LinearMap.toMatrix_one]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [matrix, Qubit, Matrix.one_apply, Complex.mul_re, Complex.mul_im]

/-- Convex combinations stay in the Bloch ball. -/
def mix (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (r s : BlochBall) : BlochBall :=
  ⟨p • r.val + (1 - p) • s.val,
    convex_closedBall _ _ r.property s.property hp (sub_nonneg.mpr hp') (by ring)⟩

/-- Mixing coordinates gives the same density as mixing the states. -/
theorem density_mix (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (r s : BlochBall) :
    (mix p hp hp' r s).density = Density.mix p hp hp' r.density s.density := by
  apply Density.ext
  apply (LinearMap.toMatrixOrthonormal (ZBasis 2)).injective
  change (mix p hp hp' r s).density.toMatrix _ = _
  rw [toMatrix_density, Density.op_mix]
  change _ = (LinearMap.toMatrix (ZBasis 2).toBasis (ZBasis 2).toBasis) _
  rw [map_add, map_smul, map_smul]
  change _ = (p : ℂ) • r.density.toMatrix _ + ((1 - p : ℝ) : ℂ) • s.density.toMatrix _
  rw [toMatrix_density, toMatrix_density]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrix, mix, Complex.mul_re, Complex.mul_im] <;> ring

/-- The trace overlap of mixed qubits depends only on the Euclidean dot product. -/
theorem expectation_density (r s : BlochBall) :
    r.density.expectation s.density.op = (1 + r.val ⬝ᵥ s.val) / 2 := by
  rw [Density.expectation, Density.expectationComplex, ← Operator.trace_toMatrix (ZBasis 2)]
  change (Matrix.trace ((LinearMap.toMatrixAlgEquiv (ZBasis 2).toBasis)
    (s.density.op * r.density.op))).re = _
  rw [map_mul]
  change ((s.density.toMatrix (ZBasis 2) * r.density.toMatrix (ZBasis 2)).trace).re = _
  rw [toMatrix_density, toMatrix_density]
  simp [matrix, Matrix.trace, Fin.sum_univ_two, dotProduct, Fin.sum_univ_three,
    Complex.mul_re]
  ring

end BlochBall

/-- The Bloch vector of a unit qubit reconstructs its pure density. -/
theorem UnitState.density_blochVector (u : UnitState Qubit) :
    (BlochSphere.toBall u.blochVector).density = Density.pure u := by
  apply Density.ext
  apply (LinearMap.toMatrixOrthonormal (ZBasis 2)).injective
  change (BlochSphere.toBall u.blochVector).density.toMatrix _ = (Density.pure u).toMatrix _
  rw [BlochBall.toMatrix_density]
  let v : EuclideanSpace ℂ (Fin 2) := u.val
  have hv : ‖v‖ = 1 := u.norm_eq_one
  have hn : Complex.normSq (v 0) + Complex.normSq (v 1) = 1 := by
    simpa only [Fin.sum_univ_two, Complex.sq_norm, hv, one_pow] using
      (EuclideanSpace.norm_sq_eq v).symm
  apply Matrix.ext
  intro i j
  rw [Density.toMatrix, LinearMap.toMatrixOrthonormal_apply_apply, Density.pure_apply,
    inner_smul_right, ZBasis_apply, ZBasis_apply]
  change _ = inner ℂ v (EuclideanSpace.single j 1) * inner ℂ (EuclideanSpace.single i 1) v
  rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [BlochBall.matrix, BlochSphere.toBall, UnitState.blochVector, UnitState.blochCoords,
      v, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] at hn ⊢ <;>
      linarith

end Qudit
