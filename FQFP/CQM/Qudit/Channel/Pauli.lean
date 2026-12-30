/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/BlochPauliTwirl.lean: pauliTwirlVec and pauliTwirlInvProb become
pauliScale and pauliWeights. We compute blochMatrix_pauliTwirl with signed weights in
signedPauli_matrix and express pauliTwirlInvProb_nonneg_iff as pauliWeights_nonneg_iff.
AxQM/NC/Ch8/Problem8_3.lean: pauliChannelUnitary, pauliChannel and
pauliChannel_apply_blochState become pauliUnitary, pauli and hasBlochScale_pauli.
We use the existing Pauli matrices and a bundled finite distribution.
AxQM/Postulates/API/UnitalChannelBloch.lean: pauliTwirlInvProb_nonneg_of_channel_blochDiagonal
becomes HasBlochScale.weights_nonneg via the Choi operator on vectorized Paulis.
We strengthen isRandomUnitary_of_blochState_eq_diagonalScaling from Problem8_3.lean
to a unique distribution and a necessary and sufficient condition for existence.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Depolarizing
public import FQFP.CQM.Qudit.State.BlochCoordinates
public import FQFP.LinearAlgebra.Matrix.PauliProduct
import FQFP.CQM.Qudit.Channel.Process.Preparation
import FQFP.CQM.Qudit.Error.Fidelity

/-!
# Pauli noise and diagonal Bloch maps

Nielsen and Chuang, Problem 8.3, diagonal qubit case. In the fixed computational
frame the four weights are determined by the three signed Bloch scale factors.
The Choi operator tests each weight separately, including on the boundary of
the Fujiwara–Algoet tetrahedron.
-/

@[expose] public noncomputable section

open Convexity
open scoped Matrix

namespace Qudit

open PauliString

private lemma pauli_star (i : Fin 4) : star (pauli i) = pauli i := by
  ext a b
  exact pauli_conj_apply i b a

/-- Single-qubit Pauli unitaries in the order I, X, Y, Z. -/
def Qubit.pauliUnitary (i : Fin 4) : unitary (Operator Qubit) :=
  ⟨(LinearMap.toMatrixOrthonormal (ZBasis 2)).symm (pauli i), by
    have h : pauli i * pauli i = 1 := by
      rw [pauli_mul]
      fin_cases i <;> simp [pauliMulPhase, pauliMul, pauli]
    rw [Unitary.mem_iff]
    simp only [← map_star, pauli_star, ← map_mul, h, map_one, and_self]⟩

namespace QuantumChannel

open Qubit Superoperator

/-- Apply one Pauli chosen once from the given distribution, forgetting its label. -/
def pauli (p : StdSimplex ℝ (Fin 4)) : QuantumChannel Qubit Qubit :=
  randomUnitaryOfDistribution p pauliUnitary

/-- Every Pauli channel is random unitary, hence unital. -/
theorem isRandomUnitary_pauli (p : StdSimplex ℝ (Fin 4)) : (pauli p).IsRandomUnitary :=
  isRandomUnitary_randomUnitaryOfDistribution p pauliUnitary

/-- Signed factors for the X, Y and Z coordinates, respectively. -/
def pauliScale (p : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![p 0 + p 1 - p 2 - p 3, p 0 - p 1 + p 2 - p 3, p 0 - p 1 - p 2 + p 3]

/-- Inverse Pauli transform. The entries may be negative for unphysical scales. -/
def pauliWeights (d : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![(1 + d 0 + d 1 + d 2) / 4, (1 + d 0 - d 1 - d 2) / 4,
    (1 - d 0 + d 1 - d 2) / 4, (1 - d 0 - d 1 + d 2) / 4]

/-- The inverse transform always has unit mass, even for signed weights. -/
theorem sum_pauliWeights (d : Fin 3 → ℝ) : ∑ i, pauliWeights d i = 1 := by
  simp [pauliWeights, Fin.sum_univ_four]
  ring

/-- The inverse weights realize the prescribed scale factors algebraically. -/
theorem pauliScale_pauliWeights (d : Fin 3 → ℝ) : pauliScale (pauliWeights d) = d := by
  funext i
  fin_cases i <;> simp [pauliScale, pauliWeights] <;> ring

/-- The three factors recover every normalized distribution. -/
theorem pauliWeights_pauliScale (p : StdSimplex ℝ (Fin 4)) :
    pauliWeights (pauliScale p.weights) = p.weights := by
  have h := p.total_of_fintype
  rw [Fin.sum_univ_four] at h
  funext i
  fin_cases i <;> simp [pauliScale, pauliWeights] <;> linarith

/-- The action is diagonal in the fixed Bloch frame and has no translation. -/
def HasBlochScale (Φ : QuantumChannel Qubit Qubit) (d : Fin 3 → ℝ) : Prop :=
  ∀ (r : BlochBall) (i : Fin 3), (Φ.map r.density).blochVector.val i = d i * r.val i

private def signedPauli (d : Fin 3 → ℝ) : Superoperator Qubit Qubit :=
  ∑ i, (pauliWeights d i : ℂ) • conjugate (pauliUnitary i).val

private lemma pauli_matrix (i : Fin 4) (A : Operator Qubit) :
    LinearMap.toMatrixOrthonormal (ZBasis 2) (conjugate (pauliUnitary i).val A) =
      PauliString.pauli i * LinearMap.toMatrixOrthonormal (ZBasis 2) A * PauliString.pauli i := by
  change LinearMap.toMatrixOrthonormal (ZBasis 2)
    ((pauliUnitary i).val * A * star (pauliUnitary i).val) = _
  rw [map_mul, map_mul, map_star, pauliUnitary]
  simp only [StarAlgEquiv.apply_symm_apply, pauli_star]

private lemma signedPauli_matrix (d : Fin 3 → ℝ) (r : BlochBall) :
    LinearMap.toMatrixOrthonormal (ZBasis 2) (signedPauli d r.density.op) =
      !![⟨(1 + d 2 * r.val 2) / 2, 0⟩, ⟨d 0 * r.val 0 / 2, -(d 1 * r.val 1 / 2)⟩;
         ⟨d 0 * r.val 0 / 2, d 1 * r.val 1 / 2⟩, ⟨(1 - d 2 * r.val 2) / 2, 0⟩] := by
  have hr : LinearMap.toMatrixOrthonormal (ZBasis 2) r.density.op = r.matrix :=
    r.toMatrix_density
  rw [signedPauli, LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smul_apply, map_smul, pauli_matrix, hr]
  rw [Fin.sum_univ_four]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [PauliString.pauli, BlochBall.matrix, pauliWeights, Complex.mul_re, Complex.mul_im] <;>
    ring

variable {Φ : QuantumChannel Qubit Qubit} {d : Fin 3 → ℝ}

private theorem hasBlochScale_iff : Φ.HasBlochScale d ↔ Φ.toSuperoperator = signedPauli d := by
  constructor
  · intro h
    have he (r : BlochBall) : Φ.toSuperoperator r.density.op = signedPauli d r.density.op := by
      apply (LinearMap.toMatrixOrthonormal (ZBasis 2)).injective
      change (Φ.map r.density).toMatrix (ZBasis 2) =
        LinearMap.toMatrixOrthonormal (ZBasis 2) (signedPauli d r.density.op)
      rw [signedPauli_matrix]
      rw [← (Φ.map r.density).density_blochVector, BlochBall.toMatrix_density]
      simp only [BlochBall.matrix, h r]
    apply LinearMap.ext_on_range (UnitState.tomographyPreparation_complete (ZBasis 2))
    intro i
    simpa only [Density.density_blochVector] using
      he (Density.pure (UnitState.tomographyPreparation (ZBasis 2) i)).blochVector
  · intro h r i
    have hm : (Φ.map r.density).toMatrix (ZBasis 2) =
        LinearMap.toMatrixOrthonormal (ZBasis 2) (signedPauli d r.density.op) := by
      rw [Density.toMatrix, op_map, h]
    rw [signedPauli_matrix] at hm
    fin_cases i <;> simp [Density.blochVector, hm] <;> ring

/-- The diagonal Bloch action of a Pauli channel on the whole closed ball. -/
theorem hasBlochScale_pauli (p : StdSimplex ℝ (Fin 4)) :
    (pauli p).HasBlochScale (pauliScale p.weights) := by
  rw [hasBlochScale_iff, signedPauli, pauliWeights_pauliScale]
  exact toSuperoperator_randomUnitaryOfDistribution p pauliUnitary

private lemma inner_pauli (i j : Fin 4) :
    inner ℂ (vectorize (ZBasis 2) (pauliUnitary i).val)
      (vectorize (ZBasis 2) (pauliUnitary j).val) = if i = j then 2 else 0 := by
  rw [inner_vectorize_vectorize]
  change Operator.trace (star (pauliUnitary i).val * (pauliUnitary j).val) = _
  rw [← Operator.trace_toMatrix (ZBasis 2), map_mul, map_star]
  simp only [pauliUnitary, StarAlgEquiv.apply_symm_apply, pauli_star, pauli_trace_mul]

/-- Complete positivity forces every inverse weight to be nonnegative. -/
theorem HasBlochScale.weights_nonneg (h : Φ.HasBlochScale d) (i : Fin 4) :
    0 ≤ pauliWeights d i := by
  have hp := (Φ.completelyPositive.choi_positive (ZBasis 2)).re_inner_nonneg_right
    (vectorize (ZBasis 2) (pauliUnitary i).val)
  rw [hasBlochScale_iff.mp h, signedPauli, map_sum, LinearMap.sum_apply, inner_sum,
    Finset.sum_eq_single i] at hp
  · rw [map_smul, choi_conjugate, LinearMap.smul_apply, inner_smul_right,
      Operator.inner_outer_self, inner_pauli, ite_eq_left rfl, RCLike.re_eq_complex_re] at hp
    norm_num at hp
    linarith
  · intro j _ hji
    simp [choi_conjugate, inner_pauli, hji]
  · simp

/-- Testing the three positive coordinate axes determines all the scale factors. -/
theorem HasBlochScale.unique {e : Fin 3 → ℝ} (h : Φ.HasBlochScale d)
    (g : Φ.HasBlochScale e) : d = e := by
  funext i
  let r : BlochBall := ⟨EuclideanSpace.single i 1, by simp⟩
  simpa [r] using (h r i).symm.trans (g r i)

/-- Read off the exact distribution implementing a diagonal channel. -/
theorem HasBlochScale.eq_pauli_iff (h : Φ.HasBlochScale d) (p : StdSimplex ℝ (Fin 4)) :
    Φ = pauli p ↔ (p.weights : Fin 4 → ℝ) = pauliWeights d := by
  constructor
  · intro hp
    rw [hp] at h
    rw [h.unique (hasBlochScale_pauli p), pauliWeights_pauliScale]
  · intro hp
    apply QuantumChannel.ext
    rw [hasBlochScale_iff.mp h, signedPauli, ← hp]
    exact (toSuperoperator_randomUnitaryOfDistribution p pauliUnitary).symm

/-- A diagonal channel has exactly one distribution on the four Pauli labels.
Equality here is equality of channels, so the representation also works with a reference. -/
theorem HasBlochScale.existsUnique_pauli (h : Φ.HasBlochScale d) :
    ∃! p : StdSimplex ℝ (Fin 4), Φ = pauli p := by
  refine ⟨.ofWeights (pauliWeights d) h.weights_nonneg (sum_pauliWeights d),
    (h.eq_pauli_iff _).mpr rfl, fun p hp => ?_⟩
  ext i
  exact congrFun ((h.eq_pauli_iff p).mp hp) i

/-- All diagonal Bloch channels are mixtures of unitary conjugations. -/
theorem HasBlochScale.isRandomUnitary (h : Φ.HasBlochScale d) : Φ.IsRandomUnitary := by
  obtain ⟨p, rfl⟩ := h.existsUnique_pauli.exists
  exact isRandomUnitary_pauli p

/-- The Fujiwara–Algoet inequalities in terms of the two transverse scales. -/
theorem pauliWeights_nonneg_iff (d : Fin 3 → ℝ) :
    (∀ i, 0 ≤ pauliWeights d i) ↔
      |d 0 + d 1| ≤ 1 + d 2 ∧ |d 0 - d 1| ≤ 1 - d 2 := by
  simp only [abs_le]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    have h₃ := h 3
    simp [pauliWeights] at h₀ h₁ h₂ h₃
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h₀, h₁⟩, h₂, h₃⟩ i
    fin_cases i <;> simp [pauliWeights] <;> linarith

/-- Exact feasibility of a diagonal Bloch map, without a prior bound on the scales. -/
theorem exists_hasBlochScale_iff (d : Fin 3 → ℝ) :
    (∃ Φ : QuantumChannel Qubit Qubit, Φ.HasBlochScale d) ↔
      |d 0 + d 1| ≤ 1 + d 2 ∧ |d 0 - d 1| ≤ 1 - d 2 := by
  rw [← pauliWeights_nonneg_iff]
  refine ⟨fun ⟨_, h⟩ => h.weights_nonneg, fun h => ?_⟩
  let p := StdSimplex.ofWeights (pauliWeights d) h (sum_pauliWeights d)
  refine ⟨pauli p, ?_⟩
  have he : pauliScale p.weights = d := pauliScale_pauliWeights d
  exact he ▸ hasBlochScale_pauli p

/-- Uniform scaling is physical down to the negative endpoint `-1/3`. -/
theorem exists_hasBlochScale_const_iff (t : ℝ) :
    (∃ Φ : QuantumChannel Qubit Qubit, Φ.HasBlochScale (fun _ => t)) ↔
      -1 / 3 ≤ t ∧ t ≤ 1 := by
  rw [exists_hasBlochScale_iff, abs_le, abs_le]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- With replacement probability `p`, each nonidentity Pauli occurs with probability `p/4`. -/
theorem depolarizing_eq_pauli_iff (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (w : StdSimplex ℝ (Fin 4)) :
    depolarizing Qubit (by simp [Qubit]) p hp₀ hp₁ = pauli w ↔
      (w.weights : Fin 4 → ℝ) = ![1 - 3 * p / 4, p / 4, p / 4, p / 4] := by
  have h : (depolarizing Qubit (by simp [Qubit]) p hp₀ hp₁).HasBlochScale (fun _ => 1 - p) := by
    intro r i
    rw [map_depolarizing_bloch, BlochBall.blochVector_density]
    rfl
  suffices he : pauliWeights (fun _ => 1 - p) = ![1 - 3 * p / 4, p / 4, p / 4, p / 4] by
    rw [h.eq_pauli_iff, he]
  funext i
  fin_cases i <;> simp [pauliWeights]
  ring

end QuantumChannel

end Qudit
