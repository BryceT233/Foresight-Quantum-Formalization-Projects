/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/GroverPhaseShift.lean: groverPhaseShift_mulVec_stdVec and
groverPhaseShift_eq_two_ketBraZero_sub_one become diffusion_basis and diffusion_operator.
AxQM/Concrete/GroverRotation.lean: groverIteration_eq_rotation becomes rotate and rotation_matrix.
AxQM/Concrete/GroverSearchIterations.lean: groverIteration_pow_mulVec_groverState
becomes run_amplification. AxQM/Postulates/API/GroverSearchMeasurement.lean:
bornProb_groverSolutionMeasurement_solution becomes amplification_probability.
AxQM/NC/Ch6/Problem6_2.lean: reflectionEvolution_eq_conj_of_prep becomes
diffusion_of_preparation with opposite reflection sign. We construct both directions
inside an arbitrary register from its input and target projection.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Query.Search
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Amplitude amplification

The angle θ is the initial angle from the unmarked axis, half the rotation per query.
The two directions come from the input itself. Normalizing a zero component returns zero,
so the orbit formula still holds when the invariant plane collapses to a line.
-/

@[expose] public noncomputable section

open Qudit Real
open scoped InnerProductSpace

namespace QuantumProgram.Query

variable {H : Qudit} (ψ : UnitState H) (S : Submodule ℂ H.state)

/-- Reflection through the initial state, also called the diffusion operator. -/
def diffusion : H.state ≃ₗᵢ[ℂ] H.state := (ℂ ∙ ψ.val).reflection

/-- Implement diffusion by unpreparing, reflecting about the reference state and preparing. -/
theorem diffusion_of_preparation (φ : UnitState H) (U : H.state ≃ₗᵢ[ℂ] H.state)
    (h : U φ.val = ψ.val) (v : H.state) :
    diffusion ψ v = U (diffusion φ (U.symm v)) := by
  simpa [diffusion, Submodule.map_span, h] using
    Submodule.reflection_map_apply U (ℂ ∙ φ.val) v

/-- Operator identity for the phase shift of Exercise 6.1, with any reference ket. -/
theorem diffusion_operator :
    (diffusion ψ).toLinearMap = (2 : ℂ) • Operator.outer ψ.val ψ.val - 1 := by
  ext v
  change diffusion ψ v = (2 : ℂ) • (inner ℂ ψ.val v • ψ.val) - v
  rw [diffusion, Submodule.reflection_apply,
    Submodule.starProjection_unit_singleton ℂ ψ.norm_eq_one, two_smul ℕ, two_smul ℂ]

/-- Reflection through a basis state fixes just that basis label and negates the others. -/
theorem diffusion_basis {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H.state) (i j : ι) :
    diffusion (UnitState.ofBasis b i) (b j) = if i = j then b j else -b j := by
  rw [diffusion, Submodule.reflection_singleton_apply, UnitState.coe_ofBasis,
    b.inner_eq_ite, b.norm_eq_one]
  by_cases h : i = j <;> simp [h, two_smul]

/-- Normalized component of the input in a subspace, or zero for an absent component. -/
def direction : H.state := NormedSpace.normalize (S.starProjection ψ.val)

/-- The selected direction stays in the corresponding subspace. -/
theorem direction_mem : direction ψ S ∈ S := by
  unfold direction NormedSpace.normalize
  rw [← Complex.coe_smul]
  exact S.smul_mem _ (S.starProjection_apply_mem _)

/-- The overlap with the input is real and nonnegative. -/
theorem inner_direction : inner ℂ ψ.val (direction ψ S) = (‖S.starProjection ψ.val‖ : ℂ) := by
  have hp := S.inner_starProjection_left_eq_right ψ.val (S.starProjection ψ.val)
  rw [Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem _),
    inner_self_eq_norm_sq_to_K] at hp
  unfold direction NormedSpace.normalize
  rw [← Complex.coe_smul, inner_smul_right, ← hp]
  change ((‖S.starProjection ψ.val‖⁻¹ : ℝ) : ℂ) * (‖S.starProjection ψ.val‖ : ℂ) ^ 2 = _
  by_cases h : S.starProjection ψ.val = 0
  · simp [h]
  rw [Complex.ofReal_inv, sq, inv_mul_cancel_left₀ (by simp [h])]

/-- Initial angle from the unmarked direction. -/
def angle : ℝ := arcsin ‖S.starProjection ψ.val‖

/-- Initial marked amplitude. -/
theorem sin_angle : sin (angle ψ S) = ‖S.starProjection ψ.val‖ :=
  sin_arcsin (by linarith [norm_nonneg (S.starProjection ψ.val)])
    ((S.norm_starProjection_apply_le _).trans ψ.norm_eq_one.le)

/-- Initial unmarked amplitude. -/
theorem cos_angle : cos (angle ψ S) = ‖Sᗮ.starProjection ψ.val‖ := by
  have h := S.norm_sq_eq_add_norm_sq_starProjection ψ.val
  rw [ψ.norm_eq_one, one_pow] at h
  rw [angle, cos_arcsin, show 1 - ‖S.starProjection ψ.val‖ ^ 2 =
    ‖Sᗮ.starProjection ψ.val‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]

/-- Polar coordinates in the plane of the unmarked and marked components. -/
def plane (x : ℝ) : H.state :=
  (cos x : ℂ) • direction ψ Sᗮ + (sin x : ℂ) • direction ψ S

/-- Recover the exact input from the two components. -/
theorem plane_angle : plane ψ S (angle ψ S) = ψ.val := by
  rw [plane, cos_angle, sin_angle, direction, direction, Complex.coe_smul, Complex.coe_smul,
    NormedSpace.norm_smul_normalize, NormedSpace.norm_smul_normalize, add_comm,
    S.starProjection_add_starProjection_orthogonal]

/-- One step rotates the search plane through twice the initial angle. -/
theorem rotate (x : ℝ) :
    diffusion ψ (phaseOracle S (plane ψ S x)) = plane ψ S (2 * angle ψ S + x) := by
  have ho : phaseOracle S (plane ψ S x) = plane ψ S (-x) := by
    rw [phaseOracle, plane, map_add, map_smul, map_smul,
      Submodule.reflection_mem_subspace_eq_self (direction_mem ψ Sᗮ),
      Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg (direction_mem ψ S),
      plane, cos_neg, sin_neg, Complex.ofReal_neg, neg_smul, smul_neg]
  have hi : inner ℂ ψ.val (plane ψ S (-x)) = (cos (angle ψ S + x) : ℂ) := by
    rw [plane, inner_add_right, inner_smul_right, inner_smul_right, inner_direction,
      inner_direction, ← cos_angle, ← sin_angle, cos_neg, sin_neg, cos_add]
    push_cast
    ring
  let a := angle ψ S
  have hc : cos (2 * a + x) = 2 * cos a * cos (a + x) - cos x := by
    rw [two_mul_cos_mul_cos, show a - (a + x) = -x by ring, cos_neg,
      show a + (a + x) = 2 * a + x by ring]
    ring
  have hs : sin (2 * a + x) = 2 * sin a * cos (a + x) + sin x := by
    rw [two_mul_sin_mul_cos, show a - (a + x) = -x by ring, sin_neg,
      show a + (a + x) = 2 * a + x by ring]
    ring
  rw [ho, diffusion, Submodule.reflection_apply, Submodule.starProjection_unit_singleton ℂ
    ψ.norm_eq_one, hi, two_smul ℕ]
  rw [← plane_angle ψ S]
  unfold plane
  rw [hc, hs, cos_neg, sin_neg]
  push_cast
  module

/-- With both components present, the two directions form an orthonormal pair. -/
theorem orthonormal_directions (hb : Sᗮ.starProjection ψ.val ≠ 0)
    (hg : S.starProjection ψ.val ≠ 0) :
    Orthonormal ℂ ![direction ψ Sᗮ, direction ψ S] := by
  have ho := (S.mem_orthogonal _).mp (direction_mem ψ Sᗮ) _ (direction_mem ψ S)
  have hn : ‖direction ψ S‖ = 1 := NormedSpace.norm_normalize hg
  have hn' : ‖direction ψ Sᗮ‖ = 1 := NormedSpace.norm_normalize hb
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [inner_self_eq_norm_sq_to_K, hn, hn', ho, inner_eq_zero_symm.mp ho]

/-- Matrix form of a query and diffusion on arbitrary complex coefficients.
The coordinates are ordered unmarked first and marked second. -/
theorem rotation_matrix (v : Fin 2 → ℂ) :
    let a := 2 * angle ψ S
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![cos a, -sin a; sin a, cos a]
    let embed (w : Fin 2 → ℂ) := w 0 • direction ψ Sᗮ + w 1 • direction ψ S
    diffusion ψ (phaseOracle S (embed v)) = embed (R.mulVec v) := by
  have h₀ := rotate ψ S 0
  have h₁ := rotate ψ S (π / 2)
  simp only [plane, cos_zero, sin_zero, Complex.ofReal_zero, Complex.ofReal_one, one_smul,
    zero_smul, add_zero] at h₀
  simp only [plane, cos_pi_div_two, sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
    one_smul, zero_smul, zero_add, cos_add_pi_div_two, sin_add_pi_div_two] at h₁
  dsimp only
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, h₀, h₁]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  module

/-- Exact orbit after k calls to the phase oracle. -/
theorem run_amplification (k : ℕ) :
    (run ψ (fun _ => diffusion ψ) (phaseOracle S) k).val =
      plane ψ S ((2 * k + 1) * angle ψ S) := by
  induction k with
  | zero => simpa [run] using (plane_angle ψ S).symm
  | succ k ih =>
    rw [run_succ, ih, rotate]
    push_cast
    ring_nf

/-- Squared norm of the marked component after amplification. -/
theorem amplification_weight (k : ℕ) :
    ‖S.starProjection (run ψ (fun _ => diffusion ψ) (phaseOracle S) k).val‖ ^ 2 =
      sin ((2 * k + 1) * angle ψ S) ^ 2 := by
  rw [run_amplification, plane, map_add, map_smul, map_smul,
    S.starProjection_apply_eq_zero_iff.mpr (direction_mem ψ Sᗮ),
    Submodule.starProjection_eq_self_iff.mpr (direction_mem ψ S), smul_zero, zero_add]
  by_cases h : S.starProjection ψ.val = 0
  · simp [angle, h]
  rw [norm_smul, direction, NormedSpace.norm_normalize h, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- Born probability of success for arbitrary preparation and marked subspace. -/
theorem amplification_probability (k : ℕ) :
    (POVM.ofSubmodule S).probability
      (Density.pure (run ψ (fun _ => diffusion ψ) (phaseOracle S) k)) true =
        sin ((2 * k + 1) * angle ψ S) ^ 2 := by
  rw [← amplification_weight, POVM.probability_pure]
  change (inner ℂ _ (S.starProjection _)).re = _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), S.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem _)]
  rfl

end QuantumProgram.Query
