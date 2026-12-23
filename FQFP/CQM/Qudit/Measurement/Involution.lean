/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/PauliMeasurement.lean: signMeasurement and the two Born probabilities.
AxQM/Postulates/API/StabilizerMeasurement.lean: anticommuting and commuting checks.
Here the sign instrument acts on mixed states and keeps unnormalized branches.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.Observable

/-! # Measuring a self-adjoint involution

Use a fixed pair of labels even for ±I, where one of the two projections vanishes.
The false label denotes +1 and the true label denotes −1, as in a syndrome bit.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Qudit.Observable

variable {H : Qudit} (A : Observable H)

/-- The effect (I ± A)/2 for a sign measurement. -/
def signProjector (b : Bool) : Operator H :=
  (2 : ℂ)⁻¹ • (1 + (if b then -1 else 1 : ℂ) • A.val)

/-- A sign projection selects exactly the matching eigenspace. -/
theorem signProjector_mul_of_eigen {X : Operator H} {c : Bool}
    (h : A.val * X = (if c then -1 else 1 : ℂ) • X) (b : Bool) :
    A.signProjector b * X = if b = c then X else 0 := by
  rw [signProjector, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, h, smul_smul]
  cases b <;> cases c <;> simp [← two_smul ℂ, inv_smul_smul₀]

/-- The two effects have ranges in the indicated eigenspaces. -/
theorem mul_signProjector (hA : A.val * A.val = 1) (b : Bool) :
    A.val * A.signProjector b = (if b then -1 else 1 : ℂ) • A.signProjector b := by
  cases b <;> simp [signProjector, mul_add, hA, add_comm]

/-- Orthogonal projections, including a possible zero projection. -/
theorem isStarProjection_signProjector (hA : A.val * A.val = 1)
    (b : Bool) : IsStarProjection (A.signProjector b) := by
  refine ⟨(A.signProjector_mul_of_eigen (A.mul_signProjector hA b) b).trans
    (ite_eq_left rfl), ?_⟩
  cases b <;> simp [signProjector, IsSelfAdjoint, A.prop.star_eq]

variable (hA : A.val * A.val = 1)

/-- The projective resolution of an involution by its two signs. -/
def signResolution (hA : A.val * A.val = 1) : OrthogonalResolution H Bool where
  op b := .of (ofHom (A.signProjector b))
  isStarProjection b := (isStarProjection_iff_hom _).mpr (A.isStarProjection_signProjector hA b)
  orthogonal := by
    intro b c h
    apply hom_ext
    exact (A.signProjector_mul_of_eigen (A.mul_signProjector hA b) c).trans (ite_eq_right h.symm)
  sum_proj := by
    apply hom_ext
    rw [hom_sum]
    change ∑ b, A.signProjector b = 1
    rw [Fintype.sum_bool, signProjector, signProjector, ← smul_add, add_add_add_comm]
    simp [← two_smul ℂ]

/-- Binary sign readout. -/
def signMeasurement (hA : A.val * A.val = 1) : POVM H Bool :=
  POVM.ofOrthogonalResolution (A.signResolution hA)

/-- Lüders update preserving coherence within each eigenspace. -/
def signInstrument (hA : A.val * A.val = 1) : Instrument H H Bool := (A.signMeasurement hA).luders

/-- The branch operation, including outcomes of probability zero. -/
theorem signInstrument_branch (b : Bool) :
    (A.signInstrument hA).branch b = Superoperator.conjugate (A.signProjector b) := by
  apply LinearMap.ext
  intro X
  rw [signInstrument, signMeasurement, POVM.luders_branch_ofOrthogonalResolution]
  change _ = A.signProjector b * X * (A.signProjector b).adjoint
  rw [show (A.signProjector b).adjoint = _ from
    (A.isStarProjection_signProjector hA b).isSelfAdjoint]
  rfl

/-- On a state supported in one eigenspace the matching branch returns the state
and the other branch vanishes. -/
theorem signInstrument_branch_of_eigen (ρ : Density H) {c : Bool}
    (h : A.val * ρ.op = (if c then -1 else 1 : ℂ) • ρ.op) (b : Bool) :
    (A.signInstrument hA).branch b ρ.op = if b = c then ρ.op else 0 := by
  have hl := A.signProjector_mul_of_eigen h b
  have hr := congrArg star hl
  rw [signInstrument_branch]
  change A.signProjector b * ρ.op * (A.signProjector b).adjoint = _
  rw [hl]
  split
  · rename_i he
    rw [ite_eq_left he] at hr
    rw [star_mul, ρ.positive.isSelfAdjoint.star_eq] at hr
    exact hr
  · exact zero_mul _

/-- Born probabilities in terms of the mixed-state expectation. -/
theorem probability_signMeasurement (ρ : Density H) (b : Bool) :
    (A.signMeasurement hA).probability ρ b =
      (1 + (if b then -1 else 1) * A.expectation ρ) / 2 := by
  change ρ.expectation (A.signProjector b) = _
  have he : A.signProjector b = (2 : ℝ)⁻¹ • (1 + (if b then -1 else 1 : ℝ) • A.val) := by
    cases b <;> simp [signProjector, ← Complex.coe_smul]
  rw [he, Density.expectation_smul, Density.expectation_add, Density.expectation_one,
    Density.expectation_smul, expectation]
  ring

/-- An anticommuting observable has zero mean on the +1 space of a stabilizer. -/
theorem expectation_eq_zero_of_anticommute (B : Observable H) (ρ : Density H)
    (hB : B.val * ρ.op = ρ.op) (h : A.val * B.val = -(B.val * A.val)) :
    A.expectation ρ = 0 := by
  have hr : ρ.op * B.val = ρ.op := by
    simpa only [star_mul, B.prop.star_eq, ρ.positive.isSelfAdjoint.star_eq] using congrArg star hB
  have hz : (A.val * ρ.op).trace = -(A.val * ρ.op).trace := by
    calc
      _ = (A.val * B.val * ρ.op).trace := by rw [mul_assoc, hB]
      _ = _ := by
        rw [h, neg_mul, mul_assoc, Operator.trace, map_neg, LinearMap.trace_mul_comm,
          mul_assoc, hr]
  change (A.val * ρ.op).trace.re = 0
  have he := congrArg Complex.re hz
  rw [Complex.neg_re] at he
  linarith

/-- An anticommuting sign check gives a fair bit on a stabilized state. -/
theorem probability_signMeasurement_of_anticommute (B : Observable H) (ρ : Density H)
    (hB : B.val * ρ.op = ρ.op) (h : A.val * B.val = -(B.val * A.val)) (b : Bool) :
    (A.signMeasurement hA).probability ρ b = 1 / 2 := by
  rw [probability_signMeasurement, A.expectation_eq_zero_of_anticommute B ρ hB h, mul_zero,
    add_zero]

/-- A commuting stabilizer still fixes each unnormalized output. -/
theorem stabilizes_signInstrument_branch (B : Observable H) (ρ : Density H)
    (hB : B.val * ρ.op = ρ.op) (h : Commute B.val A.val) (b : Bool) :
    B.val * (A.signInstrument hA).branch b ρ.op = (A.signInstrument hA).branch b ρ.op := by
  have hc : Commute B.val (A.signProjector b) :=
    ((Commute.one_right _).add_right (h.smul_right _)).smul_right _
  rw [signInstrument_branch]
  change B.val * (A.signProjector b * ρ.op * (A.signProjector b).adjoint) =
    A.signProjector b * ρ.op * (A.signProjector b).adjoint
  rw [← mul_assoc, ← mul_assoc, hc.eq, mul_assoc _ B.val, hB]

end Qudit.Observable
