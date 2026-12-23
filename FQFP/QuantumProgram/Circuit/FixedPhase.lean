/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.RandomUnitary
public import FQFP.QuantumProgram.Circuit.Reachability
public import Mathlib.NumberTheory.Real.Irrational
import FQFP.CQM.Qudit.Channel.Process.Dual
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Universality with one fixed phase

Nielsen and Chuang, Exercises 4.42–4.43. Nonnegative powers suffice. We approximate
the phase shifts of the parameterized compiler and absorb its scalar gates into
a single phase. No synthesis rate follows from density.
-/

@[expose] public noncomputable section

open Qudit

namespace QuantumProgram.FixedPhase

open StraightLine

variable {n : ℕ}

/-- The finite gate alphabet on a fixed register, with ordered operands for CNOT. -/
abbrev Gate (n : ℕ) := (Fin 1 ↪ Fin n) ⊕ (Fin 2 ↪ Fin n) ⊕ (Fin 1 ↪ Fin n)

/-- Hadamard, CNOT and a phase of fixed angle on any admissible wires. -/
def act (θ : ℝ) : Gate n → UnitaryProgram (qubitMemory n)
  | .inl r => (Parametric.Instruction.h r).program
  | .inr (.inl r) => (Parametric.Instruction.cnot r).program
  | .inr (.inr r) => (Parametric.Instruction.phase θ r).program

/-- A phase shift differs from identity by a scalar multiple of a fixed projection. -/
theorem phase_eq (a : ℝ) :
    (Qubit.phaseShift a).asHom.hom = 1 + (Complex.exp (a * Complex.I) - 1) •
      Operator.outer (ZBasis 2 1) (ZBasis 2 1) := by
  apply (ZBasis 2).toBasis.ext
  intro i
  simp only [OrthonormalBasis.coe_toBasis, Qubit.phaseShift_basis, LinearMap.add_apply,
    LinearMap.smul_apply, Operator.outer_apply, OrthonormalBasis.inner_eq_ite]
  fin_cases i <;> simp [sub_smul]

/-- On the full register only the sector with the selected bit set acquires a phase. -/
private theorem toOperator_phase (r : Fin 1 ↪ Fin n) (a : ℝ) :
    (Parametric.Instruction.phase a r).program.toOperator =
      1 + (Complex.exp (a * Complex.I) - 1) •
        (Register.site (fun _ => Qubit) (r 0)).liftOperator
          (Operator.outer (ZBasis 2 1) (ZBasis 2 1)) := by
  have h : (Parametric.Instruction.phase a r).program.toOperator =
      (Register.site (fun _ => Qubit) (r 0)).liftOperator (Qubit.phaseShift a).asHom.hom :=
    orderedLift_site (fun _ => Qubit) r 0 _
  rw [h, phase_eq, map_add, map_one, map_smul]

/-- A forward word of length `k` realizes exactly the phase at angle `k * θ`. -/
theorem denote_replicate_phase (θ : ℝ) (r : Fin 1 ↪ Fin n) (k : ℕ) :
    denote (act θ) (List.replicate k (.inr (.inr r))) =
      (Parametric.Instruction.phase (k * θ) r).program.toOperator := by
  induction k with
  | zero =>
    rw [List.replicate_zero, denote_nil, Nat.cast_zero, zero_mul, toOperator_phase]
    simp
  | succ k ih =>
    rw [List.replicate_succ, denote_cons, ih, Nat.cast_succ, add_mul, one_mul, add_comm _ θ]
    exact Parametric.phaseGate_mul (.radians θ) (.radians (k * θ)) r

/-- Chord distance bounds the error of the repeated phase on the entire register. -/
theorem norm_denote_replicate_phase_sub_le (θ : ℝ) (r : Fin 1 ↪ Fin n) (k : ℕ) (a : ℝ) :
    ‖denote (act θ) (List.replicate k (.inr (.inr r))) -
      (Parametric.Instruction.phase a r).program.toOperator‖ ≤
      ‖Complex.exp (↑((k : ℝ) * θ) * Complex.I) - Complex.exp (a * Complex.I)‖ := by
  rw [denote_replicate_phase, toOperator_phase, toOperator_phase, add_sub_add_left_eq_sub,
    ← sub_smul, sub_sub_sub_cancel_right, norm_smul]
  refine mul_le_of_le_one_right (norm_nonneg _) ((NonUnitalStarAlgHom.norm_apply_le _ _).trans ?_)
  change ‖InnerProductSpace.rankOne ℂ (ZBasis 2 1) (ZBasis 2 1)‖ ≤ 1
  simp

/-- Every requested local phase is a limit of nonnegative powers on the same wire. -/
theorem phase_mem_closure {θ : ℝ} (hθ : Irrational (θ / (2 * Real.pi)))
    (r : Fin 1 ↪ Fin n) (a : ℝ) :
    (Parametric.Instruction.phase a r).program.toOperator ∈
      (reachable (act θ)).topologicalClosure := by
  let T := 2 * Real.pi
  let : Fact (0 < T) := ⟨by unfold T; positivity⟩
  let F : AddCircle T → ℂ := fun x => AddCircle.toCircle x
  have hc : Continuous F := continuous_subtypeVal.comp AddCircle.continuous_toCircle
  have he (x : ℝ) : F x = Complex.exp (x * Complex.I) := by
    simp only [F, AddCircle.toCircle_apply_mk, show 2 * Real.pi / T = 1 from
      div_self (by positivity), one_mul, Circle.coe_exp]
  have hd : DenseRange (fun k : ℕ => k • (θ : AddCircle T)) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr hθ)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := hd.mem_nhds (hc.continuousAt (x := (a : AddCircle T))
    (Metric.ball_mem_nhds _ hε))
  change dist (F (k • (θ : AddCircle T))) (F a) < ε at hk
  rw [← AddCircle.coe_nsmul, he, he, nsmul_eq_mul, dist_eq_norm] at hk
  refine ⟨_, ⟨List.replicate k (.inr (.inr r)), rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact (norm_denote_replicate_phase_sub_le θ r k a).trans_lt hk

/-- The finite alphabet is approximately universal up to one phase on the entire register. -/
theorem universal (n : ℕ) {θ : ℝ} (hθ : Irrational (θ / (2 * Real.pi))) :
    ApproximatelyUniversal (projective (act (n := n) θ)) := by
  apply ApproximatelyUniversal.of_generators _ (parametric_universal n)
  intro g
  have incl := Submonoid.topologicalClosure_mono (reachable_le_projective (act (n := n) θ))
  cases g with
  | h r => exact incl ((reachable _).le_topologicalClosure (mem_reachable (act θ) (.inl r)))
  | cnot r =>
    exact incl ((reachable _).le_topologicalClosure (mem_reachable (act θ) (.inr (.inl r))))
  | phaseGate a r => exact incl (phase_mem_closure hθ r a.value)
  | scalarGate a =>
    exact (projective _).le_topologicalClosure
      ⟨[], _, Complex.norm_exp_ofReal_mul_I a.value, Parametric.toOperator_scalarGate a⟩

/-- A finite word approximates the target channel, including on entangled inputs. -/
theorem exists_word {θ : ℝ} (hθ : Irrational (θ / (2 * Real.pi)))
    (U : unitary (Operator (qubitMemory n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ xs : List (Gate n), ((program (act θ) xs).toChannel.toSuperoperator -
      (QuantumChannel.ofUnitary U).toSuperoperator).diamondNorm / 2 ≤ ε := by
  obtain ⟨_, ⟨xs, z, hz, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp (universal n hθ U) ε hε
  rw [dist_comm, dist_eq_norm] at hx
  have hu : z ∈ unitary ℂ := by
    simp [Unitary.mem_iff, Complex.mul_conj', Complex.conj_mul', hz]
  let V : unitary (Operator (qubitMemory n)) :=
    ⟨z • denote (act θ) xs, Unitary.smul_mem_of_mem hu
      (program (act θ) xs).unitaryOperator.property⟩
  have he : QuantumChannel.ofUnitary V = (program (act θ) xs).toChannel := by
    apply QuantumChannel.ext
    exact Superoperator.conjugate_smul_of_norm_eq_one _ z hz
  refine ⟨xs, ?_⟩
  rw [← he, div_le_iff₀ zero_lt_two, mul_comm ε]
  exact (QuantumChannel.diamondNorm_ofUnitary_sub_le V U).trans
    (mul_le_mul_of_nonneg_left hx.le zero_le_two)

end QuantumProgram.FixedPhase
