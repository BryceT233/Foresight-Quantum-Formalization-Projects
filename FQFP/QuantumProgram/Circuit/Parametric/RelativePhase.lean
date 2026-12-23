/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Parametric.PhaseError
public import FQFP.QuantumProgram.Circuit.Parametric.MultiControl
public import FQFP.CQM.Qudit.Error.Readout
public import FQFP.CQM.Qudit.Error.Fidelity

/-! # Coherence witnesses for relative phase error

A pair of unit vectors tests a channel on a rank-one operator. A repeated
single-wire phase shift preserves both basis populations, yet its diamond
error grows linearly at small total angle. Compare the scalar phase circuit.
-/

public section

open Qudit Complex

/-- A rank-one test for the diamond distance of two unitary programs. -/
theorem QuantumProgram.UnitaryProgram.coherence_le_diamond {H : Qudit}
    (p q : QuantumProgram.UnitaryProgram H) (v w : UnitState H) :
    LinearMap.traceNorm (Operator.outer (p.toOperator v.val) (p.toOperator w.val) -
      Operator.outer (q.toOperator v.val) (q.toOperator w.val)) ≤
      (p.toChannel.toSuperoperator - q.toChannel.toSuperoperator).diamondNorm := by
  let X := Operator.outer v.val w.val
  let ρ := Density.pure v
  let Φ := p.toChannel.toSuperoperator - q.toChannel.toSuperoperator
  have ht : LinearMap.traceNorm (Operator.tensor X ρ.op) = 1 := by
    rw [Operator.traceNorm_tensor, ρ.traceNorm_op, Operator.traceNorm_outer,
      v.norm_eq_one, w.norm_eq_one, mul_one, mul_one]
  have h : LinearMap.traceNorm (Φ X) ≤ Φ.diamondNorm := by
    simpa only [Superoperator.amplify, Superoperator.tensor_apply, LinearMap.id_apply,
      Operator.traceNorm_tensor, ρ.traceNorm_op, mul_one] using
      Φ.traceNorm_amplify_le_diamondNorm _ ht.le
  have he (u : QuantumProgram.UnitaryProgram H) : u.toChannel.toSuperoperator X =
      Operator.outer (u.toOperator v.val) (u.toOperator w.val) :=
    Operator.comp_outer_comp_adjoint _ _ _
  simpa only [Φ, LinearMap.sub_apply, he] using h

namespace QuantumProgram.Parametric

variable {n : ℕ} (r : Fin 1 ↪ Fin n) (k : ℕ) (δ : ℝ)

/-- The relative phase accumulates on the selected wire, with all spectators idle. -/
theorem denote_replicate_phase :
    denote (List.replicate k (.phase δ r)) = (Instruction.phase (k * δ) r).program.toOperator := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, List.replicate_zero, ← denote_phase_zero r]
    exact StraightLine.denote_singleton ..
  | succ k ih =>
    rw [List.replicate_succ, denote, StraightLine.denote_cons]
    unfold denote at ih
    rw [ih, Nat.cast_succ, add_mul, one_mul, add_comm _ δ]
    exact phaseGate_mul (.radians δ) (.radians (k * δ)) r

/-- An operator upper bound and a matching channel lower bound from the
off-diagonal matrix unit between the all-one and all-zero words. -/
theorem replicate_phase_bounds :
    let xs := List.replicate k (.phase δ r)
    let p := StraightLine.program Instruction.program xs
    let q := StraightLine.program Instruction.program ([] : List (Instruction n))
    let d := ‖exp (I * ↑((k : ℝ) * δ)) - 1‖
    ‖denote xs - denote []‖ ≤ d ∧
      (p.toChannel.toSuperoperator - q.toChannel.toSuperoperator).diamondNorm ∈
        Set.Icc d (2 * d) := by
  intro xs p q d
  let B := registerBasis (ZBasis 2) n
  let z := exp (I * ↑((k : ℝ) * δ))
  have e (x : Fin n → Fin 2) :
      p.toOperator (B x) = (if x (r 0) = 0 then 1 else z) • B x := by
    change denote (List.replicate k (.phase δ r)) _ = _
    rw [denote_replicate_phase, Instruction.phase, phaseGate_apply_registerBasis]
    simp [B, PhaseAngle.value, z, mul_comm I]
  have hu : ‖p.toOperator - q.toOperator‖ ≤ d := by
    change ‖p.toOperator - (1 : Operator (qubitMemory n))‖ ≤ d
    rw [← Operator.norm_toContinuousLinearMap]
    apply LinearMap.opNorm_le_of_diagonal B _
      (fun x => (if x (r 0) = 0 then 1 else z) - 1) (norm_nonneg _)
    · intro x
      rw [LinearMap.sub_apply, e, sub_smul, one_smul, one_apply_eq_self]
    · intro x
      split
      · simp
      · exact le_rfl
  refine ⟨hu, ?_, (QuantumChannel.diamondNorm_ofUnitary_sub_le p.unitaryOperator
    q.unitaryOperator).trans (mul_le_mul_of_nonneg_left hu zero_le_two)⟩
  let v := UnitState.ofBasis B (fun _ => 1)
  let w := UnitState.ofBasis B (fun _ => 0)
  have hv : p.toOperator v.val = z • v.val := by
    simpa only [v, UnitState.ofBasis, one_ne_zero, ite_false] using e (fun _ => 1)
  have hw : p.toOperator w.val = w.val := by
    simpa only [w, UnitState.ofBasis, ite_true, one_smul] using e (fun _ => 0)
  have h := p.coherence_le_diamond q v w
  rw [hv, hw, show q.toOperator = 1 from rfl, one_apply_eq_self, one_apply_eq_self,
    Operator.outer_smul_left, ← show ∀ A : Operator (qubitMemory n), (z - 1) • A = z • A - A from
      fun A => by rw [sub_smul, one_smul], LinearMap.traceNorm_smul,
    Operator.traceNorm_outer, v.norm_eq_one, w.norm_eq_one, mul_one, mul_one] at h
  exact h

/-- Even allowing a global phase, every budget below the linear lower bound
fails for the channel. The upper bound uses the same list and time range. -/
theorem replicate_phase_diamond_mem_Icc (hd : 0 ≤ δ) (ht : k * δ ≤ Real.pi) :
    let p := StraightLine.program Instruction.program (List.replicate k (.phase δ r))
    let q := StraightLine.program Instruction.program ([] : List (Instruction n))
    (p.toChannel.toSuperoperator - q.toChannel.toSuperoperator).diamondNorm ∈
      Set.Icc (2 / Real.pi * (k * δ)) (2 * (k * δ)) := by
  have h := replicate_globalPhase_error_mem_Icc n k δ hd ht
  rw [replicate_globalPhase_error] at h
  have h' := (replicate_phase_bounds r k δ).2
  exact ⟨h.1.trans h'.1, h'.2.trans (mul_le_mul_of_nonneg_left h.2 zero_le_two)⟩

/-- No uniform sublinear accumulation factor works on all positive angles.
Choosing a half-turn in total already violates any factor below `2 k / π`. -/
theorem not_uniform_phase_budget (hk : 0 < k) {C : ℝ} (hc : C < 2 / Real.pi * k) :
    ¬ ∀ θ : ℝ, 0 < θ →
      let p := StraightLine.program Instruction.program (List.replicate k (.phase θ r))
      let q := StraightLine.program Instruction.program ([] : List (Instruction n))
      (p.toChannel.toSuperoperator - q.toChannel.toSuperoperator).diamondNorm ≤ C * θ := by
  intro h
  let θ := Real.pi / k
  have hp : 0 < θ := by unfold θ; positivity
  have he : k * θ = Real.pi := mul_div_cancel₀ _ (by positivity)
  have hl := (replicate_phase_diamond_mem_Icc r k θ hp.le he.le).1
  rw [← mul_assoc] at hl
  exact (mul_lt_mul_of_pos_right hc hp).not_ge (hl.trans (h θ hp))

end QuantumProgram.Parametric
