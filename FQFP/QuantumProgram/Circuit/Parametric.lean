/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Parametric.EulerWord
public import FQFP.QuantumProgram.Circuit.StraightLine
public import FQFP.QuantumProgram.Register.TensorPower
public import FQFP.CQM.Qudit.State.Pure.Qubit
public import FQFP.CQM.Qudit.Error.UnitaryEvolution

/-!
# Parameterized unitary circuits

Hadamard, phase and CNOT gates act on ordered qubit registers. A global phase occupies zero
wires and acts by a scalar on every amplitude. Real angles are semantic parameters.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit

namespace QuantumProgram.Parametric

variable {n k : ℕ}

/-- Combine ordinary real parameters directly and retain symbolic constants in mixed sums. -/
def PhaseAngle.fuse : PhaseAngle → PhaseAngle → PhaseAngle
  | .radians a, .radians b => .radians (a + b)
  | a, b => .sum a b

theorem PhaseAngle.value_fuse (a b : PhaseAngle) : (a.fuse b).value = a.value + b.value := by
  cases a <;> cases b <;> rfl

/-- Instructions retain their real angle and the order of their operand wires. -/
inductive Instruction (n : ℕ) where
  | h (wires : Fin 1 ↪ Fin n)
  | phaseGate (angle : PhaseAngle) (wires : Fin 1 ↪ Fin n)
  | cnot (wires : Fin 2 ↪ Fin n)
  | scalarGate (angle : PhaseAngle)

/-- A scalar phase with an ordinary real parameter. -/
@[match_pattern] def Instruction.globalPhase (a : ℝ) : Instruction n := .scalarGate (.radians a)

/-- The phase shift `diag(1, exp(i a))` with a real-valued angle. Use the symbolic angles
`.halfPi`, `.negHalfPi` or `.piMul q` to expose exact multiples of π to the optimizer. -/
def Instruction.phase (a : ℝ) (r : Fin 1 ↪ Fin n) : Instruction n := .phaseGate (.radians a) r

/-- Select CNOT gates for resource accounting. -/
def Instruction.isCnot : Instruction n → Bool
  | .cnot _ => true
  | _ => false

/-- Number of CNOTs in a straight-line circuit. -/
abbrev cnotCount (xs : List (Instruction n)) : ℕ := xs.countP Instruction.isCnot

/-- Ordered register selected by an instruction. -/
def Instruction.operands : Instruction n → (k : ℕ) × (Fin k ↪ Fin n)
  | .h r | .phaseGate _ r => ⟨1, r⟩
  | .cnot r => ⟨2, r⟩
  | .scalarGate _ => ⟨0, Function.Embedding.ofIsEmpty⟩

/-- Scalar unitary on the tensor unit for a zero-wire phase instruction. -/
noncomputable def globalPhase (θ : ℝ) : UnitaryProgram (qubitMemory 0) :=
  let F := StarAlgHom.ofId ℂ (Operator (qubitMemory 0))
  let z := Complex.exp (θ * Complex.I)
  have hz : star z * z = 1 := by simp [z, ← Complex.exp_conj, ← Complex.exp_add]
  .gateHom .whole (unitaryHom ⟨F z, Unitary.map_mem F
    (Unitary.mem_iff.mpr ⟨hz, (mul_comm ..).trans hz⟩)⟩)

/-- Interpret each primitive on its local qubit memory. -/
noncomputable def Instruction.localProgram : (g : Instruction n) →
    UnitaryProgram (qubitMemory g.operands.1)
  | .h _ => .gate (.left .whole) Qubit.H
  | .phaseGate θ _ => .gate (.left .whole) (Qubit.phaseShift θ.value)
  | .cnot _ => .liftGateHom (S := Qubit ⊗ Qubit)
      (firstPairOp Qubit 0) Qubit.CNOT
  | .scalarGate a => Parametric.globalPhase a.value

/-- Whole-memory action of a parameterized instruction. -/
noncomputable abbrev Instruction.program : Instruction n → UnitaryProgram (qubitMemory n) :=
  StraightLine.instruction (D := fun _ => Qubit) (operands := Instruction.operands)
    Instruction.localProgram

/-- Exact operator of a parameterized circuit in list execution order. -/
noncomputable abbrev denote (xs : List (Instruction n)) :=
  StraightLine.denote Instruction.program xs

/-- A global phase multiplies the identity on the entire register, including the empty one. -/
theorem toOperator_globalPhase (θ : ℝ) :
    (Instruction.globalPhase (n := n) θ).program.toOperator =
      Complex.exp (θ * Complex.I) • 1 := by
  change orderedLift (fun _ : Fin n => Qubit) (Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin n)
    (Complex.exp (θ * Complex.I) • (1 : Operator (qubitMemory 0))) = _
  rw [map_smul, map_one]

/-- A symbolic scalar multiplies every amplitude by its interpreted phase. -/
theorem toOperator_scalarGate (a : PhaseAngle) :
    (Instruction.scalarGate (n := n) a).program.toOperator =
      Complex.exp (a.value * Complex.I) • 1 := toOperator_globalPhase a.value

/-- Place the whole instruction on the image of an ordered subregister. -/
def Instruction.reindex (r : Fin k ↪ Fin n) : Instruction k → Instruction n
  | .h s => .h (s.trans r)
  | .phaseGate θ s => .phaseGate θ (s.trans r)
  | .cnot s => .cnot (s.trans r)
  | .scalarGate a => .scalarGate a

/-- Reindexing an instruction lifts its operator along the same ordered register. -/
theorem Instruction.toOperator_reindex (r : Fin k ↪ Fin n) (g : Instruction k) :
    (g.reindex r).program.toOperator = orderedLift (fun _ => Qubit) r g.program.toOperator := by
  cases g with
  | scalarGate a => simp only [reindex, toOperator_scalarGate, map_smul, map_one]
  | h s | phaseGate _ s | cnot s => exact orderedLift_trans (fun _ => Qubit) r s _

/-- Replace a local circuit on any ordered wires, leaving its surrounding gates in place. -/
theorem denote_replace_reindex (r : Fin k ↪ Fin n) {xs ys : List (Instruction k)}
    (h : denote xs = denote ys) (pre post : List (Instruction n)) :
    denote (pre ++ xs.map (Instruction.reindex r) ++ post) =
      denote (pre ++ ys.map (Instruction.reindex r) ++ post) :=
  StraightLine.denote_replace_onRegister (D := fun _ => Qubit) r Instruction.program
    Instruction.program _ (Instruction.toOperator_reindex r) h pre post

/-- Multiplication on one wire adds the angles in circuit execution order. -/
theorem phaseGate_mul (a b : PhaseAngle) (r : Fin 1 ↪ Fin n) :
    (Instruction.phaseGate b r).program.toOperator *
      (Instruction.phaseGate a r).program.toOperator =
      (Instruction.phaseGate (a.fuse b) r).program.toOperator := by
  let F := StraightLine.singleSiteLift (fun _ => Qubit) r
  change F (Qubit.phaseShift b.value) * F (Qubit.phaseShift a.value) =
    F (Qubit.phaseShift (a.fuse b).value)
  rw [← map_mul, Qubit.phaseShift_mul, add_comm b.value a.value, PhaseAngle.value_fuse]

/-- Fusing exact phase expressions preserves the single-wire action. -/
theorem denote_phaseGate_pair (r : Fin 1 ↪ Fin n) (a b : PhaseAngle) :
    denote [.phaseGate a r, .phaseGate b r] = denote [.phaseGate (a.fuse b) r] := by
  simpa only [StraightLine.denote_pair, StraightLine.denote_singleton] using phaseGate_mul a b r

/-- Fuse two rotations of the same ordered wire, in execution order. -/
theorem denote_phase_pair (r : Fin 1 ↪ Fin n) (a b : ℝ) :
    denote [.phase a r, .phase b r] = denote [.phase (a + b) r] :=
  denote_phaseGate_pair r (.radians a) (.radians b)

/-- The residue modulo one turn of an angle built entirely from signed quarter turns. -/
def PhaseAngle.quarterTurns? : PhaseAngle → Option (Fin 4)
  | .radians _ | .piMul _ | .euler _ _ => none
  | .halfPi => some 1
  | .negHalfPi => some 3
  | .sum a b => return (← a.quarterTurns?) + (← b.quarterTurns?)

private theorem s_pow_four : Qudit.Qubit.S ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two, pow_two, Qudit.Qubit.S_mul_self,
    Qudit.Qubit.pauliZ_mul_self]

/-- A recognized phase acts by the corresponding power of the quarter-turn gate. -/
theorem PhaseAngle.phaseShift_of_quarterTurns {a : PhaseAngle} {k : Fin 4}
    (h : a.quarterTurns? = some k) :
    Qudit.Qubit.phaseShift a.value = Qudit.Qubit.S ^ k.val := by
  cases a with
  | radians | piMul | euler => contradiction
  | halfPi =>
    obtain rfl := Option.some.inj h
    exact (pow_one _).symm
  | negHalfPi =>
    obtain rfl := Option.some.inj h
    apply left_inv_eq_right_inv (a := Qudit.Qubit.S)
    · rw [Qudit.Qubit.S, Qudit.Qubit.phaseShift_mul]
      simp [PhaseAngle.value, neg_div]
    · exact (pow_succ' Qudit.Qubit.S 3).symm.trans s_pow_four
  | sum a b =>
    obtain ⟨i, hi, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj hk
    rw [PhaseAngle.value, ← Qudit.Qubit.phaseShift_mul, phaseShift_of_quarterTurns hi,
      phaseShift_of_quarterTurns hj, ← pow_add]
    exact pow_eq_pow_mod _ s_pow_four
termination_by structural a

end QuantumProgram.Parametric
