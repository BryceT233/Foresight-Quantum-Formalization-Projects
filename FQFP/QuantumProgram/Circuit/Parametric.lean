/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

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

/-- Exact phase syntax. Quarter turns can be recognized without deciding equality on reals. -/
inductive PhaseAngle where
  | radians (a : ℝ)
  | halfPi
  | negHalfPi
  | sum (a b : PhaseAngle)

/-- Interpret an exact phase expression in radians. -/
noncomputable def PhaseAngle.value : PhaseAngle → ℝ
  | .radians a => a
  | .halfPi => Real.pi / 2
  | .negHalfPi => -Real.pi / 2
  | .sum a b => a.value + b.value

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
  | globalPhase (angle : ℝ)

/-- Phase gate at a real angle. Literal quarter turns retain their exact syntax.
The optional certificate also permits a caller to supply a proved angle identity. -/
@[macro_inline] def Instruction.phase (a : ℝ) (r : Fin 1 ↪ Fin n)
    (angle : { p : PhaseAngle // p.value = a } := by
      first
      | exact ⟨.halfPi, by change Real.pi / 2 = _; with_reducible rfl⟩
      | exact ⟨.negHalfPi, by change -Real.pi / 2 = _; with_reducible rfl⟩
      | exact ⟨.negHalfPi, by change -Real.pi / 2 = _; with_reducible exact neg_div ..⟩
      | exact ⟨.radians _, rfl⟩) :
    Instruction n := .phaseGate angle.val r

/-- Ordered register selected by an instruction. -/
def Instruction.operands : Instruction n → (k : ℕ) × (Fin k ↪ Fin n)
  | .h r | .phaseGate _ r => ⟨1, r⟩
  | .cnot r => ⟨2, r⟩
  | .globalPhase _ => ⟨0, Function.Embedding.ofIsEmpty⟩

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
      (tensorPowerMemoryEquiv Qubit 1).toStarAlgHom Qubit.CNOT
  | .globalPhase θ => Parametric.globalPhase θ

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

/-- Place the whole instruction on the image of an ordered subregister. -/
def Instruction.reindex (r : Fin k ↪ Fin n) : Instruction k → Instruction n
  | .h s => .h (s.trans r)
  | .phaseGate θ s => .phaseGate θ (s.trans r)
  | .cnot s => .cnot (s.trans r)
  | .globalPhase θ => .globalPhase θ

/-- Reindexing an instruction lifts its operator along the same ordered register. -/
theorem Instruction.toOperator_reindex (r : Fin k ↪ Fin n) (g : Instruction k) :
    (g.reindex r).program.toOperator = orderedLift (fun _ => Qubit) r g.program.toOperator := by
  cases g with
  | globalPhase θ => simp only [reindex, toOperator_globalPhase, map_smul, map_one]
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
  simpa only [denote, StraightLine.denote_cons, StraightLine.denote_nil, one_mul]
    using phaseGate_mul a b r

/-- Fuse two rotations of the same ordered wire, in execution order. -/
theorem denote_phase_pair (r : Fin 1 ↪ Fin n) (a b : ℝ) :
    denote [.phase a r, .phase b r] = denote [.phase (a + b) r] :=
  denote_phaseGate_pair r (.radians a) (.radians b)

/-- Compile a parameterized gate list while threading any classical store. -/
noncomputable def compile {Store : Type*} (xs : List (Instruction n)) :
    Command Store (Fin n) (qubitMemory n) :=
  (DynamicCircuit.ofList (Measurement := RegisterReadout Store (fun _ => Qubit))
    (operands := Instruction.operands) xs).compile Instruction.localProgram (fun _ I => I)

/-- Exact parameterized rewrites preserve compiled terminal outputs at every input. -/
theorem outputKernel_compile_eq_of_denote_eq {Store : Type*} [DecidableEq Store]
    {xs ys : List (Instruction n)} (h : denote xs = denote ys) :
    (compile (Store := Store) xs).outputKernel = (compile (Store := Store) ys).outputKernel :=
  StraightLine.outputKernel_compile_eq_of_denote_eq (D := fun _ => Qubit)
    (operands := Instruction.operands) Instruction.localProgram (fun _ I => I) h

/-- Removing a global phase gate anywhere in the list preserves the compiled output kernel. -/
theorem outputKernel_compile_remove_globalPhase {Store : Type*} [DecidableEq Store]
    (θ : ℝ) (pre post : List (Instruction n)) :
    (compile (Store := Store) (pre ++ [.globalPhase θ] ++ post)).outputKernel =
      (compile (Store := Store) (pre ++ post)).outputKernel := by
  refine StraightLine.outputKernel_compile_eq_of_denote_eq_smul (D := fun _ => Qubit)
    (operands := Instruction.operands) Instruction.localProgram (fun _ I => I)
    (Complex.norm_exp_ofReal_mul_I θ) ?_
  change denote (pre ++ [.globalPhase θ] ++ post) = _ • denote (pre ++ post)
  simp only [denote, StraightLine.denote_append, StraightLine.denote_cons,
    StraightLine.denote_nil, one_mul, toOperator_globalPhase, smul_mul_assoc, mul_smul_comm]

end QuantumProgram.Parametric
