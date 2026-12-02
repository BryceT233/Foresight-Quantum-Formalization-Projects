/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Dynamic
public import FQFP.QuantumProgram.IsingChain.Circuit
public import FQFP.QuantumProgram.Register.TensorPower

/-!
# Ising instructions as dynamic circuits

The existing instruction lists supply both the native CNOT count and the ordered operands.
Compilation acts by the original Ising gates in ordered-memory coordinates.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit

namespace QuantumProgram.IsingChain

variable {e : ℕ} {Store : Type*}

/-- Read the native instruction list as a straight-line dynamic circuit. -/
def dynamicCircuit (gs : List (Gate e)) :
    DynamicCircuit Store (RegisterReadout Store (fun _ : Fin (e + 1) => Qubit)) Gate.operands :=
  .ofList gs

/-- The compiled list executes the original Ising instructions in ordered-memory coordinates. -/
theorem compile_dynamicCircuit (gs : List (Gate e)) :
    (dynamicCircuit (Store := Store) gs).compile Gate.localProgram (fun _ I => I) =
      .forList gs (fun g => .checkedGlobalUnitary (fun _ => g.operands.2) (fun _ _ =>
        .liftGate (tensorPowerMemoryEquiv Qubit e).toStarAlgHom g.program.denoteEnd)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change Command.seq _ _ = Command.seq _ _
    apply congrArg₂ Command.seq _ ih
    rw [DynamicCircuit.compile, Command.unitaryOnRegister, Command.unitaryOnEmbedding,
      Command.unitaryOn]
    congr 1
    funext σ hi
    exact UnitaryProgram.liftGate_eq_of_operator_eq _ _ _ _ g.orderedLift_localProgram

/-- Counting CNOTs through the circuit API agrees with the native count on every list. -/
theorem gateCountBound_dynamicCircuit (gs : List (Gate e)) :
    (dynamicCircuit (Store := Store) gs).gateCountBound Gate.isCNOT = cnotCount gs :=
  DynamicCircuit.gateCountBound_ofList gs _

/-- Compile an Ising list while counting its executed CNOTs in an extra store component. -/
noncomputable def compileWithCnotCount (gs : List (Gate e)) :
    Command (Store × ℕ) (Fin (e + 1)) (qubitMemory (e + 1)) :=
  (dynamicCircuit gs).compileWithCost Gate.localProgram (fun _ I => I)
    (fun g => if g.isCNOT then 1 else 0) (fun _ _ => 0)

/-- Every final observation can read the original Ising circuit's exact CNOT count. -/
theorem wp_compileWithCnotCount (gs : List (Gate e))
    (B : Assertion (Store × ℕ) (qubitMemory (e + 1))) (σ : Store) (cost : ℕ) :
    wp (compileWithCnotCount gs) B (σ, cost) =
      wp ((dynamicCircuit gs).compile Gate.localProgram (fun _ I => I))
        (fun τ => B (τ, cost + cnotCount gs)) σ := by
  have h : StraightLine.weightedCost (fun g : Gate e => if g.isCNOT then 1 else 0) gs =
      cnotCount gs := by
    simpa [cnotCount] using StraightLine.weightedCost_indicator Gate.isCNOT (1 : ℕ) gs
  rw [compileWithCnotCount, dynamicCircuit, DynamicCircuit.wp_compileWithCost_ofList, h]

/-- The Lie–Trotter circuit executes two CNOTs per edge and time step. -/
theorem gateCountBound_circuit (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t : ℝ) (r : ℕ) :
    (dynamicCircuit (Store := Store) (circuit h J t r)).gateCountBound Gate.isCNOT =
      2 * r * e := (gateCountBound_dynamicCircuit _).trans (cnotCount_circuit h J t r)

end QuantumProgram.IsingChain
