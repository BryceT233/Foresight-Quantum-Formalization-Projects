/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

module

public import FQFP.QuantumProgram.Circuit.Dynamic

/-!
# Counting queries to unitary oracles

Gate labels designate calls before the oracle is interpreted. The compiled command
records the executed queries in the final classical store.
-/

@[expose] public section

open CategoryTheory Qudit

namespace QuantumProgram

variable {S : Qudit} {Store : Type*}

/-- Operands of native gates and calls to a black box on an ordered selection of wires. -/
def queryOperands {Gate : Type*} {n k : ℕ} (native : Gate → (w : ℕ) × (Fin w ↪ Fin n)) :
    Gate ⊕ (Fin k ↪ Fin n) → (w : ℕ) × (Fin w ↪ Fin n) :=
  Sum.elim native (fun r => ⟨k, r⟩)

/-- An oracle algorithm fixes its native gates, readouts, and control flow before the
black-box implementation is supplied. Right-hand gate labels are the query instructions. -/
structure OracleAlgorithm (Store Gate : Type*) (S : Qudit) {n : ℕ} (k : ℕ)
    (native : Gate → (w : ℕ) × (Fin w ↪ Fin n))
    (Measurement : {w : ℕ} → (Fin w ↪ Fin n) → ℕ → Type*) where
  /-- Interpretation of a native gate on its own operands. -/
  localGate (g : Gate) : UnitaryProgram (Qudit.tensorCopies S (native g).1)
  /-- Interpretation of the fixed readout alphabet. -/
  readout {w m : ℕ} (r : Fin w ↪ Fin n) : Measurement r m →
    RegisterReadout Store (fun _ => S) r m
  /-- The finite circuit with explicit query sites. -/
  circuit : DynamicCircuit Store Measurement (queryOperands (k := k) native)

namespace OracleAlgorithm

variable {Gate : Type*} {n k : ℕ} {native : Gate → (w : ℕ) × (Fin w ↪ Fin n)}
  {Measurement : {w : ℕ} → (Fin w ↪ Fin n) → ℕ → Type*}
  (a : OracleAlgorithm Store Gate S k native Measurement)

/-- Interpret a labeled gate after supplying the black box. -/
def interpretGate (oracle : UnitaryProgram (Qudit.tensorCopies S k))
    (g : Gate ⊕ (Fin k ↪ Fin n)) :
    UnitaryProgram (tensorMemory ((fun _ => S) ∘ (queryOperands native g).2)) :=
  Sum.rec a.localGate (fun _ => oracle) g

/-- Compile query counting with a certificate for the circuit's physical support. -/
noncomputable def compileRegister (oracle : UnitaryProgram (Qudit.tensorCopies S k)) :
    RegisterCommand (Store × ℕ) (fun _ : Fin n => S) :=
  a.circuit.compileRegisterWithCost (D := fun _ => S) (a.interpretGate oracle)
    a.readout (fun g => if g.isRight then 1 else 0) (fun _ _ => 0)

/-- Compile with a classical counter incremented on each executed query instruction. -/
noncomputable def compile (oracle : UnitaryProgram (Qudit.tensorCopies S k)) :
    Command (Store × ℕ) (Fin n) (Qudit.tensorCopies S n) :=
  (a.compileRegister oracle).command

/-- For a gate list the final counter increases by the number of query labels, for every
oracle interpretation and every effect on the output store and counter. -/
theorem wp_compile_ofList (oracle : UnitaryProgram (Qudit.tensorCopies S k))
    (gs : List (Gate ⊕ (Fin k ↪ Fin n))) (h : a.circuit = .ofList gs)
    (B : Assertion (Store × ℕ) (Qudit.tensorCopies S n)) (σ : Store) (r : ℕ) :
    wp (a.compile oracle) B (σ, r) =
      wp (a.circuit.compile (D := fun _ => S) (a.interpretGate oracle) a.readout)
        (fun τ => B (τ, r + gs.countP Sum.isRight)) σ := by
  have count : StraightLine.weightedCost (fun g => if Sum.isRight g then 1 else 0) gs =
      gs.countP Sum.isRight := by
    simp [StraightLine.weightedCost_indicator]
  change wp (a.circuit.compileWithCost (D := fun _ => S) (a.interpretGate oracle)
    a.readout (fun g => if g.isRight then 1 else 0) (fun _ _ => 0)) B (σ, r) = _
  rw [h, ← count]
  exact DynamicCircuit.wp_compileWithCost_ofList (D := fun _ => S) (a.interpretGate oracle)
      a.readout (fun g => if g.isRight then 1 else 0) (fun _ _ => 0) gs B σ r

end OracleAlgorithm

end QuantumProgram
