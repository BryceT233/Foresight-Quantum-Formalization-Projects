/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.IsingChain.Evolution
public import FQFP.QuantumProgram.Circuit.Structured

/-!
# Structured circuits of Ising layers

Atoms retain the layer and its signed duration. Interpretation supplies the chain coefficients;
resource queries need only the number of edges. Native gate lists are produced solely by `emit`.
Counts include zero-angle rotations, matching the native gate alphabet.
-/

@[expose] public section

open Qudit NormedSpace

namespace QuantumProgram.IsingChain

noncomputable section

variable {e : ℕ}

/-- The two commuting-term layers of the transverse-field Hamiltonian. -/
inductive Layer where
  /-- All single-site X fields. -/
  | field
  /-- All nearest-neighbor ZZ interactions. -/
  | interaction
  deriving DecidableEq

/-- The complementary layer in a two-layer splitting. -/
def Layer.other : Layer → Layer
  | .field => .interaction
  | .interaction => .field

/-- Native instructions for a layer of the specified duration. -/
def Layer.gates (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) : ℝ → List (Gate e) :=
  match L with
  | .field => fieldGates h
  | .interaction => interactionGates J

/-- The signed Hamiltonian of one layer. -/
def Layer.hamiltonian (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) :
    Operator (tensorCopies Qubit (e + 1)) :=
  match L with
  | .field => fieldHamiltonian h
  | .interaction => interactionHamiltonian J

/-- Exact exponential evolution under a single layer. -/
def Layer.evolution (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (s : ℝ) :
    Operator (tensorCopies Qubit (e + 1)) :=
  exp (((-Complex.I) * (s : ℂ)) • L.hamiltonian h J)

/-- The gate interpretation realizes the exponential for either layer. -/
theorem Layer.toOperator_gates (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (s : ℝ) :
    (program (L.gates h J s)).toOperator = L.evolution h J s := by
  cases L
  · exact toOperator_fieldGates ..
  · exact toOperator_interactionGates ..

/-- Native CNOTs in one layer on a chain with the specified number of edges. -/
def Layer.cnotCount (e : ℕ) : Layer → ℕ
  | .field => 0
  | .interaction => 2 * e

/-- Native single-qubit rotations in one layer. -/
def Layer.rotationCount (e : ℕ) : Layer → ℕ
  | .field => e + 1
  | .interaction => e

/-- Total number of native instructions in one layer. -/
def Layer.gateCount (e : ℕ) (L : Layer) : ℕ := L.cnotCount e + L.rotationCount e

/-- The layer's CNOT price agrees with its native implementation. -/
theorem Layer.cnotCount_gates (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (s : ℝ) :
    IsingChain.cnotCount (L.gates h J s) = L.cnotCount e := by
  cases L
  · exact cnotCount_fieldGates h s
  · exact cnotCount_interactionGates J s

/-- The layer's total price agrees with its native implementation. -/
theorem Layer.length_gates (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (s : ℝ) :
    (L.gates h J s).length = L.gateCount e := by
  cases L <;> simp [Layer.gates, fieldGates, interactionGates, edgeGates,
    List.length_flatten, List.map_ofFn, List.sum_ofFn, Layer.gateCount,
    Layer.cnotCount, Layer.rotationCount]
  lia

/-- A structured circuit whose atoms specify an Ising layer and its duration. -/
abbrev LayerCircuit := StructuredCircuit (Layer × ℝ)

namespace LayerCircuit

/-- Interpret layers and repetitions directly as operators. -/
def toOperator (c : LayerCircuit) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) :
    Operator (tensorCopies Qubit (e + 1)) := c.denote (fun g => g.1.evolution h J g.2)

/-- Materialize all native instructions, including repetitions, when a list is required. -/
def emit (c : LayerCircuit) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) : List (Gate e) :=
  c.expand (fun g => g.1.gates h J g.2)

/-- Count CNOTs from the structure, independently of coefficients and durations. -/
def cnotCount (e : ℕ) (c : LayerCircuit) : ℕ := c.weightedCost (fun g => g.1.cnotCount e)

/-- Count rotations from the structure, including zero-angle rotations. -/
def rotationCount (e : ℕ) (c : LayerCircuit) : ℕ :=
  c.weightedCost (fun g => g.1.rotationCount e)

/-- Count all native instructions without expanding the circuit. -/
def gateCount (e : ℕ) (c : LayerCircuit) : ℕ := c.weightedCost (fun g => g.1.gateCount e)

/-- Native emission preserves the structured operator semantics. -/
theorem toOperator_emit (c : LayerCircuit) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) :
    (program (c.emit h J)).toOperator = c.toOperator h J := by
  change StraightLine.denote Gate.program (c.emit h J) = _
  rw [StraightLine.denote, StraightLine.program, UnitaryProgram.toOperator_sequence,
    ← List.map_reverse, List.map_map]
  rw [emit, StructuredCircuit.denote_expand]
  apply congrArg (fun act => c.denote act)
  funext g
  simpa only [program, UnitaryProgram.toOperator_sequence, ← List.map_reverse, List.map_map]
    using Layer.toOperator_gates g.1 h J g.2

/-- Native emission preserves the structured CNOT count. -/
theorem cnotCount_emit (c : LayerCircuit) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) :
    IsingChain.cnotCount (c.emit h J) = c.cnotCount e := by
  have hcost := c.weightedCost_expand (fun g : Gate e => if g.isCNOT then (1 : ℕ) else 0)
    (fun g => g.1.gates h J g.2)
  simp only [StraightLine.weightedCost_indicator, smul_eq_mul, mul_one] at hcost
  change IsingChain.cnotCount (c.emit h J) =
    c.weightedCost (fun g => IsingChain.cnotCount (g.1.gates h J g.2)) at hcost
  simpa only [Layer.cnotCount_gates, cnotCount] using hcost

/-- Native emission preserves the total instruction count. -/
theorem length_emit (c : LayerCircuit) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) :
    (c.emit h J).length = c.gateCount e := by
  have hcost := c.weightedCost_expand (fun _ : Gate e => (1 : ℕ))
    (fun g => g.1.gates h J g.2)
  simpa only [StraightLine.weightedCost, List.map_const', List.sum_replicate,
    smul_eq_mul, mul_one, Layer.length_gates, emit, gateCount] using hcost

/-- Every native instruction is either a CNOT or a single-qubit rotation. -/
theorem gateCount_eq (e : ℕ) (c : LayerCircuit) :
    c.gateCount e = c.cnotCount e + c.rotationCount e :=
  c.weightedCost_add (fun (g : Layer × ℝ) => g.1.cnotCount e)
    (fun (g : Layer × ℝ) => g.1.rotationCount e)

end LayerCircuit

/-- Count all native single-qubit rotations in the same list as the CNOTs. -/
def rotationCount (gs : List (Gate e)) : ℕ := gs.length - cnotCount gs

/-- Native emission preserves the structured rotation count. -/
theorem LayerCircuit.rotationCount_emit (c : LayerCircuit) (h : Fin (e + 1) → ℝ)
    (J : Fin e → ℝ) : IsingChain.rotationCount (c.emit h J) = c.rotationCount e := by
  rw [IsingChain.rotationCount, c.length_emit, c.cnotCount_emit, c.gateCount_eq,
    Nat.add_sub_cancel_left]

end

end QuantumProgram.IsingChain

