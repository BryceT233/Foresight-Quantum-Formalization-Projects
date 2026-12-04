/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.IsingChain.LayerCircuit

/-!
# Fused Strang circuits for the open Ising chain

The choice of outer layer determines which half steps fuse between slices. `strangPlan` retains
the repeated block, so its semantics and resource formulas do not materialize native instructions.
The list interface agrees with explicit emission. Counts include zero-angle rotations.
-/

@[expose] public section

open Qudit NormedSpace

namespace QuantumProgram.IsingChain

noncomputable section

variable {e : ℕ}

private theorem evolution_half_mul (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (s : ℝ) :
    L.evolution h J (s / 2) * L.evolution h J (s / 2) = L.evolution h J s := by
  let : NormedAlgebra ℚ (Operator (tensorCopies Qubit (e + 1))) := .restrictScalars ℚ ℂ _
  unfold Layer.evolution
  rw [← exp_add_of_commute (Commute.refl _), ← add_smul]
  congr 2
  push_cast
  ring

/-- A symmetric step with the named layer in the two outer half steps. -/
def strangStep (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (s : ℝ) :
    Operator (tensorCopies Qubit (e + 1)) :=
  L.evolution h J (s / 2) * L.other.evolution h J s * L.evolution h J (s / 2)

/-- Fused Strang syntax with a single repeated block, independent of the chain width.
Zero steps execute nothing; a positive count retains both endpoint half layers. -/
def strangPlan (L : Layer) (t : ℝ) : ℕ → LayerCircuit
  | 0 => .skip
  | k + 1 =>
    let s := t / (k + 1 : ℕ)
    let half := StructuredCircuit.gate (L, s / 2)
    let inner := StructuredCircuit.gate (L.other, s)
    ((half.seq (.repeat k (inner.seq (.gate (L, s))))).seq inner).seq half

/-- Positive Strang plans have constant syntax size, independent of the repetition count. -/
theorem nodeCount_strangPlan (L : Layer) (t : ℝ) {r : ℕ} (hr : 0 < r) :
    (strangPlan L t r).nodeCount = 10 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rfl

/-- Explicit native-list compatibility interface for the structured fused plan. -/
def strangCircuit (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t : ℝ) (r : ℕ) :
    List (Gate e) := (strangPlan L t r).emit h J

/-- Positive emission retains the original fused instruction order and endpoint half layers. -/
theorem strangCircuit_succ (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ)
    (t : ℝ) (k : ℕ) :
    strangCircuit L h J t (k + 1) =
    let s := t / (k + 1 : ℕ)
    let half := L.gates h J (s / 2)
    let inner := L.other.gates h J s
    half ++ (List.replicate k (inner ++ L.gates h J s)).flatten ++ inner ++ half := by
  simp only [strangCircuit, strangPlan, LayerCircuit.emit, StructuredCircuit.expand,
    List.append_assoc]

/-- The existing native list is exactly the explicit expansion of the structured plan. -/
theorem emit_strangPlan (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ)
    (t : ℝ) (r : ℕ) : (strangPlan L t r).emit h J = strangCircuit L h J t r := rfl

private theorem fused_pow {M : Type*} [Monoid M] (x y : M) (k : ℕ) :
    x * (y * ((x * x * y) ^ k * x)) = (x * y * x) ^ (k + 1) := by
  induction k with
  | zero => simp [mul_assoc]
  | succ k ih => rw [pow_succ _ (k + 1), ← ih, pow_succ _ k]; simp only [mul_assoc]

/-- For any signed time, interpret the fused plan directly as a power of the symmetric step. -/
theorem toOperator_strangPlan (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ)
    (t : ℝ) (r : ℕ) :
    (strangPlan L t r).toOperator h J = strangStep L h J (t / r) ^ r := by
  cases r with
  | zero => simp [strangPlan, LayerCircuit.toOperator, StructuredCircuit.denote]
  | succ k =>
    simp only [strangPlan, LayerCircuit.toOperator, StructuredCircuit.denote, strangStep]
    rw [← evolution_half_mul L h J (t / (k + 1 : ℕ))]
    exact fused_pow ..

/-- For any signed time, the fused native circuit implements the power of the symmetric step. -/
theorem toOperator_strangCircuit (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ)
    (t : ℝ) (r : ℕ) :
    (program (strangCircuit L h J t r)).toOperator = strangStep L h J (t / r) ^ r := by
  rw [← emit_strangPlan, LayerCircuit.toOperator_emit, toOperator_strangPlan]

/-- A positive fused plan has one extra outer layer, for any duration-independent layer price. -/
theorem weightedCost_strangPlan {R : Type*} [AddCommMonoid R] (price : Layer → R)
    (L : Layer) (t : ℝ) {r : ℕ} (hr : 0 < r) :
    (strangPlan L t r).weightedCost (fun g => price g.1) =
      (r + 1) • price L + r • price L.other := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [strangPlan, StructuredCircuit.weightedCost, smul_add, succ_nsmul]
  abel

/-- CNOT count from the structured plan, without traversing any native instructions. -/
theorem cnotCount_strangPlan (e : ℕ) (L : Layer) (t : ℝ) {r : ℕ} (hr : 0 < r) :
    (strangPlan L t r).cnotCount e =
      2 * e * (match L with | .field => r | .interaction => r + 1) := by
  rw [LayerCircuit.cnotCount, weightedCost_strangPlan _ _ _ hr]
  cases L <;> simp [Layer.cnotCount, Layer.other, Nat.mul_comm]

/-- Rotation count for an arbitrary chain, retaining the endpoint contribution. -/
theorem rotationCount_strangPlan (e : ℕ) (L : Layer) (t : ℝ) {r : ℕ} (hr : 0 < r) :
    (strangPlan L t r).rotationCount e =
      (2 * e + 1) * r + (match L with | .field => e + 1 | .interaction => e) := by
  rw [LayerCircuit.rotationCount, weightedCost_strangPlan _ _ _ hr]
  cases L <;> simp [Layer.rotationCount, Layer.other] <;> ring

/-- Total native gate count for an arbitrary chain, without materializing repetitions. -/
theorem gateCount_strangPlan (e : ℕ) (L : Layer) (t : ℝ) {r : ℕ} (hr : 0 < r) :
    (strangPlan L t r).gateCount e =
      (4 * e + 1) * r + (match L with | .field => e + 1 | .interaction => 3 * e) := by
  rw [LayerCircuit.gateCount, weightedCost_strangPlan _ _ _ hr]
  cases L <;> simp [Layer.gateCount, Layer.cnotCount, Layer.rotationCount, Layer.other] <;> ring

/-- CNOTs emitted by a positive number of fused steps on a chain with `e` edges. -/
theorem cnotCount_strangCircuit (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ)
    (t : ℝ) {r : ℕ} (hr : 0 < r) :
    cnotCount (strangCircuit L h J t r) =
      2 * e * (match L with | .field => r | .interaction => r + 1) := by
  rw [← emit_strangPlan, LayerCircuit.cnotCount_emit, cnotCount_strangPlan _ _ _ hr]

/-- The native list has the same total count as its structured plan. -/
theorem length_strangCircuit (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ)
    (t : ℝ) {r : ℕ} (hr : 0 < r) :
    (strangCircuit L h J t r).length =
      (4 * e + 1) * r + (match L with | .field => e + 1 | .interaction => 3 * e) := by
  rw [← emit_strangPlan, LayerCircuit.length_emit, gateCount_strangPlan _ _ _ hr]

/-- The native list has the same rotation count as its structured plan. -/
theorem rotationCount_strangCircuit (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ)
    (t : ℝ) {r : ℕ} (hr : 0 < r) :
    rotationCount (strangCircuit L h J t r) =
      (2 * e + 1) * r + (match L with | .field => e + 1 | .interaction => e) := by
  rw [← emit_strangPlan, LayerCircuit.rotationCount_emit, rotationCount_strangPlan _ _ _ hr]

/-- On two qubits the two fused templates use respectively `3r+2` and `3r+1` rotations. -/
theorem rotationCount_strangCircuit_pair (L : Layer) (a b J t : ℝ) {r : ℕ} (hr : 0 < r) :
    rotationCount (strangCircuit L ![a, b] ![J] t r) =
      3 * r + (match L with | .field => 2 | .interaction => 1) := by
  exact rotationCount_strangCircuit L ![a, b] ![J] t hr

end

end QuantumProgram.IsingChain
