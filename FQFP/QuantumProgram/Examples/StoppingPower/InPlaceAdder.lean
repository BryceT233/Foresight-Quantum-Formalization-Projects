/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
google-deepmind/formal-quantum-computation @ a88de8ff65d78af564b2373088ca369dc95f6547
QuantumComputationDiscoveries/Algorithms/StoppingPower/Solution/CleanAncillaComb.lean
(withInPlaceFullAdd, inPlaceFullAddSetup, inPlaceFullAdd_val_eq).
Upstream files have no Authors line.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Examples.StoppingPower.TemporaryAnd
public import FQFP.QuantumProgram.Circuit.CliffordT.Basis
public import FQFP.QuantumProgram.Circuit.CliffordT.Readout
public import FQFP.QuantumProgram.Register.OrderedHomogeneous

/-!
# One-clean-carry native full adder

This is the in-place full-adder leaf used by the source weighted CSA trees. Wires 0 and 2
are preserved, wire 1 receives the sum bit, and initially clean wire 3 receives the carry.
The reverse block erases the carry by measurement and restores the three input wires.
This leaf costs four T instructions in total; it does not yet instantiate a weighted CSA
tree, a modular adder or a complete streaming SELECT endpoint.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit
open scoped TensorProduct

namespace QuantumProgram.StoppingPower.InPlaceAdder

open CliffordT

/-- Source preparation CNOTs, before the temporary AND on wires 1,2,3. -/
def preGates : List (Instruction 4) :=
  [⟨.cnot, pairWires 0 1 (by decide)⟩, ⟨.cnot, pairWires 0 2 (by decide)⟩]

/-- Source output CNOTs, turning the AND into a carry and the middle input into the sum. -/
def postGates : List (Instruction 4) :=
  [⟨.cnot, pairWires 0 3 (by decide)⟩, ⟨.cnot, pairWires 0 2 (by decide)⟩,
    ⟨.cnot, pairWires 2 1 (by decide)⟩]

/-- Native full-adder compute instructions, with the AND placed in the tail register. -/
def computeGates : List (Instruction 4) :=
  preGates ++ TemporaryAnd.computeGates.map (Instruction.reindex (Fin.succEmb 3)) ++ postGates

/-- Compile-ready computation with one initially clean carry. -/
def compute : Circuit 4 := .ofList computeGates

/-- Four-qubit product basis in the adder's physical wire order. -/
noncomputable def basisState (a b c d : Fin 2) : (qubitMemory 4).state :=
  ZBasis 2 a ⊗ₜ[ℂ] TemporaryAnd.targetState b c (ZBasis 2 d)

/-- Three-input sum bit. -/
def sumBit (a b c : Fin 2) : Fin 2 := a + b + c

/-- Three-input carry bit, using the source's one-AND formula. -/
def carryBit (a b c : Fin 2) : Fin 2 :=
  (if a + b = 1 ∧ a + c = 1 then 1 else 0) + a

/-- Sum and carry conserve the natural-number value of all three inputs. -/
theorem sum_add_twice_carry (a b c : Fin 2) :
    (sumBit a b c).val + 2 * (carryBit a b c).val = a.val + b.val + c.val := by
  revert a b c
  decide

private theorem basisState_eq (a b c d : Fin 2) :
    basisState a b c d = registerBasis (ZBasis 2) 4 ![a, b, c, d] := by
  rw [registerBasis_apply]
  rfl

private theorem pre_basis (a b c d : Fin 2) :
    denote preGates (basisState a b c d) = basisState a (a + b) (a + c) d := by
  simp only [preGates, denote_cons, denote_nil, one_mul, mul_apply_eq_comp, basisState_eq,
    cnot_basis]
  congr 1
  funext j
  fin_cases j <;> simp [pairWires]

private theorem post_basis (a b c d : Fin 2) :
    denote postGates (basisState a b c d) = basisState a (a + c + b) (a + c) (a + d) := by
  simp only [postGates, denote_cons, denote_nil, one_mul, mul_apply_eq_comp, basisState_eq,
    cnot_basis]
  congr 1
  funext j
  fin_cases j <;> simp [pairWires]

/-- The placed AND acts on its three tail factors with the head qubit untouched. -/
theorem denote_and :
    denote (TemporaryAnd.computeGates.map (Instruction.reindex (Fin.succEmb 3))) =
      Operator.tensor (1 : Operator Qubit) (denote TemporaryAnd.computeGates) :=
  (denote_reindex _ _).trans (orderedLift_tail Qubit 3 _)

/-- Exact, phase-preserving full-adder action on every clean-carry computational basis. -/
theorem compute_basis (a b c : Fin 2) :
    denote computeGates (basisState a b c 0) =
      basisState a (sumBit a b c) c (carryBit a b c) := by
  rw [computeGates, denote_append, denote_append, mul_apply_eq_comp, mul_apply_eq_comp,
    pre_basis, denote_and]
  change denote postGates
    (Operator.tensor (1 : Operator Qubit) (denote TemporaryAnd.computeGates)
      (ZBasis 2 a ⊗ₜ[ℂ] TemporaryAnd.targetState (a + b) (a + c) (ZBasis 2 0))) = _
  rw [Operator.tensor_apply, one_apply_eq_self, TemporaryAnd.compute_basis]
  change denote postGates (basisState a (a + b) (a + c)
    (if a + b = 1 ∧ a + c = 1 then 1 else 0)) = _
  rw [post_basis]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Physical carry readout, placed using the same tail embedding as the AND. -/
def carryWire : Fin 1 ↪ Fin 4 := TemporaryAnd.targetWire.trans (Fin.succEmb 3)

/-- Hadamard before measuring the carry in the computational basis. -/
def readoutGates : List (Instruction 4) :=
  [.onWire .h (2 : Fin 3)].map (Instruction.reindex (Fin.succEmb 3))

/-- Carry reset and phase correction in the outcome-one branch. -/
def fixupGates : List (Instruction 4) :=
  TemporaryAnd.fixupGates.map (Instruction.reindex (Fin.succEmb 3))

/-- Native measured reversal, including the inverse surrounding CNOT blocks. -/
def uncompute : Circuit 4 :=
  .seq (.ofList (inverseBlock postGates ++ readoutGates))
    (.seq (.measure carryWire (.measure _))
      (.seq (.ite (fun s => s == 1) (.ofList fixupGates) .skip)
        (.ofList (inverseBlock preGates))))

/-- The measured full adder costs four T gates and uses no native Toffoli instruction. -/
theorem counts : compute.count .t = 4 ∧ uncompute.count .t = 0 ∧
    compute.count .toffoli = 0 ∧ uncompute.count .toffoli = 0 ∧
    compute.count .cnot = 9 ∧ uncompute.count .cnot = 6 := by decide

/-- Corrected erasure between the surrounding inverse Clifford blocks. -/
noncomputable def uncomputeKraus (i : Fin 2) : Operator (qubitMemory 4) :=
  denote (inverseBlock preGates) *
    orderedLift (fun _ => Qubit) (Fin.succEmb 3) (TemporaryAnd.uncomputeKraus i) *
      denote (inverseBlock postGates)

private theorem inverseBlock_apply (gs : List (Instruction 4)) (v : (qubitMemory 4).state) :
    denote (inverseBlock gs) (denote gs v) = v := by
  rw [← mul_apply_eq_comp, inverseBlock_mul, one_apply_eq_self]

private theorem post_encoded (a b c : Fin 2) :
    denote postGates (basisState a (a + b) (a + c)
      (if a + b = 1 ∧ a + c = 1 then 1 else 0)) =
        basisState a (sumBit a b c) c (carryBit a b c) := by
  rw [post_basis]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Each readout outcome restores every input basis with the same branch amplitude. -/
theorem uncompute_basis (i a b c : Fin 2) :
    uncomputeKraus i (basisState a (sumBit a b c) c (carryBit a b c)) =
      (Real.sqrt 2 : ℂ)⁻¹ • basisState a b c 0 := by
  rw [uncomputeKraus, mul_apply_eq_comp, mul_apply_eq_comp, ← post_encoded,
    inverseBlock_apply, orderedLift_tail]
  change denote (inverseBlock preGates)
    (Operator.tensor (1 : Operator Qubit) (TemporaryAnd.uncomputeKraus i)
      (ZBasis 2 a ⊗ₜ[ℂ] TemporaryAnd.targetState (a + b) (a + c)
        (ZBasis 2 (if a + b = 1 ∧ a + c = 1 then 1 else 0)))) = _
  rw [Operator.tensor_apply, one_apply_eq_self, TemporaryAnd.uncompute_basis,
    TensorProduct.tmul_smul]
  change denote (inverseBlock preGates)
    ((Real.sqrt 2 : ℂ)⁻¹ • basisState a (a + b) (a + c) 0) = _
  rw [map_smul]
  rw [← pre_basis, inverseBlock_apply]

/-- Arbitrary coherent input amplitudes, with only the carry constrained to zero. -/
noncomputable def cleanState (v : Fin 2 → Fin 2 → Fin 2 → ℂ) : (qubitMemory 4).state :=
  ∑ a, ∑ b, ∑ c, v a b c • basisState a b c 0

/-- The corresponding full-adder output superposition. -/
noncomputable def encodedState (v : Fin 2 → Fin 2 → Fin 2 → ℂ) : (qubitMemory 4).state :=
  ∑ a, ∑ b, ∑ c, v a b c • basisState a (sumBit a b c) c (carryBit a b c)

/-- Native computation preserves all input coherences and phases. -/
theorem compute_cleanState (v : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    denote computeGates (cleanState v) = encodedState v := by
  simp only [cleanState, encodedState, map_sum, map_smul, compute_basis]

/-- Neither measurement outcome reveals information about the coherent input. -/
theorem uncompute_encodedState (i : Fin 2) (v : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    uncomputeKraus i (encodedState v) = (Real.sqrt 2 : ℂ)⁻¹ • cleanState v := by
  simp only [encodedState, cleanState, map_sum, map_smul, uncompute_basis, Finset.smul_sum]
  congr 1
  funext a
  congr 1
  funext b
  congr 1
  funext c
  exact smul_comm _ _ _

/-- Branchwise preservation of off-diagonal density terms, each with weight one half. -/
theorem uncompute_outer (i : Fin 2) (v w : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    Superoperator.conjugate (uncomputeKraus i)
      (Operator.outer (encodedState v) (encodedState w)) =
        (1 / 2 : ℂ) • Operator.outer (cleanState v) (cleanState w) := by
  rw [Superoperator.conjugate_outer, uncompute_encodedState, uncompute_encodedState]
  apply LinearMap.ext
  intro x
  simp only [Operator.outer_apply, inner_smul_left, smul_smul, LinearMap.smul_apply]
  have hs : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow]
    norm_num
  simp only [map_inv₀, Complex.conj_ofReal]
  congr 1
  calc
    _ = (Real.sqrt 2 : ℂ)⁻¹ ^ 2 * inner ℂ (cleanState w) x := by ring
    _ = _ := by rw [hs]

/-- Summing the native erasure outcomes gives exact coherent recovery of the clean input. -/
theorem compute_uncompute_outer (v w : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    ∑ i : Fin 2, Superoperator.conjugate (uncomputeKraus i)
      (Superoperator.conjugate (denote computeGates)
        (Operator.outer (cleanState v) (cleanState w))) =
      Operator.outer (cleanState v) (cleanState w) := by
  rw [Superoperator.conjugate_outer, compute_cleanState, compute_cleanState]
  simp only [uncompute_outer, Fin.sum_univ_two, ← add_smul]
  norm_num

private theorem projector_lift (i : Fin 2) :
    orderedLift (fun _ => Qubit) (Fin.succEmb 3) (TemporaryAnd.targetProjector i) =
      Readout.projector carryWire i :=
  orderedLift_site (fun _ => Qubit) (Fin.succEmb 3) 2 _

private theorem erase_factors (i : Fin 2) :
    orderedLift (fun _ => Qubit) (Fin.succEmb 3) (TemporaryAnd.uncomputeKraus i) =
      (if i = 1 then denote fixupGates else 1) * Readout.projector carryWire i *
        denote readoutGates := by
  rw [TemporaryAnd.uncomputeKraus, map_mul, map_mul,
    projector_lift]
  simp only [fixupGates, readoutGates, denote_reindex, denote_cons, denote_nil, one_mul]
  split_ifs <;> simp only [map_one]

/-- The measured compiler branches compose to precisely the certified erasure operators. -/
theorem uncompute_branch (i : Fin 2) :
    (Superoperator.conjugate (denote (inverseBlock preGates))).comp
      ((Superoperator.conjugate (if i = 1 then denote fixupGates else 1)).comp
        (((orderedInstrument (fun _ => Qubit) carryWire
          (Readout.interpret (.measure carryWire)).instrument).branch i).comp
            (Superoperator.conjugate (denote (inverseBlock postGates ++ readoutGates))))) =
      Superoperator.conjugate (uncomputeKraus i) := by
  rw [Readout.branch_measure, ← Superoperator.conjugate_comp,
    ← Superoperator.conjugate_comp, ← Superoperator.conjugate_comp]
  congr 1
  change denote (inverseBlock preGates) * ((if i = 1 then denote fixupGates else 1) *
    (Readout.projector carryWire i * denote (inverseBlock postGates ++ readoutGates))) = _
  rw [uncomputeKraus, erase_factors, denote_append]
  simp only [mul_assoc]

/-- Native weakest-precondition semantics, including the overwritten classical readout cell. -/
theorem wp_uncompute (A : Assertion ℤ (qubitMemory 4)) (σ : ℤ) :
    wp uncompute.compile A σ =
      (program (inverseBlock postGates ++ readoutGates)).toChannel.pullbackEffect
        (instrumentEffect (orderedInstrument (fun _ => Qubit) carryWire
          (Readout.interpret (.measure carryWire)).instrument)
          (fun i => if i = 1 then (program fixupGates).toChannel.pullbackEffect
            ((program (inverseBlock preGates)).toChannel.pullbackEffect (A (i.val : ℤ)))
            else (program (inverseBlock preGates)).toChannel.pullbackEffect (A (i.val : ℤ)))) := by
  change wp (.seq (Circuit.compile (.ofList (inverseBlock postGates ++ readoutGates))) _) A σ = _
  rw [wp_seq, wp_compile_ofList]
  congr 1
  change wp (.seq (Command.measureOnRegister (fun _ => Qubit) carryWire
    (Readout.interpret (.measure carryWire)).instrument (fun i _ => (i.val : ℤ))) _) A σ = _
  rw [wp_seq, wp_measureOnRegister]
  congr 1
  funext i
  change wp (.seq (.ite (fun s : ℤ => s == 1) (Circuit.compile (.ofList fixupGates)) .skip)
    (Circuit.compile (.ofList (inverseBlock preGates)))) A (i.val : ℤ) = _
  rw [wp_seq, wp_ite, wp_compile_ofList, wp_skip]
  fin_cases i <;> simp only [wp_compile_ofList] <;> rfl

/-- The computation also preserves phases with arbitrary entangled spectator vectors. -/
theorem compute_with_spectator (R : Qudit) (v : Fin 2 → Fin 2 → Fin 2 → R.state) :
    Operator.tensor (denote computeGates) (1 : Operator R)
      (∑ a, ∑ b, ∑ c, basisState a b c 0 ⊗ₜ[ℂ] v a b c) =
      ∑ a, ∑ b, ∑ c, basisState a (sumBit a b c) c (carryBit a b c) ⊗ₜ[ℂ] v a b c := by
  simp only [map_sum, Operator.tensor_apply, one_apply_eq_self, compute_basis]

/-- Branch recovery is independent of every spectator, including its entanglement. -/
theorem uncompute_with_spectator (R : Qudit) (v : Fin 2 → Fin 2 → Fin 2 → R.state)
    (i : Fin 2) :
    Operator.tensor (uncomputeKraus i) (1 : Operator R)
      (∑ a, ∑ b, ∑ c, basisState a (sumBit a b c) c (carryBit a b c) ⊗ₜ[ℂ] v a b c) =
      (Real.sqrt 2 : ℂ)⁻¹ • (∑ a, ∑ b, ∑ c, basisState a b c 0 ⊗ₜ[ℂ] v a b c) := by
  simp only [map_sum, Operator.tensor_apply, one_apply_eq_self, uncompute_basis,
    TensorProduct.smul_tmul', Finset.smul_sum]

end QuantumProgram.StoppingPower.InPlaceAdder
