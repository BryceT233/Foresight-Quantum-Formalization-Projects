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
QuantumComputation/Circuits/Toffoli.lean
(Circuit.andCompute, Circuit.andUncomputeFixup, DynamicCircuit.andUncompute).
QuantumComputation/Circuits/Gates.lean (inverse T emission).
Upstream files have no Authors line.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Examples.StoppingPower.Multiplexor
public import FQFP.QuantumProgram.Circuit.CliffordT.Basis
public import FQFP.QuantumProgram.Circuit.CliffordT.Readout

/-!
# Native temporary AND for the StoppingPower arithmetic backend

The compute block uses four native T instructions. Inverse T is emitted as T; S; Z.
The uncompute block measures the target after H and conditionally resets it and applies CZ.
Correctness is restricted to the clean-target input and the AND-encoded output subspace.
The proofs include arbitrary coherent amplitudes, off-diagonal density terms and entangled
spectators. `wp_uncompute`, `readout_branch` and `uncompute_branch` connect the native compiler
and measurement interpreter to the branch operators used in these proofs. The classical cell
is overwritten with the random readout bit; only the quantum output forgets this record.

This is the temporary-AND primitive needed by the stream backend. CSA, modular addition and
the three 218-electron variants are not instantiated here. It adds no new T saving over the
source's existing temporary-AND implementation.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit
open scoped TensorProduct

namespace QuantumProgram.StoppingPower.TemporaryAnd

open CliffordT

/-- The source temporary-AND compute block, on controls 0,1 and clean target 2. -/
def computeGates : List (Instruction 3) :=
  [.onWire .h 2, .onWire .t 2, ⟨.cnot, pairWires 1 2 (by decide)⟩,
    .onWire .t 2, .onWire .s 2, .onWire .z 2, ⟨.cnot, pairWires 0 2 (by decide)⟩,
    .onWire .t 2, ⟨.cnot, pairWires 1 2 (by decide)⟩,
    .onWire .t 2, .onWire .s 2, .onWire .z 2, ⟨.cnot, pairWires 0 2 (by decide)⟩,
    .onWire .h 2, .onWire .s 2]

/-- Outcome-one reset and controlled-Z phase correction. -/
def fixupGates : List (Instruction 3) :=
  [.onWire .x 2, .onWire .h 1, ⟨.cnot, pairWires 0 1 (by decide)⟩, .onWire .h 1]

/-- Compile-ready native computation. -/
def compute : Circuit 3 := .ofList computeGates

/-- The measured physical target; this is also the operand of the native readout. -/
def targetWire : Fin 1 ↪ Fin 3 := ⟨fun _ => 2, Function.injective_of_subsingleton _⟩

/-- Compile-ready measurement-assisted erasure; the classical cell is overwritten. -/
def uncompute : Circuit 3 :=
  .seq (.ofList [.onWire .h 2])
    (.seq (.measure targetWire (.measure _))
      (.ite (fun s => s == 1) (.ofList fixupGates) .skip))

/-- Native counts, including the inverse-T emissions and both measurement branches. -/
theorem counts : compute.count .t = 4 ∧ uncompute.count .t = 0 ∧
    compute.count .toffoli = 0 ∧ uncompute.count .toffoli = 0 := by decide

private theorem onWire_operator (g : Gate 1) (U : End Qubit)
    (h : g.program.toOperator = Operator.tensor U.asHom.hom 1) (i : Fin 3) :
    (Instruction.onWire g i).program.toOperator =
      (Register.site (fun _ => Qubit) i).liftOperator U.asHom.hom := by
  change orderedLift (fun _ => Qubit) _ g.program.toOperator = _
  exact (congrArg (orderedLift (fun _ => Qubit) _) h).trans
    ((orderedLift_tensor (fun _ => Qubit) _ U.asHom.hom 1).trans
      (by rw [map_one, mul_one]; rfl))

/-- A three-wire vector with basis controls and an arbitrary target vector. -/
noncomputable def targetState (a b : Fin 2) (v : Qubit.state) : (qubitMemory 3).state :=
  ZBasis 2 a ⊗ₜ[ℂ] (ZBasis 2 b ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] (1 : ℂ)))

private noncomputable def targetEmbedding (a b : Fin 2) :
    Qubit.state →ₗ[ℂ] (qubitMemory 3).state :=
  (TensorProduct.mk ℂ Qubit.state (qubitMemory 2).state (ZBasis 2 a)).comp
    ((TensorProduct.mk ℂ Qubit.state (qubitMemory 1).state (ZBasis 2 b)).comp
      ((TensorProduct.mk ℂ Qubit.state ℂ).flip 1))

private theorem targetState_smul (a b : Fin 2) (z : ℂ) (v : Qubit.state) :
    targetState a b (z • v) = z • targetState a b v :=
  (targetEmbedding a b).map_smul z v

private theorem onTarget_apply (g : Gate 1) (U : End Qubit)
    (h : g.program.toOperator = Operator.tensor U.asHom.hom 1)
    (a b : Fin 2) (v : Qubit.state) :
    (Instruction.onWire g (2 : Fin 3)).program.toOperator (targetState a b v) =
      targetState a b (U.asHom v) := by
  rw [onWire_operator g U h]
  rfl

private theorem cnot_first_apply (a b : Fin 2) (v : Qubit.state) :
    (Instruction.mk .cnot (pairWires 0 2 (by decide))).program.toOperator
      (targetState a b v) = targetState a b (if a = 0 then v else Qubit.pauliX.asHom v) := by
  rw [toOperator_cnot]
  change (Operator.outer (ZBasis 2 0) (ZBasis 2 0) (ZBasis 2 a) ⊗ₜ[ℂ]
    (ZBasis 2 b ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] (1 : ℂ)))) +
    (Operator.outer (ZBasis 2 1) (ZBasis 2 1) (ZBasis 2 a) ⊗ₜ[ℂ]
      (ZBasis 2 b ⊗ₜ[ℂ] (Qubit.pauliX.asHom v ⊗ₜ[ℂ] (1 : ℂ)))) = _
  fin_cases a <;> simp [Operator.outer_apply, targetState] <;> rfl

private theorem cnot_second_apply (a b : Fin 2) (v : Qubit.state) :
    (Instruction.mk .cnot (pairWires 1 2 (by decide))).program.toOperator
      (targetState a b v) = targetState a b (if b = 0 then v else Qubit.pauliX.asHom v) := by
  rw [toOperator_cnot]
  change (ZBasis 2 a ⊗ₜ[ℂ]
    (Operator.outer (ZBasis 2 0) (ZBasis 2 0) (ZBasis 2 b) ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] (1 : ℂ)))) +
    (ZBasis 2 a ⊗ₜ[ℂ] (Operator.outer (ZBasis 2 1) (ZBasis 2 1) (ZBasis 2 b) ⊗ₜ[ℂ]
      (Qubit.pauliX.asHom v ⊗ₜ[ℂ] (1 : ℂ)))) = _
  fin_cases b <;> simp [Operator.outer_apply, targetState] <;> rfl

private noncomputable def targetKernel (a b : Fin 2) : End Qubit :=
  let A : End Qubit := if a = 0 then 1 else Qubit.pauliX
  let B : End Qubit := if b = 0 then 1 else Qubit.pauliX
  Qubit.S * Qubit.H * A * Qubit.pauliZ * Qubit.S * Qubit.T * B * Qubit.T * A *
    Qubit.pauliZ * Qubit.S * Qubit.T * B * Qubit.T * Qubit.H

private theorem denote_cons_apply (g : Instruction 3) (gs : List (Instruction 3))
    (v : (qubitMemory 3).state) : denote (g :: gs) v = denote gs (g.program.toOperator v) := by
  rw [denote_cons]
  rfl

private theorem denote_onTarget (a b : Fin 2) (gs : List (Instruction 3))
    (us : List (End Qubit))
    (h : List.Forall₂ (fun g U => ∀ v, g.program.toOperator (targetState a b v) =
      targetState a b (U.asHom v)) gs us) (v : Qubit.state) :
    denote gs (targetState a b v) =
      targetState a b ((us.foldr (fun U V => V * U) 1).asHom v) := by
  induction h generalizing v with
  | nil => rw [denote_nil]; rfl
  | @cons g U gs us hg ht ih =>
    rw [denote_cons_apply, hg, ih]
    rfl

private theorem compute_targetState (a b : Fin 2) (v : Qubit.state) :
    denote computeGates (targetState a b v) = targetState a b ((targetKernel a b).asHom v) := by
  let A : End Qubit := if a = 0 then 1 else Qubit.pauliX
  let B : End Qubit := if b = 0 then 1 else Qubit.pauliX
  let us := [Qubit.H, Qubit.T, B, Qubit.T, Qubit.S, Qubit.pauliZ, A,
    Qubit.T, B, Qubit.T, Qubit.S, Qubit.pauliZ, A, Qubit.H, Qubit.S]
  have hA (w : Qubit.state) :
      (Instruction.mk .cnot (pairWires 0 2 (by decide))).program.toOperator
        (targetState a b w) = targetState a b (A.asHom w) := by
    rw [cnot_first_apply]
    by_cases h : a = 0 <;> simp [A, h]
  have hB (w : Qubit.state) :
      (Instruction.mk .cnot (pairWires 1 2 (by decide))).program.toOperator
        (targetState a b w) = targetState a b (B.asHom w) := by
    rw [cnot_second_apply]
    by_cases h : b = 0 <;> simp [B, h]
  have hsteps : List.Forall₂ (fun g U => ∀ w, g.program.toOperator (targetState a b w) =
      targetState a b (U.asHom w)) computeGates us := by
    repeat first
    | exact List.Forall₂.nil
    | apply List.Forall₂.cons
    | exact onTarget_apply .h Qubit.H rfl a b
    | exact onTarget_apply .t Qubit.T rfl a b
    | exact onTarget_apply .s Qubit.S rfl a b
    | exact onTarget_apply .z Qubit.pauliZ rfl a b
    | exact hA
    | exact hB
  have hk : us.foldr (fun U V => V * U) 1 = targetKernel a b := by
    simp only [us, List.foldr_cons, List.foldr_nil, one_mul, targetKernel, mul_assoc, A, B]
  exact (denote_onTarget a b computeGates us hsteps v).trans
    (congrArg (fun U : End Qubit => targetState a b (U.asHom v)) hk)

private theorem inv_sqrt_two_sq : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, ← Complex.ofReal_pow]
  norm_num

private theorem targetKernel_zero (a b : Fin 2) :
    (targetKernel a b).asHom (ZBasis 2 0) = ZBasis 2 (if a = 1 ∧ b = 1 then 1 else 0) := by
  have hs := inv_sqrt_two_sq
  have hs4 : (Real.sqrt 2 : ℂ)⁻¹ ^ 4 = 1 / 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, inv_sqrt_two_sq]
    norm_num
  have hs6 : (Real.sqrt 2 : ℂ)⁻¹ ^ 6 = 1 / 8 := by
    change ((Real.sqrt 2 : ℂ)⁻¹ ^ (2 * 3)) = 1 / 8
    rw [pow_mul, inv_sqrt_two_sq]
    norm_num
  have h : (endToMatrix 2 (targetKernel a b)) 0 0 =
      (if a = 1 ∧ b = 1 then 0 else 1) ∧
      (endToMatrix 2 (targetKernel a b)) 1 0 =
      (if a = 1 ∧ b = 1 then 1 else 0) := by
    fin_cases a <;> fin_cases b <;>
      norm_num [targetKernel, map_mul, Qubit.endToMatrix_S, Qubit.endToMatrix_T,
        Qubit.H, Qubit.pauliX, Qubit.pauliZ, endToMatrix_matrixToEnd,
        Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> norm_num [Complex.I_sq, hs, hs4, hs6] <;> constructor <;> ring
  have hU : targetKernel a b = matrixToEnd (endToMatrix 2 (targetKernel a b)) :=
    (endToMatrix 2).injective (endToMatrix_matrixToEnd _).symm
  rw [hU, matrixToEnd_apply_basis, Fin.sum_univ_two, h.1, h.2]
  split_ifs <;> simp

/-- The actual native compute operator computes AND with exact phase on a clean target. -/
theorem compute_basis (a b : Fin 2) :
    denote computeGates (targetState a b (ZBasis 2 0)) =
      targetState a b (ZBasis 2 (if a = 1 ∧ b = 1 then 1 else 0)) := by
  rw [compute_targetState, targetKernel_zero]

/-- Arbitrary coherent control amplitudes with the target initialized to zero. -/
noncomputable def cleanState (c : Fin 2 → Fin 2 → ℂ) : (qubitMemory 3).state :=
  ∑ a, ∑ b, c a b • targetState a b (ZBasis 2 0)

/-- The same amplitudes with the target storing the AND of the controls. -/
noncomputable def encodedState (c : Fin 2 → Fin 2 → ℂ) : (qubitMemory 3).state :=
  ∑ a, ∑ b, c a b • targetState a b (ZBasis 2 (if a = 1 ∧ b = 1 then 1 else 0))

/-- Exact phase preservation for every superposition in the clean-target subspace. -/
theorem compute_cleanState (c : Fin 2 → Fin 2 → ℂ) :
    denote computeGates (cleanState c) = encodedState c := by
  simp only [cleanState, encodedState, map_sum, map_smul, compute_basis]

/-- The native compute channel preserves off-diagonal coherences as well as populations. -/
theorem compute_outer (c d : Fin 2 → Fin 2 → ℂ) :
    Superoperator.conjugate (denote computeGates) (Operator.outer (cleanState c) (cleanState d)) =
      Operator.outer (encodedState c) (encodedState d) := by
  rw [Superoperator.conjugate_outer, compute_cleanState, compute_cleanState]

private noncomputable def middleState (a : Fin 2) (w v : Qubit.state) :
    (qubitMemory 3).state := ZBasis 2 a ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] (1 : ℂ)))

private noncomputable def middleEmbedding (a : Fin 2) (v : Qubit.state) :
    Qubit.state →ₗ[ℂ] (qubitMemory 3).state :=
  (TensorProduct.mk ℂ Qubit.state (qubitMemory 2).state (ZBasis 2 a)).comp
    ((TensorProduct.mk ℂ Qubit.state (qubitMemory 1).state).flip (v ⊗ₜ[ℂ] (1 : ℂ)))

private theorem onMiddle_apply (g : Gate 1) (U : End Qubit)
    (h : g.program.toOperator = Operator.tensor U.asHom.hom 1)
    (a : Fin 2) (w v : Qubit.state) :
    (Instruction.onWire g (1 : Fin 3)).program.toOperator (middleState a w v) =
      middleState a (U.asHom w) v := by
  rw [onWire_operator g U h]
  rfl

private theorem cnot_middle_apply (a : Fin 2) (w v : Qubit.state) :
    (Instruction.mk .cnot (pairWires 0 1 (by decide))).program.toOperator
      (middleState a w v) = middleState a (if a = 0 then w else Qubit.pauliX.asHom w) v := by
  rw [toOperator_cnot]
  change (Operator.outer (ZBasis 2 0) (ZBasis 2 0) (ZBasis 2 a) ⊗ₜ[ℂ]
    (w ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] (1 : ℂ)))) +
    (Operator.outer (ZBasis 2 1) (ZBasis 2 1) (ZBasis 2 a) ⊗ₜ[ℂ]
      (Qubit.pauliX.asHom w ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] (1 : ℂ)))) = _
  fin_cases a <;> simp [Operator.outer_apply, middleState] <;> rfl

private theorem fixup_targetState (a b : Fin 2) (v : Qubit.state) :
    denote fixupGates (targetState a b v) =
      (if a = 1 ∧ b = 1 then (-1 : ℂ) else 1) • targetState a b (Qubit.pauliX.asHom v) := by
  have hh (w : Qubit.state) : Qubit.H.asHom (Qubit.H.asHom w) = w :=
    congrArg (fun U : End Qubit => U.asHom w) Qubit.H_mul_self
  have hx (w : Qubit.state) :
      Qubit.H.asHom (Qubit.pauliX.asHom (Qubit.H.asHom w)) = Qubit.pauliZ.asHom w := by
    have h : Qubit.H * Qubit.pauliX * Qubit.H = Qubit.pauliZ := by
      rw [Qubit.H_mul_pauliX, mul_assoc, Qubit.H_mul_self, mul_one]
    exact congrArg (fun U : End Qubit => U.asHom w) h
  unfold fixupGates
  rw [denote_cons_apply, onTarget_apply .x Qubit.pauliX rfl]
  change denote _ (middleState a (ZBasis 2 b) (Qubit.pauliX.asHom v)) = _
  rw [denote_cons_apply, onMiddle_apply .h Qubit.H rfl, denote_cons_apply, cnot_middle_apply,
    denote_cons_apply, onMiddle_apply .h Qubit.H rfl, denote_nil, one_apply_eq_self]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, hh, hx,
      ← Qubit.phaseShift_pi, Qubit.phaseShift_basis, Complex.exp_pi_mul_I, zero_ne_one,
      and_self, and_true, and_false, neg_smul, one_smul]
  all_goals try rfl
  exact (middleEmbedding 1 (Qubit.pauliX.asHom v)).map_neg (ZBasis 2 1)

/-- The Kraus projector for a Z-basis observation of the target. -/
noncomputable def targetProjector (i : Fin 2) : Operator (qubitMemory 3) :=
  (Register.site (fun _ => Qubit) (2 : Fin 3)).liftOperator
    (Operator.outer (ZBasis 2 i) (ZBasis 2 i))

private theorem targetProjector_apply (i a b : Fin 2) (v : Qubit.state) :
    targetProjector i (targetState a b v) =
      inner ℂ (ZBasis 2 i) v • targetState a b (ZBasis 2 i) := by
  change targetState a b (Operator.outer (ZBasis 2 i) (ZBasis 2 i) v) = _
  rw [Operator.outer_apply, targetState_smul]

/-- The projectors are exactly the branches of the native FQFP Z readout. -/
theorem readout_branch (i : Fin 2) :
    (orderedInstrument (fun _ => Qubit) targetWire
      (Readout.interpret (.measure targetWire)).instrument).branch i =
        Superoperator.conjugate (targetProjector i) :=
  Readout.branch_measure targetWire i

/-- Each measurement branch runs H, its projector and the outcome-dependent Clifford fixup. -/
noncomputable def uncomputeKraus (i : Fin 2) : Operator (qubitMemory 3) :=
  (if i = 1 then denote fixupGates else 1) * targetProjector i *
    (Instruction.onWire .h (2 : Fin 3)).program.toOperator

private theorem hadamard_coefficient (i j : Fin 2) :
    inner ℂ (ZBasis 2 i) (Qubit.H.asHom (ZBasis 2 j)) =
      (if i = 1 ∧ j = 1 then (-1 : ℂ) else 1) / (Real.sqrt 2 : ℂ) := by
  rw [← LinearMap.toMatrixOrthonormal_apply_apply (ZBasis 2)]
  change endToMatrix 2 Qubit.H i j = _
  rw [Qubit.H, endToMatrix_matrixToEnd]
  fin_cases i <;> fin_cases j <;> simp [neg_div]

/-- Both branches restore the clean target and have the same amplitude on every encoded basis. -/
theorem uncompute_basis (i a b : Fin 2) :
    uncomputeKraus i (targetState a b (ZBasis 2 (if a = 1 ∧ b = 1 then 1 else 0))) =
      (Real.sqrt 2 : ℂ)⁻¹ • targetState a b (ZBasis 2 0) := by
  rw [uncomputeKraus, mul_apply_eq_comp, mul_apply_eq_comp,
    onTarget_apply .h Qubit.H rfl, targetProjector_apply, hadamard_coefficient]
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [map_smul, fixup_targetState, Qubit.pauliX_basis, smul_smul]
  rw [neg_div, neg_smul, neg_neg, one_div]

/-- Every encoded superposition is coherently erased in either outcome, including its phase. -/
theorem uncompute_encodedState (i : Fin 2) (c : Fin 2 → Fin 2 → ℂ) :
    uncomputeKraus i (encodedState c) = (Real.sqrt 2 : ℂ)⁻¹ • cleanState c := by
  simp only [encodedState, cleanState, map_sum, map_smul, uncompute_basis, Finset.smul_sum,
    smul_smul, mul_comm]

/-- Scaling both vectors by the Hadamard amplitude gives half of their outer product. -/
theorem outer_smul_inv_sqrt_two {H : Qudit} (v w : H.state) :
    Operator.outer ((Real.sqrt 2 : ℂ)⁻¹ • v) ((Real.sqrt 2 : ℂ)⁻¹ • w) =
      (1 / 2 : ℂ) • Operator.outer v w := by
  apply LinearMap.ext
  intro x
  simp only [Operator.outer_apply, LinearMap.smul_apply, inner_smul_left, smul_smul,
    map_inv₀, Complex.conj_ofReal]
  rw [mul_right_comm _ (inner ℂ w x), ← pow_two, inv_sqrt_two_sq]

/-- Each corrected branch preserves every coherence with probability one half. -/
theorem uncompute_outer (i : Fin 2) (c d : Fin 2 → Fin 2 → ℂ) :
    Superoperator.conjugate (uncomputeKraus i)
      (Operator.outer (encodedState c) (encodedState d)) =
        (1 / 2 : ℂ) • Operator.outer (cleanState c) (cleanState d) := by
  rw [Superoperator.conjugate_outer, uncompute_encodedState, uncompute_encodedState,
    outer_smul_inv_sqrt_two]

/-- Forgetting the readout bit gives exact coherent erasure on the encoded subspace. -/
theorem uncompute_outer_sum (c d : Fin 2 → Fin 2 → ℂ) :
    ∑ i : Fin 2, Superoperator.conjugate (uncomputeKraus i)
      (Operator.outer (encodedState c) (encodedState d)) =
        Operator.outer (cleanState c) (cleanState d) := by
  simp only [uncompute_outer, Fin.sum_univ_two, ← add_smul]
  norm_num

/-- The compiler uses precisely the Hadamard, native readout and corrected continuations.
The output classical cell records the measurement bit, so it is not compared with `skip`. -/
theorem wp_uncompute (A : Assertion ℤ (qubitMemory 3)) (σ : ℤ) :
    wp uncompute.compile A σ =
      (program [.onWire .h (2 : Fin 3)]).toChannel.pullbackEffect
        (instrumentEffect (orderedInstrument (fun _ => Qubit) targetWire
          (Readout.interpret (.measure targetWire)).instrument)
          (fun i => if i = 1 then (program fixupGates).toChannel.pullbackEffect (A (i.val : ℤ))
            else A (i.val : ℤ))) := by
  change wp (.seq (Circuit.compile (.ofList [.onWire .h (2 : Fin 3)])) _) A σ = _
  rw [wp_seq, wp_compile_ofList]
  congr 1
  change wp (.seq (Command.measureOnRegister (fun _ => Qubit) targetWire
    (Readout.interpret (.measure targetWire)).instrument (fun i _ => (i.val : ℤ))) _) A σ = _
  rw [wp_seq, wp_measureOnRegister]
  congr 1
  funext i
  change wp (.ite (fun s : ℤ => s == 1) (Circuit.compile (.ofList fixupGates)) .skip)
    A (i.val : ℤ) = _
  rw [wp_ite, wp_compile_ofList, wp_skip]
  fin_cases i <;> rfl

/-- The interpreted native readout and continuation compose to the certified branch operator. -/
theorem uncompute_branch (i : Fin 2) :
    (Superoperator.conjugate (if i = 1 then denote fixupGates else 1)).comp
      (((orderedInstrument (fun _ => Qubit) targetWire
        (Readout.interpret (.measure targetWire)).instrument).branch i).comp
        (Superoperator.conjugate (denote [.onWire .h (2 : Fin 3)]))) =
      Superoperator.conjugate (uncomputeKraus i) := by
  rw [readout_branch, ← Superoperator.conjugate_comp, ← Superoperator.conjugate_comp]
  congr 1

/-- The measured compute/erase pair is the identity on the clean subspace's density operators.
This includes off-diagonal terms; the erased measurement record is not a quantum dephasing. -/
theorem compute_uncompute_outer (c d : Fin 2 → Fin 2 → ℂ) :
    ∑ i : Fin 2, Superoperator.conjugate (uncomputeKraus i)
      (Superoperator.conjugate (denote computeGates)
        (Operator.outer (cleanState c) (cleanState d))) =
      Operator.outer (cleanState c) (cleanState d) := by
  rw [compute_outer, uncompute_outer_sum]

/-- Coherent computation also holds with arbitrary, possibly entangled spectator vectors. -/
theorem compute_with_spectator (R : Qudit) (v : Fin 2 → Fin 2 → R.state) :
    Operator.tensor (denote computeGates) (1 : Operator R)
      (∑ a, ∑ b, targetState a b (ZBasis 2 0) ⊗ₜ[ℂ] v a b) =
      ∑ a, ∑ b, targetState a b (ZBasis 2 (if a = 1 ∧ b = 1 then 1 else 0)) ⊗ₜ[ℂ] v a b := by
  simp only [map_sum, Operator.tensor_apply, one_apply_eq_self, compute_basis]

/-- The same branch amplitude is independent of every spectator and control amplitude. -/
theorem uncompute_with_spectator (R : Qudit) (v : Fin 2 → Fin 2 → R.state) (i : Fin 2) :
    Operator.tensor (uncomputeKraus i) (1 : Operator R)
      (∑ a, ∑ b, targetState a b (ZBasis 2 (if a = 1 ∧ b = 1 then 1 else 0)) ⊗ₜ[ℂ] v a b) =
      (Real.sqrt 2 : ℂ)⁻¹ • (∑ a, ∑ b, targetState a b (ZBasis 2 0) ⊗ₜ[ℂ] v a b) := by
  simp only [map_sum, Operator.tensor_apply, one_apply_eq_self, uncompute_basis,
    TensorProduct.smul_tmul', Finset.smul_sum]

end QuantumProgram.StoppingPower.TemporaryAnd
