/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for the field and coupling rotations in a first-order Ising slice.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Examples/TrotterTFIMTriple.lean
Qhl/Gate/Rx.lean
Qhl/Gate/Rzz.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.CQM.Qudit.State.Pure.Qubit
public import FQFP.CQM.Qudit.TensorPower
public import FQFP.QuantumProgram.Logic.Assertion.ExactExpectation
public import FQFP.QuantumProgram.Logic.Iteration.For
public import FQFP.QuantumProgram.Logic.Source.Unitary
public import FQFP.QuantumProgram.Circuit.Trotter
public import FQFP.QuantumProgram.Register.TensorPower

/-!
# Physical gates of the open transverse-field Ising chain

With `e` edges the register has `e + 1` sites. Each slice executes the transverse fields
in site order and then the Ising couplings in edge order. Its instruction list supplies
the unitary program, the Hoare command and the resource count.
-/

@[expose] public section

open CategoryTheory MonoidalCategory DaggerCategory Qudit NormedSpace

namespace QuantumProgram

noncomputable section

/-- Pauli X as a self-adjoint single-qubit Hamiltonian. -/
def pauliXHamiltonian : selfAdjoint (Operator Qubit) :=
  ⟨_, isSelfAdjoint_hom Qubit.isSelfAdjoint_pauliX⟩

/-- Pauli Z as a self-adjoint single-qubit Hamiltonian. -/
def pauliZHamiltonian : selfAdjoint (Operator Qubit) :=
  ⟨_, isSelfAdjoint_hom Qubit.isSelfAdjoint_pauliZ⟩

/-- The rotation `exp(-i θ X/2)` on one qubit. -/
def rx (θ : ℝ) : End Qubit :=
  (hamiltonianGate pauliXHamiltonian (θ / 2)).denoteEnd

instance (θ : ℝ) : IsUnitary (rx θ).asHom := by unfold rx; infer_instance

/-- The rotation `exp(-i θ Z/2)` on one qubit. -/
def rz (θ : ℝ) : End Qubit :=
  (hamiltonianGate pauliZHamiltonian (θ / 2)).denoteEnd

instance (θ : ℝ) : IsUnitary (rz θ).asHom := by unfold rz; infer_instance

/-- The longitudinal interaction is the tensor product of the two Pauli Z operators. -/
def pauliZZHamiltonian : selfAdjoint (Operator (Qubit ⊗ Qubit)) :=
  ⟨Operator.tensor pauliZHamiltonian.val pauliZHamiltonian.val, by
    change (TensorProduct.map pauliZHamiltonian.val pauliZHamiltonian.val).adjoint = _
    rw [TensorProduct.adjoint_map, ← LinearMap.star_eq_adjoint, pauliZHamiltonian.prop.star_eq]
    rfl⟩

private abbrev cnotOp : Operator (Qubit ⊗ Qubit) := Qubit.CNOT.hom

private theorem pauliZ_zero : pauliZHamiltonian.val (ZBasis 2 0) = ZBasis 2 0 := by
  change (matrixToEnd _).asHom (ZBasis 2 0) = _
  rw [matrixToEnd_apply_basis, Fin.sum_univ_two]
  simp

private theorem pauliZ_one : pauliZHamiltonian.val (ZBasis 2 1) = -ZBasis 2 1 := by
  change (matrixToEnd _).asHom (ZBasis 2 1) = _
  rw [matrixToEnd_apply_basis, Fin.sum_univ_two]
  simp

open scoped TensorProduct in
private theorem cnot_z :
    SemiconjBy cnotOp (Operator.oneTensorHom Qubit Qubit pauliZHamiltonian.val)
      pauliZZHamiltonian.val := by
  apply ((ZBasis 2).tensorProduct (ZBasis 2)).toBasis.ext
  rintro ⟨i, j⟩
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.tensorProduct_apply,
    mul_apply_eq_comp, Operator.oneTensorHom_apply]
  change Qubit.CNOT.hom _ = Operator.tensor pauliZHamiltonian.val pauliZHamiltonian.val
    (Qubit.CNOT.hom _)
  rw [Qubit.CNOT_basis, Operator.tensor_apply]
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ_zero, pauliZ_one, TensorProduct.tmul_neg, TensorProduct.neg_tmul,
      Qubit.CNOT_basis]

/-- Embedding a qubit Hamiltonian gate into a register embeds its exponential generator. -/
theorem liftHamiltonianGate_eq_exp {S : Qudit} (L : Operator Qubit →⋆ₐ[ℂ] Operator S)
    (P : selfAdjoint (Operator Qubit)) (c δ : ℝ) :
    L (hamiltonianGate (S := Qubit) P (2 * c * δ / 2)).toOperator =
      exp (((-Complex.I) * (δ : ℂ) * (c : ℂ)) • L P.val) := by
  let : NormedAlgebra ℚ (Operator Qubit) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Operator S) := .restrictScalars ℚ ℂ _
  change L (exp ((2 * c * δ / 2) • ((-Complex.I) • P.val))) = _
  rw [map_exp L L.toAlgHom.toLinearMap.continuous_of_finiteDimensional, ← Complex.coe_smul,
    smul_smul, map_smul]
  congr 2
  push_cast
  ring

/-- Computing parity, rotating its target, and uncomputing implements the ZZ exponential. -/
theorem cnot_rz_cnot_eq_exp_pauliZZ (c δ : ℝ) :
    Qubit.CNOT.hom * Operator.oneTensorHom Qubit Qubit (endAlgEquiv Qubit (rz (2 * c * δ))) *
        Qubit.CNOT.hom =
      exp (((-Complex.I) * (δ : ℂ) * (c : ℂ)) • pauliZZHamiltonian.val) := by
  let k := (-Complex.I) * (δ : ℂ) * (c : ℂ)
  let : NormedAlgebra ℚ (Operator (Qubit ⊗ Qubit)) := .restrictScalars ℚ ℂ _
  change cnotOp * Operator.oneTensorHom Qubit Qubit
    ((hamiltonianGate (S := Qubit) pauliZHamiltonian (2 * c * δ / 2)).toOperator) * cnotOp = _
  rw [liftHamiltonianGate_eq_exp (Operator.oneTensorHom Qubit Qubit) pauliZHamiltonian c δ,
    ((cnot_z.smul_right k).exp_right).eq, mul_assoc, Qubit.CNOT_mul_self, mul_one]

namespace IsingChain

variable {e : ℕ}

/-- One native rotation or a nearest-neighbor CNOT directed from left to right. -/
inductive Gate (e : ℕ) where
  /-- Rotate a site about the X axis. -/
  | rx (site : Fin (e + 1)) (angle : ℝ)
  /-- Rotate a site about the Z axis. -/
  | rz (site : Fin (e + 1)) (angle : ℝ)
  /-- Add the left endpoint bit to the right endpoint modulo two. -/
  | cnot (edge : Fin e)

/-- Ordered physical operands: a rotation site, or the control and target of a CNOT. -/
def Gate.operands : Gate e → (k : ℕ) × (Fin k ↪ Fin (e + 1))
  | .rx i _ | .rz i _ => ⟨1, ⟨fun _ => i, Function.injective_of_subsingleton _⟩⟩
  | .cnot j => ⟨2, ⟨fun k => ⟨j.val + k.val, by lia⟩, fun a b h =>
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩⟩

/-- The native semantics of each instruction on its ordered operand register. -/
def Gate.localProgram (g : Gate e) :
    UnitaryProgram (tensorMemory (fun _ : Fin g.operands.1 => Qubit)) :=
  match g with
  | .rx _ θ => .gate (.left .whole) (QuantumProgram.rx θ)
  | .rz _ θ => .gate (.left .whole) (QuantumProgram.rz θ)
  | .cnot _ => .liftGateHom (firstPairOp Qubit 0) Qubit.CNOT

/-- Lift the native operation to the chain at its ordered operands. -/
def Gate.program (g : Gate e) : UnitaryProgram (tensorCopies Qubit (e + 1)) :=
  .liftGate (orderedLift (fun _ => Qubit) g.operands.2) g.localProgram.denoteEnd

/-- The X rotation acts by the physical single-site operator. -/
theorem Gate.toOperator_rx (i : Fin (e + 1)) (θ : ℝ) :
    (Gate.rx i θ).program.toOperator = siteOp Qubit e i (endAlgEquiv _ (QuantumProgram.rx θ)) := by
  rw [siteOp_eq_register_site]
  exact orderedLift_site (fun _ => Qubit) (Gate.rx i θ).operands.2 (0 : Fin 1) _

/-- The Z rotation acts by the physical single-site operator. -/
theorem Gate.toOperator_rz (i : Fin (e + 1)) (θ : ℝ) :
    (Gate.rz i θ).program.toOperator = siteOp Qubit e i (endAlgEquiv _ (QuantumProgram.rz θ)) := by
  rw [siteOp_eq_register_site]
  exact orderedLift_site (fun _ => Qubit) (Gate.rz i θ).operands.2 (0 : Fin 1) _

/-- CNOT acts by the adjacent-pair operator, with the control on the left. -/
theorem Gate.toOperator_cnot (j : Fin e) :
    (Gate.cnot j).program.toOperator = adjacentOp Qubit e j Qubit.CNOT.hom := by
  exact orderedLift_adjacentOp (Gate.cnot j).operands.2 j
    (Fin.ext (Nat.add_zero _)) rfl Qubit.CNOT.hom

/-- Emit the compute-rotate-uncompute implementation of an edge rotation. -/
def edgeGates (j : Fin e) (θ : ℝ) : List (Gate e) :=
  [.cnot j, .rz j.succ θ, .cnot j]

/-- All transverse-field rotations in site order. -/
def fieldGates (h : Fin (e + 1) → ℝ) (δ : ℝ) : List (Gate e) :=
  List.ofFn (fun i => .rx i (2 * h i * δ))

/-- All parity rotations in edge order. -/
def interactionGates (J : Fin e → ℝ) (δ : ℝ) : List (Gate e) :=
  (List.ofFn (fun j => edgeGates j (2 * J j * δ))).flatten

/-- One Lie–Trotter slice, with signed coefficients and the physical half-angle convention. -/
def slice (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (δ : ℝ) : List (Gate e) :=
  fieldGates h δ ++ interactionGates J δ

/-- The physical instructions for `r` equal steps over time `t`. -/
def circuit (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t : ℝ) (r : ℕ) : List (Gate e) :=
  (List.replicate r (slice h J (t / r))).flatten

/-- Execute a physical instruction list in order. -/
def program (gs : List (Gate e)) : UnitaryProgram (tensorCopies Qubit (e + 1)) :=
  .sequence (gs.map Gate.program)

/-- Later instructions multiply on the left. -/
theorem toOperator_append (xs ys : List (Gate e)) :
    (program (xs ++ ys)).toOperator =
      (program ys).toOperator * (program xs).toOperator :=
  StraightLine.denote_append Gate.program xs ys

/-- Interpreting a repeated instruction list raises its operator to the same power. -/
theorem toOperator_replicate (k : ℕ) (gs : List (Gate e)) :
    (program (List.replicate k gs).flatten).toOperator = (program gs).toOperator ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, toOperator_append, ih, pow_succ]

variable {Store : Type*}

/-- Execute the instruction with its physical operand register in the command language. -/
def Gate.command (g : Gate e) : Command Store (Fin (e + 1)) (tensorCopies Qubit (e + 1)) :=
  .checkedGlobalUnitary (fun _ => g.operands.2) (fun _ _ => g.program)

/-- A native gate preserves the classical condition and pulls back the final effect. -/
theorem Gate.sourceDeriv_command (g : Gate e) (A : Assertion Store (tensorCopies Qubit (e + 1)))
    (φ : Store → Prop) :
    SourceDerivTot (.ofEffect (A.channelPre fun _ => g.program.toChannel) φ) g.command
      (.ofEffect A φ) := by
  unfold Gate.command
  apply SourceDerivTot.unitary_of_le _ _ (fun _ h => h) (fun _ _ => g.operands.2.injective)
  intro σ _
  simp [Assertion.channelPre, Assertion.unitaryPre, g.operands.2.injective]

/-- Execute exactly the native instructions in the list being costed. -/
def command (gs : List (Gate e)) : Command Store (Fin (e + 1)) (tensorCopies Qubit (e + 1)) :=
  .forList gs Gate.command

/-- The total Hoare precondition of the native list pulls any final effect through its channel. -/
theorem derivTot_command (gs : List (Gate e)) (A : Assertion Store (tensorCopies Qubit (e + 1))) :
    DerivTot (A.channelPre fun _ => (program gs).toChannel) (command gs) A := by
  let pre (g : Gate e) (B : Assertion Store (tensorCopies Qubit (e + 1))) :=
    B.channelPre fun _ => g.program.toChannel
  have hgate (g : Gate e) (B : Assertion Store (tensorCopies Qubit (e + 1))) :
      DerivTot (pre g B) g.command B := by
    simpa only [CQAssertion.toAssn_ofEffect_true] using
      (g.sourceDeriv_command B (fun _ => True)).toDerivTot
  have hpre : gs.foldr pre A = A.channelPre fun _ => (program gs).toChannel :=
    StraightLine.foldr_channelPre Gate.program gs A
  rw [← hpre]
  exact DerivTot.forList hgate gs A

/-- For every weighted input the command has exactly the native circuit's post-expectation. -/
theorem postH_command (gs : List (Gate e)) (A : Assertion Store (tensorCopies Qubit (e + 1)))
    (s : CQState Store (tensorCopies Qubit (e + 1))) :
    (Configuration.mk (some (command gs)) s).PostH A.toPositive =
      ENNReal.ofReal ((s.map (program gs).toChannel).expectation (A s.store)) := by
  rw [PostH_eq_of_complement (derivTot_command gs A).sound
    (by rw [← Assertion.channelPre_compl]; exact (derivTot_command gs A.compl).sound)]
  exact congrArg (fun z : ℂ => ENNReal.ofReal z.re)
    ((program gs).toChannel.toCPMap.trace_dual s.op (A s.store))

/-- A terminal Born test on a normalized input reads the native circuit's outcome probability. -/
theorem postH_command_probability {ι : Type*} [Fintype ι] (gs : List (Gate e))
    (M : POVM (tensorCopies Qubit (e + 1)) ι) (ρ : Density (tensorCopies Qubit (e + 1)))
    (i : ι) (σ : Store) :
    let c := Configuration.mk (some (command gs)) ⟨σ, ρ.op, ρ.positive⟩
    (c.PostH ⟨fun _ => M.op i, fun _ => M.positive i⟩).toReal =
      M.probability (ρ.map (program gs).denoteHom) i := by
  intro c
  let A : Assertion Store (tensorCopies Qubit (e + 1)) :=
    fun _ => ⟨M.op i, M.op_nonneg i, M.op_le_one i⟩
  have he : c.PostH ⟨fun _ => M.op i, fun _ => M.positive i⟩ =
      ENNReal.ofReal (M.probability (ρ.map (program gs).denoteHom) i) :=
    postH_command gs A ⟨σ, ρ.op, ρ.positive⟩
  exact (congrArg ENNReal.toReal he).trans (ENNReal.toReal_ofReal (M.probability_nonneg _ _))

end IsingChain

end

end QuantumProgram
