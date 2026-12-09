/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.StraightLine
public import FQFP.QuantumProgram.Circuit.Parametric.MultiControl

/-!
# Exact gate identities on ordered Clifford+T registers
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit

namespace QuantumProgram.CliffordT

variable {n : ℕ}

private theorem swap_local_mul_self :
    (Gate.swap.program.toOperator * Gate.swap.program.toOperator) = 1 := by
  apply (registerBasis (ZBasis 2) 2).toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, one_apply_eq_self,
    registerBasis_apply]
  rw [Gate.program, UnitaryProgram.permuteSites_productState,
    UnitaryProgram.permuteSites_productState]
  simp [Function.comp_def]

/-- CNOT cancels on the same ordered pair of wires. -/
theorem cnot_mul_self (r : Fin 2 ↪ Fin n) :
    (Instruction.mk .cnot r).program.toOperator * (Instruction.mk .cnot r).program.toOperator = 1 :=
  map_mul_eq_one (orderedLift (fun _ => Qubit) r)
    (map_mul_eq_one (firstPairOp Qubit 0) Qubit.CNOT_mul_self)

/-- Conjugating a target Z by its CNOT gives a Z on each of the two operands. -/
theorem denote_cnot_target_z_cnot (r : Fin 2 ↪ Fin n) :
    denote [⟨.cnot, r⟩, ⟨.z, Parametric.targetWire r⟩, ⟨.cnot, r⟩] =
      denote [⟨.z, Parametric.controlWire r⟩, ⟨.z, Parametric.targetWire r⟩] := by
  have hz (w : Fin 1 ↪ Fin n) :
      (Parametric.Instruction.phaseGate (.radians Real.pi) w).program.toOperator =
      (Instruction.mk .z w).program.toOperator := by
    change StraightLine.singleSiteLift (fun _ => Qubit) w (Qubit.phaseShift Real.pi) = _
    rw [Qubit.phaseShift_pi]
    rfl
  have hc : (Parametric.Instruction.cnot r).program.toOperator =
      (Instruction.mk .cnot r).program.toOperator := rfl
  simpa only [denote_cons, denote_nil, Parametric.denote, StraightLine.denote_cons,
    StraightLine.denote_nil, one_mul, hz, hc] using
      Parametric.denote_cnot_target_z_cnot r (.radians Real.pi) Qubit.phaseShift_pi

/-- SWAP cancels on the same ordered pair of wires. -/
theorem swap_mul_self (r : Fin 2 ↪ Fin n) :
    (Instruction.mk .swap r).program.toOperator * (Instruction.mk .swap r).program.toOperator = 1 :=
  map_mul_eq_one (orderedLift (fun _ => Qubit) r) swap_local_mul_self

/-- The native SWAP implements tensor symmetry on its ordered pair of wires. -/
theorem toOperator_swap (r : Fin 2 ↪ Fin n) :
    (Instruction.mk .swap r).program.toOperator = Parametric.wireSwapOperator r := by
  change orderedLift (fun _ => Qubit) r Gate.swap.program.toOperator = _
  apply congrArg (orderedLift (fun _ => Qubit) r)
  apply (registerBasis (ZBasis 2) 2).toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis, registerBasis_apply, Gate.program,
    UnitaryProgram.permuteSites_productState]
  rfl

/-- Toffoli cancels on the same ordered triple by coherent control of the CNOT square law. -/
theorem toffoli_mul_self (r : Fin 3 ↪ Fin n) :
    (Instruction.mk .toffoli r).program.toOperator *
      (Instruction.mk .toffoli r).program.toOperator = 1 := by
  have hc : Qubit.controlled Qubit.CNOT ≫ Qubit.controlled Qubit.CNOT = 𝟙 _ := by
    rw [Qubit.controlled_comp, Qubit.CNOT_comp_self, Qubit.controlled_id]
  exact map_mul_eq_one (orderedLift (fun _ => Qubit) r)
    (map_mul_eq_one (tripleOperatorEquiv Qubit) (congrArg Hom.hom hc))

/-- Recognize the common one-wire phase family of Z, S and T. -/
def Instruction.diagonalWire? : Instruction n → Option (Fin 1 ↪ Fin n)
  | ⟨.z, r⟩ | ⟨.s, r⟩ | ⟨.t, r⟩ => some r
  | _ => none

private theorem exists_phaseShift_of_diagonalWire {g : Instruction n} {r : Fin 1 ↪ Fin n}
    (h : g.diagonalWire? = some r) :
    ∃ a, g.program.toOperator = StraightLine.singleSiteLift (fun _ => Qubit) r
      (Qubit.phaseShift a) := by
  obtain ⟨gate, s⟩ := g
  cases gate <;> simp only [Instruction.diagonalWire?, Option.some.injEq, reduceCtorEq] at h
  all_goals subst r
  · exact ⟨Real.pi, by rw [Qubit.phaseShift_pi]; rfl⟩
  · exact ⟨Real.pi / 2, rfl⟩
  · exact ⟨Real.pi / 4, rfl⟩

/-- A CNOT commutes with Z, S and T on its control wire. -/
theorem commute_cnot_of_diagonalWire {g : Instruction n} (r : Fin 2 ↪ Fin n)
    (h : g.diagonalWire? = some (Parametric.controlWire r)) :
    Commute (Instruction.mk .cnot r).program.toOperator g.program.toOperator := by
  obtain ⟨a, ha⟩ := exists_phaseShift_of_diagonalWire h
  rw [ha]
  exact Parametric.commute_cnot_control_phase r a

/-- Commutation test allowing shared CNOT controls and targets. -/
def Instruction.cnotCanPass (g h : Instruction n) : Bool :=
  decide (g.Disjoint h) || match g, h with
    | ⟨.cnot, r⟩, ⟨.cnot, s⟩ => decide (r 0 ≠ s 1 ∧ s 0 ≠ r 1)
    | _, _ => false

/-- The extended CNOT scan is exact on the whole memory. -/
theorem Instruction.commute_of_cnotCanPass {g h : Instruction n}
    (pass : g.cnotCanPass h = true) :
    Commute g.program.toOperator h.program.toOperator := by
  rcases Bool.or_eq_true_iff.mp pass with hd | hc
  · exact (of_decide_eq_true hd : g.Disjoint h).commute
  · obtain ⟨g, r⟩ := g
    obtain ⟨gate, s⟩ := h
    cases g <;> cases gate <;> simp only [Bool.false_eq_true] at hc
    exact Parametric.commute_cnot_cnot r s (of_decide_eq_true hc).1
      (of_decide_eq_true hc).2

/-- Include target X and control phases in the exchanges available to the native scan. -/
def Instruction.canPass (g h : Instruction n) : Bool :=
  g.cnotCanPass h || match g, h with
    | ⟨.cnot, r⟩, ⟨.x, s⟩ | ⟨.x, s⟩, ⟨.cnot, r⟩ => decide (s = Parametric.targetWire r)
    | ⟨.cnot, r⟩, p | p, ⟨.cnot, r⟩ => p.diagonalWire? == some (Parametric.controlWire r)
    | p, q => match p.diagonalWire?, q.diagonalWire? with
      | some r, some s => decide (r = s)
      | _, _ => false

private theorem commute_target_x (r : Fin 2 ↪ Fin n) :
    Commute (Instruction.mk .cnot r).program.toOperator
      (Instruction.mk .x (Parametric.targetWire r)).program.toOperator := by
  change Commute _ (StraightLine.singleSiteLift (fun _ => Qubit) _ Qubit.pauliX)
  rw [show StraightLine.singleSiteLift (fun _ => Qubit) (Parametric.targetWire r) Qubit.pauliX =
    _ from orderedLift_site (fun _ => Qubit) (Parametric.targetWire r) 0 Qubit.pauliX.asHom.hom]
  exact Parametric.commute_cnot_target_x r

/-- Every instruction skipped by the native scan commutes exactly with the moving gate. -/
theorem Instruction.commute_of_canPass {g h : Instruction n} (pass : g.canPass h = true) :
    Commute g.program.toOperator h.program.toOperator := by
  rcases Bool.or_eq_true_iff.mp pass with hc | hs
  · exact commute_of_cnotCanPass hc
  · split at hs
    · obtain rfl := of_decide_eq_true hs
      exact commute_target_x _
    · obtain rfl := of_decide_eq_true hs
      exact (commute_target_x _).symm
    · exact commute_cnot_of_diagonalWire _ (eq_of_beq hs)
    · exact (commute_cnot_of_diagonalWire _ (eq_of_beq hs)).symm
    · split at hs
      · rename_i r s hr ht
        obtain rfl := of_decide_eq_true hs
        obtain ⟨a, ha⟩ := exists_phaseShift_of_diagonalWire hr
        obtain ⟨b, hb⟩ := exists_phaseShift_of_diagonalWire ht
        rw [ha, hb]
        exact (Qubit.phaseShift_commute a b).map _
      · contradiction

end QuantumProgram.CliffordT
