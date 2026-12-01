/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.StraightLine

/-!
# Exact gate identities on ordered Clifford+T registers
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit

namespace QuantumProgram.CliffordT

variable {n : ℕ}

private theorem cnot_comp_self : Qubit.CNOT ≫ Qubit.CNOT = 𝟙 _ := by
  apply hom_ext
  apply ((ZBasis 2).tensorProduct (ZBasis 2)).toBasis.ext
  rintro ⟨a, b⟩
  simp only [hom_comp, LinearMap.comp_apply, hom_id, LinearMap.id_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.tensorProduct_apply]
  rw [Qubit.CNOT_basis, Qubit.CNOT_basis]
  fin_cases a <;> fin_cases b <;> rfl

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
    (map_mul_eq_one (tensorPowerMemoryEquiv Qubit 1) (congrArg Hom.hom cnot_comp_self))

/-- SWAP cancels on the same ordered pair of wires. -/
theorem swap_mul_self (r : Fin 2 ↪ Fin n) :
    (Instruction.mk .swap r).program.toOperator * (Instruction.mk .swap r).program.toOperator = 1 :=
  map_mul_eq_one (orderedLift (fun _ => Qubit) r) swap_local_mul_self

/-- Toffoli cancels on the same ordered triple by coherent control of the CNOT square law. -/
theorem toffoli_mul_self (r : Fin 3 ↪ Fin n) :
    (Instruction.mk .toffoli r).program.toOperator *
      (Instruction.mk .toffoli r).program.toOperator = 1 := by
  have hc : Qubit.controlled Qubit.CNOT ≫ Qubit.controlled Qubit.CNOT = 𝟙 _ := by
    rw [Qubit.controlled_comp, cnot_comp_self, Qubit.controlled_id]
  exact map_mul_eq_one (orderedLift (fun _ => Qubit) r)
    (map_mul_eq_one (tensorPowerMemoryEquiv Qubit 2) (congrArg Hom.hom hc))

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

/-- A square search may pass disjoint instructions and diagonal instructions on the same wire. -/
def Instruction.canPass (g h : Instruction n) : Bool :=
  decide (g.Disjoint h) || match g.diagonalWire?, h.diagonalWire? with
    | some r, some s => decide (r = s)
    | _, _ => false

/-- Every instruction skipped by the native scan commutes exactly with the moving gate. -/
theorem Instruction.commute_of_canPass {g h : Instruction n} (pass : g.canPass h = true) :
    Commute g.program.toOperator h.program.toOperator := by
  rcases Bool.or_eq_true_iff.mp pass with hd | hs
  · exact (of_decide_eq_true hd : g.Disjoint h).commute
  · split at hs
    · rename_i r s hr ht
      obtain rfl := of_decide_eq_true hs
      obtain ⟨a, ha⟩ := exists_phaseShift_of_diagonalWire hr
      obtain ⟨b, hb⟩ := exists_phaseShift_of_diagonalWire ht
      rw [ha, hb]
      exact (Qubit.phaseShift_commute a b).map _
    · contradiction

end QuantumProgram.CliffordT
