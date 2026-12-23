/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.SignedAction

/-! # A decision procedure for Clifford channel equality

Unsupported instructions give no answer. A positive answer ignores scalar phase and
must never be used to replace a circuit underneath a coherent control.
-/

@[expose] public section

open Qudit Qudit.PauliString

namespace QuantumProgram.CliffordT.Tableau

open Exact

variable {n : ℕ}

/-- The two Pauli generators on a wire, with true selecting Z. -/
def generator (i : Fin n) (z : Bool) : Row n :=
  if z then ⟨0, BitVec.twoPow n i.val, 0⟩ else ⟨BitVec.twoPow n i.val, 0, 0⟩

/-- Identify the initial rows with the tensor-product generators of the register algebra. -/
theorem generator_operator (i : Fin n) (z : Bool) :
    (generator i z).operator = PauliString.toOperator (singleSite i (if z then 3 else 1)) := by
  let p := generator i z
  let g := singleSite i (if z then 3 else 1)
  have entry (x y : Word n) (j : Fin n) :
      pauli (g j) (y j) (x j) =
        if shift p.x x j = y j then sign p.z[j.val] (x j) else 0 := by
    by_cases h : j = i
    · subst j
      simp only [g, singleSite, Function.update_self, p, generator, shift, bit, sign]
      cases z
      all_goals
        generalize x i = a
        generalize y i = b
        fin_cases a <;> fin_cases b <;> simp [pauli]
    · have h' : j.val ≠ i.val := fun e => h (Fin.ext e)
      cases z <;> simp [g, singleSite, p, generator, h, h', shift, bit, sign,
        show pauli 0 = 1 from rfl, Matrix.one_apply, eq_comm]
  apply (registerBasis (ZBasis 2) n).toBasis.ext
  intro x
  rw [PauliString.toOperator, Matrix.toLin_self, Finset.sum_eq_single (shift p.x x)]
  · simp only [OrthonormalBasis.coe_toBasis, basis, pauliString_apply]
    have hp : p.phase = 0 := by cases z <;> rfl
    change (powI p.phase * parity p.z x) • _ =
      (∏ j, pauli (g j) (shift p.x x j) (x j)) • _
    rw [hp]
    simp only [entry, ite_true, powI, Fin.val_zero, pow_zero, one_mul, parity]
    rfl
  · intro y _ h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (Ne.symm h)
    rw [pauliString_apply, Finset.prod_eq_zero (Finset.mem_univ j) (by
      exact (entry x y j).trans (ite_eq_right hj)), zero_smul]
  · simp

/-- Propagate a single stabilizer through a supported instruction sequence. -/
def propagate? (gs : List (Instruction n)) (p : Row n) : Option (Row n) :=
  (StraightLine.translate? lower gs).map fun ops => ops.foldl update p

/-- A computed image certifies the operator intertwining law. -/
theorem propagate?_sound {gs : List (Instruction n)} {p q : Row n}
    (h : propagate? gs p = some q) : denote gs * p.operator = q.operator * denote gs := by
  obtain ⟨ops, ho, rfl⟩ := Option.map_eq_some_iff.mp h
  exact propagate ho p

/-- Compare the signed images of both generators at every wire. -/
def checkChannel (gs hs : List (Instruction n)) : Option Bool := do
  let a ← StraightLine.translate? lower gs
  let b ← StraightLine.translate? lower hs
  return decide (∀ (i : Fin n) (z : Bool),
    a.foldl update (generator i z) = b.foldl update (generator i z))

/-- The checker is sound and complete whenever both lists lower to Clifford primitives. -/
theorem checkChannel_iff {gs hs : List (Instruction n)} {a b : List (Op n)}
    (ha : StraightLine.translate? lower gs = some a)
    (hb : StraightLine.translate? lower hs = some b) :
    checkChannel gs hs = some true ↔ (program gs).toChannel = (program hs).toChannel := by
  simp only [checkChannel, ha, hb, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    Option.some.injEq, decide_eq_true_eq]
  constructor
  · intro h
    have e (i : Fin n) (z : Bool) :
        (program gs).toChannel.toSuperoperator (PauliString.toOperator
          (singleSite i (if z then 3 else 1))) =
        (program hs).toChannel.toSuperoperator (PauliString.toOperator
          (singleSite i (if z then 3 else 1))) := by
      rw [← generator_operator, conjugate ha, conjugate hb, h]
    exact ((program gs).toChannel_eq_iff_pauliGenerators _).mpr
      ⟨fun i => e i false, fun i => e i true⟩
  · intro h i z
    apply Row.operator_injective
    rw [← conjugate ha, ← conjugate hb, h]

/-- Every positive result certifies equality on all inputs. -/
theorem checkChannel_sound {gs hs : List (Instruction n)}
    (h : checkChannel gs hs = some true) : (program gs).toChannel = (program hs).toChannel := by
  cases ha : StraightLine.translate? lower gs <;>
    cases hb : StraightLine.translate? lower hs <;>
      try solve | simp [checkChannel, ha, hb] at h
  exact (checkChannel_iff ha hb).mp h

end QuantumProgram.CliffordT.Tableau
