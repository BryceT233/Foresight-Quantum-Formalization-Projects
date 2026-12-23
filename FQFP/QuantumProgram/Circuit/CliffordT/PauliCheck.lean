/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Frame
public import FQFP.QuantumProgram.Circuit.PauliString.Tomography

/-! # From Pauli words to executable signed checks -/

@[expose] public section

open Qudit

namespace QuantumProgram.CliffordT.Tableau

open Exact

variable {n : ℕ}

namespace Check

open Qudit.PauliString

/-- Pack site predicates into a little-endian support vector. -/
def mask (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)

private theorem mask_bit (f : Fin n → Bool) (i : Fin n) : (mask f)[i.val] = f i := by
  simp only [← BitVec.getLsbD_eq_getElem, mask, BitVec.getLsbD_cast,
    BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp)]
  simp

/-- Pack an unsigned tensor-product observable. Labels 0, 1, 2 and 3 stand
for I, X, Y and Z respectively. -/
def ofWord (g : Fin n → Fin 4) : Check n :=
  ⟨mask (fun i => g i == 1 || g i == 2), mask (fun i => g i == 2 || g i == 3), false⟩

private theorem phase_prod (f : Fin n → Fin 4) :
    powI (∑ i, f i) = ∏ i, powI (f i) := by
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp [powI]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, powI_add, ih]

/-- The measured observable is exactly the library's Pauli tensor product,
including the powers of i contributed by multiple Y factors. -/
theorem observable_ofWord (g : Fin n → Fin 4) :
    (ofWord g).observable = PauliString.observable g := by
  let a := ofWord g
  let f := fun i : Fin n => if a.z[i.val] && a.x[i.val] then (1 : Fin 4) else 0
  have entry (x y : Word n) (i : Fin n) :
      pauli (g i) (y i) (x i) =
        if shift a.x x i = y i then powI (f i) * sign a.z[i.val] (x i) else 0 := by
    simp only [f, a, ofWord, shift, mask_bit]
    generalize g i = k
    generalize x i = u
    generalize y i = v
    fin_cases k <;> fin_cases u <;> fin_cases v <;> simp [pauli, sign, bit, powI]
  apply Subtype.ext
  rw [PauliString.observable_val]
  change (a.row false).operator = _
  apply (registerBasis (ZBasis 2) n).toBasis.ext
  intro x
  rw [PauliString.toOperator, Matrix.toLin_self, Finset.sum_eq_single (shift a.x x)]
  · have he : (a.row false).phase = ∑ i, f i := by
      change a.yPhase + 0 = a.yPhase
      exact add_zero _
    simp only [OrthonormalBasis.coe_toBasis, basis, he, phase_prod, pauliString_apply,
      entry, ite_true, Finset.prod_mul_distrib, parity]
    rfl
  · intro y _ h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm h)
    rw [pauliString_apply, Finset.prod_eq_zero (Finset.mem_univ i)
      ((entry x y i).trans (ite_eq_right hi)), zero_smul]
  · simp

end Check

end QuantumProgram.CliffordT.Tableau
