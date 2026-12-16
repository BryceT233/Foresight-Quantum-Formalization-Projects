/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.Shor.NativeGate

/-!
# Checking native circuits on several basis inputs at once

Column `j` stores physical wire `j` for all input words. Bitwise operations execute
one gate on every lane. The lane theorem relates this evaluation to the scalar semantics.
-/

@[expose] public section

namespace QuantumProgram.Shor.NativeGate

variable {n k : ℕ}

/-- Transpose a family of basis words into one packed column per physical wire. -/
def columns (f : Fin k → BitVec n) : Vector (BitVec k) n :=
  Vector.ofFn fun i =>
    (BitVec.ofBoolListLE (List.ofFn fun j => wireBit (f j) i)).cast (by simp)

/-- The physical bits seen by a single lane. -/
def MatchesLane (v : Vector (BitVec k) n) (j : Fin k) (w : BitVec n) : Prop :=
  ∀ i : Fin n, v[i.val].getLsbD j.val = wireBit w i

/-- Reading a lane after transposition recovers the original basis word. -/
theorem columns_matchesLane (f : Fin k → BitVec n) (j : Fin k) :
    MatchesLane (columns f) j (f j) := by
  intro i
  simp only [columns, Vector.getElem_ofFn, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp)]
  simp

/-- Apply a physical gate independently to every packed column lane. -/
def evalColumns (g : NativeGate n) (v : Vector (BitVec k) n) : Vector (BitVec k) n :=
  match g with
  | .x t => v.set t.val (~~~v[t.val])
  | .cnot c t _ => v.set t.val (v[t.val] ^^^ v[c.val])
  | .cswap c l r _ _ _ =>
    let change := v[c.val] &&& (v[l.val] ^^^ v[r.val])
    (v.set l.val (v[l.val] ^^^ change)).set r.val (v[r.val] ^^^ change)

/-- Packed evaluation of one gate agrees with its scalar action on each lane. -/
theorem MatchesLane.step {v : Vector (BitVec k) n} {j : Fin k} {w : BitVec n}
    (h : MatchesLane v j w) (g : NativeGate n) : MatchesLane (evalColumns g v) j (g.eval w) := by
  unfold MatchesLane at h
  intro i
  cases g with
  | x t =>
    by_cases hi : t = i
    · subst t
      simp only [evalColumns, Vector.getElem_set_self, BitVec.getLsbD_not, j.isLt,
        decide_true, Bool.true_and, h, eval, bit_toggle, Bool.xor_true]
    · simp only [evalColumns, Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hi), h, eval,
        bit_toggle, hi, decide_false, Bool.xor_false]
  | cnot c t _ =>
    by_cases hi : t = i
    · subst t
      simp only [evalColumns, Vector.getElem_set_self, BitVec.getLsbD_xor, h, eval]
      cases hc : wireBit w c <;> simp [bit_toggle]
    · simp only [evalColumns, Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hi), h, eval]
      split <;> simp [bit_toggle, hi]
  | cswap c l r cl cr lr =>
    rw [cswap_bit]
    rcases eq_or_ne i l with rfl | hl
    · simp only [evalColumns, Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne lr.symm),
        Vector.getElem_set_self, BitVec.getLsbD_xor, BitVec.getLsbD_and, h]
      cases wireBit w c <;> simp
    rcases eq_or_ne i r with rfl | hr
    · simp only [evalColumns, Vector.getElem_set_self, BitVec.getLsbD_xor, BitVec.getLsbD_and, h]
      cases wireBit w c <;> simp
      cases wireBit w i <;> simp
    simp only [evalColumns, Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hr.symm),
      Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hl.symm), h,
      Equiv.swap_apply_of_ne_of_ne hl hr, ite_self]

/-- A lane follows the corresponding physical word through an entire circuit. -/
theorem MatchesLane.run {v : Vector (BitVec k) n} {j : Fin k} {w : BitVec n}
    (h : MatchesLane v j w) (gs : List (NativeGate n)) :
    MatchesLane (gs.foldl (fun cols g => evalColumns g cols) v) j (NativeGate.run gs w) := by
  induction gs generalizing v w with
  | nil => exact h
  | cons g gs ih => exact ih (h.step g)

/-- Equality of evaluated columns certifies every scalar execution. -/
theorem mapsWords_of_columns (gs : List (NativeGate n)) (u v : Fin k → BitVec n)
    (h : gs.foldl (fun cols g => evalColumns g cols) (columns u) = columns v) :
    MapsWords gs u v := by
  intro j
  have hv := (columns_matchesLane u j).run gs
  rw [h] at hv
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (hv ⟨i, hi⟩).symm.trans (columns_matchesLane v j ⟨i, hi⟩)

end QuantumProgram.Shor.NativeGate
