/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Register.ComputationalBasis
public import FQFP.QuantumProgram.Circuit.Unitary

/-!
# Physical-wire semantics of the Shor oracle gate set

Bit zero is physical wire zero. Native gates act by permutations of whole memory words.
Their unitary extension on the computational basis preserves relative phases.
-/

@[expose] public section

open Qudit

namespace QuantumProgram.Shor

/-- Well-formed native gates on a register of physical width `n`. -/
inductive NativeGate (n : ℕ) where
  | x (target : Fin n)
  | cnot (control target : Fin n) (distinct : control ≠ target)
  | cswap (control left right : Fin n) (cl : control ≠ left) (cr : control ≠ right)
      (lr : left ≠ right)

namespace NativeGate

variable {n : ℕ}

/-- Value of a physical wire in little-endian memory. -/
def wireBit (w : BitVec n) (i : Fin n) : Bool := w.getLsbD i.val

/-- Flip a single physical wire. -/
def toggle (x : BitVec n) (i : Fin n) := x ^^^ BitVec.twoPow n i.val

/-- A toggle flips exactly its target bit. -/
theorem bit_toggle (x : BitVec n) (i j : Fin n) :
    wireBit (toggle x i) j = (wireBit x j ^^ decide (i = j)) := by
  simp [wireBit, toggle, Fin.ext_iff, eq_comm]

/-- Execute one native instruction on a packed computational basis label. -/
def eval : NativeGate n → BitVec n → BitVec n
  | .x t, w => toggle w t
  | .cnot c t _, w => if wireBit w c then toggle w t else w
  | .cswap c l r _ _ _, w =>
    if wireBit w c && (wireBit w l != wireBit w r) then toggle (toggle w l) r else w

/-- An enabled Fredkin swaps exactly its two target bits. -/
theorem cswap_bit (c l r : Fin n) (cl : c ≠ l) (cr : c ≠ r) (lr : l ≠ r)
    (x : BitVec n) (j : Fin n) :
    wireBit ((cswap c l r cl cr lr).eval x) j =
      wireBit x (if wireBit x c then Equiv.swap l r j else j) := by
  cases hc : wireBit x c with
  | false => simp [eval, hc]
  | true =>
    rcases eq_or_ne j l with rfl | hj
    · cases hl : wireBit x j <;> cases hr : wireBit x r <;>
        simp [eval, bit_toggle, hc, hl, hr, lr.symm]
    rcases eq_or_ne j r with rfl | hk
    · cases hl : wireBit x l <;> cases hr : wireBit x j <;>
        simp [eval, bit_toggle, hc, hl, hr, lr]
    simp only [eval, hc, Bool.true_and, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hj hk]
    split <;> simp [bit_toggle, hj.symm, hk.symm]

private theorem toggle_twice (x : BitVec n) (i : Fin n) : toggle (toggle x i) i = x := by
  simp [toggle, BitVec.xor_assoc]

/-- Each physical instruction is its own inverse. -/
theorem eval_involutive (g : NativeGate n) : Function.Involutive g.eval := by
  intro x
  cases g with
  | x t => exact toggle_twice x t
  | cnot c t h =>
    cases hc : wireBit x c <;> simp [eval, hc, bit_toggle, Ne.symm h, toggle_twice]
  | cswap c l r cl cr lr =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let j : Fin n := ⟨i, hi⟩
    change wireBit ((cswap c l r cl cr lr).eval ((cswap c l r cl cr lr).eval x)) j = wireBit x j
    have hc : wireBit ((cswap c l r cl cr lr).eval x) c = wireBit x c := by
      rw [cswap_bit, Equiv.swap_apply_of_ne_of_ne cl cr, ite_self]
    rw [cswap_bit, hc, cswap_bit]
    cases wireBit x c <;> simp

/-- Run gates in emission order. -/
def run (gs : List (NativeGate n)) (x : BitVec n) : BitVec n :=
  gs.foldl (fun w g => g.eval w) x

/-- Executing two concatenated blocks runs the left block first. -/
theorem run_append (gs hs : List (NativeGate n)) (w : BitVec n) :
    run (gs ++ hs) w = run hs (run gs w) := List.foldl_append

/-- Running a block immediately after its reverse restores the full input word. -/
theorem run_after_reverse (gs : List (NativeGate n)) (w : BitVec n) :
    run gs (run gs.reverse w) = w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.reverse_cons, run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [g.eval_involutive]
    exact ih w

/-- Wires charged a time step by a native instruction in the Shor cost model. -/
def chargedOperands : NativeGate n → (k : ℕ) × (Fin k ↪ Fin n)
  | .x _ => ⟨0, ⟨Fin.elim0, fun i => i.elim0⟩⟩
  | .cnot c t h => ⟨2, ⟨![c, t], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all⟩⟩
  | .cswap c l r hcl hcr hlr => ⟨3, ⟨![c, l, r], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all⟩⟩

/-- Physical gate lists act as permutations, including outside an arithmetic promise. -/
def permutation : List (NativeGate n) → Equiv.Perm (BitVec n)
  | [] => Equiv.refl _
  | g :: gs => (g.eval_involutive.toPerm _).trans (permutation gs)

theorem permutation_apply (gs : List (NativeGate n)) (x : BitVec n) :
    permutation gs x = run gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => exact ih (g.eval x)

/-- Computational basis indexed by packed little-endian wire values. -/
noncomputable abbrev wordBasis (x : BitVec n) := qubitWordBasis n x.toFin

/-- Pack a computational-basis index into a fixed-width word. -/
def packed : Fin (2 ^ n) ≃ BitVec n :=
  ⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩

/-- Exact unitary action of the physical gate sequence. -/
noncomputable def unitary (gs : List (NativeGate n)) :=
  (qubitWordBasis n).equiv (qubitWordBasis n) (packed.trans ((permutation gs).trans packed.symm))

theorem unitary_basis (gs : List (NativeGate n)) (x : BitVec n) :
    unitary gs (wordBasis x) = wordBasis (run gs x) := by
  rw [← permutation_apply]
  exact (qubitWordBasis n).equiv_apply_basis (qubitWordBasis n)
    (packed.trans ((permutation gs).trans packed.symm)) x.toFin

/-- A gate sequence implements a basis transition on an indexed family of promised inputs. -/
def MapsWords {ι : Type*} (gs : List (NativeGate n)) (input output : ι → BitVec n) : Prop :=
  ∀ i, run gs (input i) = output i

/-- Subroutines compose at their common intermediate register state. -/
theorem MapsWords.append {ι : Type*} {gs hs : List (NativeGate n)} {u v w : ι → BitVec n}
    (hg : MapsWords gs u v) (hh : MapsWords hs v w) : MapsWords (gs ++ hs) u w := by
  intro i
  change (gs ++ hs).foldl _ _ = _
  rw [List.foldl_append]
  exact (congrArg (run hs) (hg i)).trans (hh i)

end NativeGate
end QuantumProgram.Shor
