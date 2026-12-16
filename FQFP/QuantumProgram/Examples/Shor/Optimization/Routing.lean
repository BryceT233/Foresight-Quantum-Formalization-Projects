/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine.Pass
public import FQFP.QuantumProgram.Examples.Shor.ControlledModMul

/-!
# Certifying routing changes on a clean register

Start with a fixed enable, a variable for each work bit and false on all scratch wires.
A controlled swap with a known control simply moves expressions. Unknown controls are
retained as Boolean conditions, so interleaved arithmetic may stay in place. Comparing
all output expressions is a sufficient test for equality, including on scratch.
-/

@[expose] public section

namespace QuantumProgram.Shor

namespace NativeGate

variable {n : ℕ}

/-- An expression for one wire in a reversible circuit. -/
inductive WireExpr (n : ℕ) where
  | bit (b : Bool)
  | input (i : Fin n)
  | branch (c yes no : WireExpr n)
  deriving DecidableEq

namespace WireExpr

/-- Value of a symbolic wire on the original input word. -/
def value (w : BitVec n) : WireExpr n → Bool
  | .bit b => b
  | .input i => wireBit w i
  | .branch c t e => if value w c then value w t else value w e

/-- Fold known enables before forming a conditional expression. -/
def select : WireExpr n → WireExpr n → WireExpr n → WireExpr n
  | .bit true, t, _ => t
  | .bit false, _, e => e
  | c, t, e => .branch c t e

theorem value_select (w : BitVec n) (c t e : WireExpr n) :
    value w (select c t e) = if value w c then value w t else value w e := by
  cases c with
  | bit b => cases b <;> rfl
  | _ => rfl

/-- Symbolic simulation, one column per wire. -/
def step (v : Vector (WireExpr n) n) : NativeGate n → Vector (WireExpr n) n
  | .x t => v.set t.val (select v[t.val] (.bit false) (.bit true))
  | .cnot c t _ =>
    let flip := select v[t.val] (.bit false) (.bit true)
    v.set t.val (select v[c.val] flip v[t.val])
  | .cswap c l r _ _ _ =>
    (v.set l.val (select v[c.val] v[r.val] v[l.val])).set r.val
      (select v[c.val] v[l.val] v[r.val])

/-- Every symbolic output wire evaluates to its physical bit. -/
def Models (w : BitVec n) (v : Vector (WireExpr n) n) (x : BitVec n) : Prop :=
  ∀ i : Fin n, value w v[i.val] = wireBit x i

theorem Models.step {w x : BitVec n} {v : Vector (WireExpr n) n}
    (h : Models w v x) (g : NativeGate n) : Models w (WireExpr.step v g) (g.eval x) := by
  unfold Models at h
  intro i
  cases g with
  | x t =>
    by_cases hi : t = i
    · subst t
      simp only [WireExpr.step, Vector.getElem_set_self, value_select, value, h, eval, bit_toggle]
      cases wireBit x i <;> simp
    · simp [WireExpr.step, Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hi), h, eval, bit_toggle, hi]
  | cnot c t _ =>
    by_cases hi : t = i
    · subst t
      simp only [WireExpr.step, Vector.getElem_set_self, value_select, value, h, eval]
      cases hc : wireBit x c <;> cases ht : wireBit x i <;> simp [bit_toggle, ht]
    · simp only [WireExpr.step, Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hi), h, eval]
      split <;> simp [bit_toggle, hi]
  | cswap c l r _ _ lr =>
    rw [cswap_bit]
    rcases eq_or_ne i l with rfl | hl
    · simp only [WireExpr.step, Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne lr.symm),
        Vector.getElem_set_self, value_select, h]
      cases wireBit x c <;> simp
    rcases eq_or_ne i r with rfl | hr
    · simp only [WireExpr.step, Vector.getElem_set_self, value_select, h]
      cases wireBit x c <;> simp
    simp only [WireExpr.step, Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hr.symm),
      Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hl.symm), h,
      Equiv.swap_apply_of_ne_of_ne hl hr, ite_self]

theorem Models.run {w x : BitVec n} {v : Vector (WireExpr n) n}
    (h : Models w v x) (gs : List (NativeGate n)) :
    Models w (gs.foldl WireExpr.step v) (NativeGate.run gs x) := by
  induction gs generalizing v x with
  | nil => exact h
  | cons g gs ih => exact ih (h.step g)

end WireExpr

/-- Compute the output expressions for one enable and `width` arbitrary work bits. -/
def route (gs : List (NativeGate n)) (width : ℕ) (b : Bool) : Vector (WireExpr n) n :=
  gs.foldl WireExpr.step (Vector.ofFn fun i : Fin n =>
    if i.val = 0 then .bit b else if i.val ≤ width then .input i else .bit false)

/-- Equal symbolic outputs justify the same replacement before any common suffix. -/
theorem run_append_eq_of_route {gs hs : List (NativeGate n)} {width : ℕ}
    (h : ∀ b, route gs width b = route hs width b)
    (tail : List (NativeGate n)) (w : BitVec n) (hw : w.toNat < 2 ^ (width + 1)) :
    run (gs ++ tail) w = run (hs ++ tail) w := by
  have he (xs : List (NativeGate n)) :
      WireExpr.Models w (route xs width (w.getLsbD 0)) (run xs w) := by
    apply WireExpr.Models.run
    intro i
    rw [Vector.getElem_ofFn]
    split
    · rename_i hi
      change i.val = 0 at hi
      simp only [WireExpr.value, wireBit, hi]
    split
    · rfl
    · exact (Nat.testBit_lt_two_pow
        (hw.trans_le (Nat.pow_le_pow_right (by decide) (by lia : width + 1 ≤ i.val)))).symm
  have hg := he gs
  rw [h] at hg
  rw [run_append, run_append]
  apply congrArg (run tail)
  apply BitVec.eq_of_getLsbD_eq
  exact fun i hi => (hg ⟨i, hi⟩).symm.trans (he hs ⟨i, hi⟩)

/-- A replacement may assume that only the enable and the low work word are occupied. -/
def AgreesOnClean (width : ℕ) (gs hs : List (NativeGate n)) : Prop :=
  ∀ w : BitVec n, w.toNat < 2 ^ (width + 1) → run gs w = run hs w

/-- Try a candidate on a prefix. Reject it if either control branch has different symbolic
outputs. Keeping the unchanged suffix out of the comparison bounds the size of expressions. -/
def routePrefix (width stop : ℕ) (candidate : List (NativeGate n) → List (NativeGate n)) :
    Pass (List (NativeGate n)) (AgreesOnClean width) where
  run gs :=
    let xs := gs.take stop
    let ys := candidate xs
    if ∀ b, route ys width b = route xs width b then ys ++ gs.drop stop else gs
  sound gs := by
    intro w hw
    dsimp only
    split
    · rename_i h
      simpa only [List.take_append_drop] using run_append_eq_of_route h (gs.drop stop) w hw
    · rfl

/-- Count the controlled instructions charged by the Shor cost model. -/
def mainGateCount (gs : List (NativeGate n)) : ℕ :=
  gs.countP fun g => 0 < g.chargedOperands.1

end NativeGate

namespace ImplementsControlledModMul

variable {n N a : ℕ} {gs hs : List (NativeGate n)}

/-- Transfer a modular multiplier specification across a replacement on its legal inputs. -/
theorem of_run_eq (h : ImplementsControlledModMul gs N a)
    (he : ∀ (b : Bool) (x : Fin N),
      NativeGate.run hs (residueWord n b x) = NativeGate.run gs (residueWord n b x)) :
    ImplementsControlledModMul hs N a :=
  ⟨h.fits, fun b x => (he b x).trans (h.mapsWords b x)⟩

/-- Multipliers with the same contract agree on all coherent combinations of legal inputs. -/
theorem unitary_eq_on_residues (hg : ImplementsControlledModMul gs N a)
    (hh : ImplementsControlledModMul hs N a) (amp : Bool × Fin N → ℂ) :
    NativeGate.unitary gs (∑ i, amp i • NativeGate.wordBasis (residueWord n i.1 i.2)) =
    NativeGate.unitary hs (∑ i, amp i • NativeGate.wordBasis (residueWord n i.1 i.2)) := by
  simp only [map_sum, map_smul, hg.unitary_basis, hh.unitary_basis]

end ImplementsControlledModMul

end QuantumProgram.Shor
