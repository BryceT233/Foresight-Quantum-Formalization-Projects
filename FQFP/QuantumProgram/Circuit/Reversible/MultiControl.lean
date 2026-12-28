/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/MultiControlledNotDirtyCascade.lean: sandwich a cascade between two Toffolis.
AxQM/Concrete/MultiControlledNotBorrowedMcNot.lean: repeat the inner cascade to restore work bits.
AxQM/Concrete/MultiControlledNotSplit.lean: alternate two smaller blocks to cancel the dirty bit.
AxQM/Core/SplitMcNotOnBlock.lean: split the controls and borrow from the opposite half.
Here each placement is injective by construction and the list runs in execution order.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Reversible.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Reversible multi-controlled NOT with one borrowed bit

Barenco et al., *Elementary gates for quantum computation*, Lemmas 7.2 and 7.3.
All gates in the generated list are Toffolis. A cascade toggles its target correctly
but may corrupt the borrowed wires. Repeating the inner cascade restores them.
Splitting the controls lets each half lend its idle wires to the other.
-/

public section

namespace QuantumProgram.Reversible

variable {n : ℕ}

/-- Multiply the selected bits in the field of two elements. -/
@[expose] def controlBit (cs : List (Fin n)) (x : Fin n → Fin 2) : Fin 2 :=
  (cs.map x).prod

theorem controlBit_cons (c : Fin n) (cs : List (Fin n)) (x : Fin n → Fin 2) :
    controlBit (c :: cs) x = x c * controlBit cs x := by simp [controlBit]

theorem controlBit_append (cs ds : List (Fin n)) (x : Fin n → Fin 2) :
    controlBit (cs ++ ds) x = controlBit cs x * controlBit ds x := by simp [controlBit]

theorem controlBit_eq_one_iff (cs : List (Fin n)) (x : Fin n → Fin 2) :
    controlBit cs x = 1 ↔ ∀ i ∈ cs, x i = 1 := by
  induction cs with
  | nil => simp [controlBit]
  | cons c cs ih =>
    rw [controlBit_cons, List.forall_mem_cons, ← ih]
    exact (by decide : ∀ a b : Fin 2, a * b = 1 ↔ a = 1 ∧ b = 1) _ _

private abbrev execute (gs : List (Fin 3 ↪ Fin n)) := run toffoli gs

private def flip (t : Fin n) (b : Fin 2) (x : Fin n → Fin 2) :=
  Function.update x t (b + x t)

private def gate (a c t : Fin n) (hac : a ≠ c) (hta : t ≠ a) (htc : t ≠ c) :
    Fin 3 ↪ Fin n :=
  ⟨![a, c, t], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hac, Ne.symm hta, Ne.symm htc]⟩

open scoped Fin.CommRing in
private theorem toffoli_involutive (g : Fin 3 ↪ Fin n) : Function.Involutive (toffoli g) := by
  intro x
  simp only [toffoli, Function.update_of_ne (g.injective.ne (by decide : (0 : Fin 3) ≠ 2)),
    Function.update_of_ne (g.injective.ne (by decide : (1 : Fin 3) ≠ 2)),
    Function.update_self, Function.update_idem, CharTwo.add_cancel_left, Function.update_eq_self]

/-- A wire which is neither read nor changed. -/
private structure Idle (f : (Fin n → Fin 2) → Fin n → Fin 2) (w : Fin n) : Prop where
  fixed (x) : f x w = x w
  pass (x) (v) : f (Function.update x w v) = Function.update (f x) w v

private theorem Idle.comp {f g : (Fin n → Fin 2) → Fin n → Fin 2} {w : Fin n}
    (hf : Idle f w) (hg : Idle g w) : Idle (fun x => f (g x)) w :=
  ⟨fun x => (hf.fixed _).trans (hg.fixed x), fun x v => by rw [hg.pass, hf.pass]⟩

private theorem idle_flip {w t : Fin n} {cs : List (Fin n)} (hwt : w ≠ t) (hw : w ∉ cs) :
    Idle (fun x => flip t (controlBit cs x) x) w := by
  refine ⟨fun x => Function.update_of_ne hwt .., fun x v => ?_⟩
  have he : cs.map (Function.update x w v) = cs.map x := List.map_congr_left fun i hi =>
    Function.update_of_ne (show i ≠ w from fun h => hw (h ▸ hi)) ..
  simp only [flip, controlBit, he, Function.update_of_ne hwt.symm]
  rw [Function.update_comm hwt]

private theorem Idle.flip {f : (Fin n → Fin 2) → Fin n → Fin 2} {w : Fin n}
    (h : Idle f w) (x : Fin n → Fin 2) (b : Fin 2) :
    f (flip w b x) = flip w b (f x) := by
  rw [Reversible.flip, Reversible.flip, h.pass, h.fixed]

open scoped Fin.CommRing in
/-- The two toggles cancel the initial bit on `a`. Only its change under `f` contributes. -/
private theorem sandwich {f : (Fin n → Fin 2) → Fin n → Fin 2} {a t : Fin n}
    {cs : List (Fin n)} {delta : (Fin n → Fin 2) → Fin 2} (hta : t ≠ a) (ht : t ∉ cs)
    (hf : Idle f t) (hc : ∀ i ∈ cs, ∀ x, f x i = x i)
    (ha : ∀ x, f x a = delta x + x a) (x : Fin n → Fin 2) :
    let T := fun y : Fin n → Fin 2 => flip t (y a * controlBit cs y) y
    T (f (T x)) = flip t (delta x * controlBit cs x) (f x) := by
  have he (b) : controlBit cs (flip t b (f x)) = controlBit cs x := by
    refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
    have hi' : i ≠ t := fun h => ht (h ▸ hi)
    rw [flip, Function.update_of_ne hi', hc i hi]
  dsimp only
  rw [hf.flip, he]
  simp only [flip, Function.update_of_ne hta.symm, ha, Function.update_self,
    Function.update_idem, add_mul, add_assoc, CharTwo.add_cancel_left]

private theorem idle_gate {a c t w : Fin n} {hac : a ≠ c} {hta : t ≠ a} {htc : t ≠ c}
    (hwt : w ≠ t) (hwa : w ≠ a) (hwc : w ≠ c) :
    Idle (toffoli (gate a c t hac hta htc)) w := by
  change Idle (fun x => flip t (x a * x c) x) w
  have h := idle_flip (cs := [a, c]) hwt (by simp [hwa, hwc])
  simpa only [controlBit, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    using h

/-- A cascade and a second pass that restores exactly its borrowed wires. -/
private structure Cascade (ws cs : List (Fin n)) (t : Fin n) where
  gates : List (Fin 3 ↪ Fin n)
  undo : List (Fin 3 ↪ Fin n)
  size : gates.length = 2 * ws.length + 1
  extra : undo.length = 2 * ws.length - 1
  idle : ∀ i, i ≠ t → i ∉ ws → i ∉ cs → Idle (execute gates) i
  inv : Function.Involutive (execute gates)
  target : ∀ x, execute gates x t = controlBit cs x + x t
  clean : ∀ x, execute undo (execute gates x) = flip t (controlBit cs x) x

private def base (a c t : Fin n) (hac : a ≠ c) (hta : t ≠ a) (htc : t ≠ c) :
    Cascade [] [a, c] t where
  gates := [gate a c t hac hta htc]
  undo := []
  size := rfl
  extra := rfl
  idle i hit _ hi := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    exact idle_gate hit hi.1 hi.2
  inv := toffoli_involutive _
  target x := by
    change Function.update x t (x a * x c + x t) t = _
    simp [controlBit]
  clean x := by
    change Function.update x t (x a * x c + x t) = _
    simp [flip, controlBit]

private def extend {ws cs : List (Fin n)} {a : Fin n} (C : Cascade ws cs a)
    (c t : Fin n) (hac : a ≠ c) (hta : t ≠ a) (htc : t ≠ c)
    (hcw : c ∉ ws) (hcc : c ∉ cs) (htw : t ∉ ws) (htt : t ∉ cs) :
    Cascade (a :: ws) (c :: cs) t :=
  let g := gate a c t hac hta htc
  have hf := C.idle t hta htw htt
  have hs (x) : toffoli g (execute C.gates (toffoli g x)) =
      flip t (controlBit (c :: cs) x) (execute C.gates x) := by
    have hu : ∀ i ∈ [c], ∀ x, execute C.gates x i = x i := by
      simpa only [List.forall_mem_singleton] using (C.idle c hac.symm hcw hcc).fixed
    have he := sandwich hta (by simpa using htc : t ∉ [c]) hf hu C.target x
    rw [controlBit_cons, mul_comm (x c)]
    let T := fun y : Fin n → Fin 2 => flip t (y a * y c) y
    change T (execute C.gates (T x)) = _
    simpa only [controlBit, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      using he
  have run_step (x) : execute ([g] ++ C.gates ++ [g]) x =
      toffoli g (execute C.gates (toffoli g x)) := by
    simp only [execute, run_append]
    rfl
  { gates := [g] ++ C.gates ++ [g]
    undo := C.gates
    size := by simp only [List.length_append, List.length_cons, List.length_nil, C.size]; lia
    extra := by rw [C.size, List.length_cons]; lia
    idle := by
      intro i hit hiw hic
      rw [List.mem_cons, not_or] at hiw hic
      have hg := idle_gate (hac := hac) (hta := hta) (htc := htc) hit hiw.1 hic.1
      rw [funext run_step]
      exact hg.comp ((C.idle i hiw.1 hiw.2 hic.2).comp hg)
    inv := by
      intro x
      rw [run_step, run_step, toffoli_involutive g _, C.inv _, toffoli_involutive g _]
    target := by
      intro x
      rw [run_step, hs, flip, Function.update_self, hf.fixed]
    clean := by
      intro x
      rw [run_step, hs, hf.flip, C.inv _] }

private def build : (ws cs : List (Fin n)) → (t : Fin n) →
    cs.length = ws.length + 2 → (t :: (ws ++ cs)).Nodup → Cascade ws cs t
  | [], [a, c], t, _, h => by
      simp only [List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or] at h
      exact base a c t h.2.1 h.1.1 h.1.2
  | a :: ws, c :: cs, t, hl, h => by
      rw [List.cons_append, List.nodup_cons, List.nodup_cons, List.nodup_append'] at h
      simp only [List.mem_cons, List.mem_append, List.nodup_cons, not_or] at h
      obtain ⟨⟨hta, htw, htc, hts⟩, ⟨haw, hac, has⟩, hws, ⟨hcs, hs⟩, hd⟩ := h
      have hw : c ∉ ws := fun hc => hd hc List.mem_cons_self
      have hn : (a :: (ws ++ cs)).Nodup := by
        rw [List.nodup_cons, List.mem_append, not_or, List.nodup_append']
        exact ⟨⟨haw, has⟩, hws, hs, fun _ hi hj => hd hi (List.mem_cons_of_mem _ hj)⟩
      exact extend (build ws cs a (by simpa using hl) hn) c t hac hta htc hw hcs htw hts
  | _, [], _, hl, _ => by simp at hl
  | [], [_], _, hl, _ => by simp at hl
  | [], _ :: _ :: _ :: _, _, hl, _ => by simp at hl

/-- A cascade plus its cleanup implements a multi-controlled toggle using one
borrowed bit per control beyond the first two. -/
private def block (ws cs : List (Fin n)) (t : Fin n) (hl : cs.length = ws.length + 2)
    (hd : (t :: (ws ++ cs)).Nodup) :
    {gs : List (Fin 3 ↪ Fin n) // gs.length = max 1 (4 * ws.length) ∧
      ∀ x, execute gs x = flip t (controlBit cs x) x} :=
  let C := build ws cs t hl hd
  ⟨C.gates ++ C.undo, by rw [List.length_append, C.size, C.extra]; lia,
    fun x => (run_append ..).trans (C.clean x)⟩

open scoped Fin.CommRing in
private theorem flip_twice {t : Fin n} {cs : List (Fin n)} (ht : t ∉ cs) :
    Function.Involutive (fun x => flip t (controlBit cs x) x) := by
  intro x
  have he (v) : cs.map (Function.update x t v) = cs.map x := List.map_congr_left fun i hi =>
    Function.update_of_ne (show i ≠ t from fun h => ht (h ▸ hi)) ..
  simp only [flip, controlBit, he, Function.update_self, Function.update_idem,
    CharTwo.add_cancel_left, Function.update_eq_self]

/-- A balanced split has enough spare wires on each side for the opposite block. -/
private def plan (cs : List (Fin n)) (a t : Fin n) (hk : 3 ≤ cs.length)
    (hd : (t :: a :: cs).Nodup) :
    {gs : List (Fin 3 ↪ Fin n) //
      gs.length = (if cs.length = 3 then 4 else if cs.length = 4 then 10
        else 8 * (cs.length - 3)) ∧
      ∀ x, execute gs x = flip t (controlBit cs x) x} := by
  let p := cs.length - cs.length / 2
  let A := cs.take p
  let B := cs.drop p
  let U := B.take (A.length - 2)
  let V := A.take (B.length - 1)
  have he : A ++ B = cs := List.take_append_drop p cs
  rw [← he, List.nodup_cons, List.nodup_cons, List.nodup_append'] at hd
  simp only [List.mem_cons, List.mem_append, not_or] at hd
  obtain ⟨⟨hta, htA, htB⟩, ⟨haA, haB⟩, hA, hB, hAB⟩ := hd
  have hAl : A.length = p := by
    rw [List.length_take, min_eq_left (Nat.sub_le _ _)]
  have hBl : B.length = cs.length / 2 := by rw [List.length_drop]; unfold p; lia
  have hU : U ⊆ B := List.take_subset _ _
  have hV : V ⊆ A := List.take_subset _ _
  have hUl : A.length = U.length + 2 := by
    rw [hAl, List.length_take, hAl, hBl]
    unfold p
    lia
  have hVl : (a :: B).length = V.length + 2 := by
    rw [List.length_cons, List.length_take, hAl, hBl]
    unfold p
    lia
  have hnd₁ : (a :: (U ++ A)).Nodup := by
    rw [List.nodup_cons, List.mem_append, not_or, List.nodup_append']
    exact ⟨⟨fun h => haB (hU h), haA⟩, hB.sublist (List.take_sublist ..), hA,
      fun _ hu hi => hAB hi (hU hu)⟩
  have hnd₂ : (t :: (V ++ a :: B)).Nodup := by
    rw [List.nodup_cons, List.mem_append, List.mem_cons, not_or, not_or, List.nodup_append']
    refine ⟨⟨fun h => htA (hV h), hta, htB⟩, hA.sublist (List.take_sublist ..),
      List.nodup_cons.mpr ⟨haB, hB⟩, ?_⟩
    intro i hi h
    rcases List.mem_cons.mp h with rfl | hb
    · exact haA (hV hi)
    exact hAB (hV hi) hb
  let X := block U A a hUl hnd₁
  let Y := block V (a :: B) t hVl hnd₂
  refine ⟨Y.val ++ X.val ++ Y.val ++ X.val, ?_, ?_⟩
  · have hsize := congrArg List.length he
    have hx := X.property.1
    have hy := Y.property.1
    rw [List.length_append] at hsize
    rw [List.length_cons] at hVl
    simp only [List.length_append, hx, hy]
    unfold p at hAl
    split_ifs <;> lia
  intro x
  let f := fun y => flip a (controlBit A y) y
  have ht : Idle f t := idle_flip hta htA
  have hc : ∀ i ∈ B, ∀ y, f y i = y i := by
    intro i hi
    have hia : i ≠ a := fun e => haB (e ▸ hi)
    exact (idle_flip hia (show i ∉ A from fun h => hAB h hi)).fixed
  have ha (y) : f y a = controlBit A y + y a := Function.update_self ..
  have hs := sandwich hta htB ht hc ha x
  dsimp only at hs
  have hx (y) : run toffoli X.val y = f y := X.property.2 _
  have hy (y) : run toffoli Y.val y = flip t (y a * controlBit B y) y :=
    (Y.property.2 y).trans (by rw [controlBit_cons])
  simp only [execute, run_append, hx, hy]
  rw [hs, ht.flip, show f (f x) = x from flip_twice haA x, ← controlBit_append, he]

/-- Toffoli placements for a multi-controlled NOT with distinct target, work bit and controls.
The borrowed bit may have either initial value. -/
def borrowedMultiControlledX (cs : List (Fin n)) (a t : Fin n) (hk : 3 ≤ cs.length)
    (hd : (t :: a :: cs).Nodup) : List (Fin 3 ↪ Fin n) :=
  (plan cs a t hk hd).val

/-- Exact count of Toffoli placements. With three or four controls at least one
half uses a single Toffoli without any cleanup pass. -/
theorem borrowedMultiControlledX_length_eq (cs : List (Fin n)) (a t : Fin n)
    (hk : 3 ≤ cs.length) (hd : (t :: a :: cs).Nodup) :
    (borrowedMultiControlledX cs a t hk hd).length =
      if cs.length = 3 then 4 else if cs.length = 4 then 10 else 8 * (cs.length - 3) :=
  (plan cs a t hk hd).property.1

/-- Linear bound on the gate count, including the two smallest cases. -/
theorem borrowedMultiControlledX_length (cs : List (Fin n)) (a t : Fin n)
    (hk : 3 ≤ cs.length) (hd : (t :: a :: cs).Nodup) :
    (borrowedMultiControlledX cs a t hk hd).length ≤ 8 * (cs.length - 3) + 4 := by
  rw [borrowedMultiControlledX_length_eq]
  split_ifs <;> lia

/-- Only the target changes, by the product of the selected control bits. -/
theorem run_borrowedMultiControlledX (cs : List (Fin n)) (a t : Fin n)
    (hk : 3 ≤ cs.length) (hd : (t :: a :: cs).Nodup) (x : Fin n → Fin 2) :
    run toffoli (borrowedMultiControlledX cs a t hk hd) x =
      Function.update x t (controlBit cs x + x t) :=
  (plan cs a t hk hd).property.2 x

end QuantumProgram.Reversible
