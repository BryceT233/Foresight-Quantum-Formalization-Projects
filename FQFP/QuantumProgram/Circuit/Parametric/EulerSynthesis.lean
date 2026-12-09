/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Parametric.Euler
public import FQFP.QuantumProgram.Circuit.StraightLine.Rewrite

/-!
# Resynthesis of consecutive single-wire gates

Read a maximal run of Hadamards and phases on one wire together with its scalar gates.
Emit the six native Euler instructions only when the run is strictly longer.
-/

@[expose] public section

namespace QuantumProgram.Parametric

variable {n : ℕ}

namespace EulerWord

/-- Parse a same-wire run, retaining global phases wherever they occur. -/
def read (r : Fin 1 ↪ Fin n) (w : EulerWord) : List (Instruction n) → Option EulerWord
  | [] => some w
  | .h s :: gs => if s 0 = r 0 then read r w.hadamard gs else none
  | .phaseGate a s :: gs => if s 0 = r 0 then read r (w.phase a) gs else none
  | .scalarGate a :: gs => read r (w.scalar a) gs
  | .cnot _ :: _ => none

private theorem emit_read {r : Fin 1 ↪ Fin n} {out : EulerWord} (gs : List (Instruction n))
    (w : EulerWord) (h : read r w gs = some out) : out.emit r = w.emit r ++ gs := by
  have eqWire {s : Fin 1 ↪ Fin n} (e : s 0 = r 0) : s = r := by
    ext1 i; fin_cases i; exact e
  induction gs generalizing w with
  | nil => cases h; simp
  | cons g gs ih =>
    cases g with
    | cnot => contradiction
    | scalarGate a => simpa [emit, List.append_assoc] using ih (w.scalar a) h
    | h s | phaseGate _ s =>
      simp only [read] at h
      split at h
      · obtain rfl := eqWire ‹s 0 = r 0›
        simpa [emit, List.append_assoc] using ih _ h
      · contradiction

/-- Rewrite a long run only if all its gates belong to the selected wire or are scalars. -/
def shorten (r : Fin 1 ↪ Fin n) (gs : List (Instruction n)) : List (Instruction n) :=
  if 6 < gs.length then
    match read r .nil gs with
    | some w => w.synthesize r
    | none => gs
  else gs

private theorem shorten_rel {R : List (Instruction n) → List (Instruction n) → Prop}
    (refl : ∀ gs, R gs gs) (hit : ∀ r (w : EulerWord), 6 < (w.emit r).length →
      R (w.synthesize r) (w.emit r)) (r : Fin 1 ↪ Fin n) (gs : List (Instruction n)) :
    R (shorten r gs) gs := by
  unfold shorten
  split
  · split
    · rename_i w h
      have he : w.emit r = gs := emit_read gs .nil h
      subst gs
      exact hit r w ‹_›
    · exact refl _
  · exact refl _

end EulerWord

/-- Scan maximal runs, buffering preceding scalars until the wire is known. -/
def resynthesizeEuler (gs : List (Instruction n)) : List (Instruction n) :=
  if gs.length ≤ 6 then gs else go [] [] none gs
where
  /-- Emit a closed run to the reversed output prefix. -/
  flush (closed pending : List (Instruction n)) (wire : Option (Fin 1 ↪ Fin n)) :=
    match wire with
    | none => pending ++ closed
    | some r => (EulerWord.shorten r pending.reverse).reverseAux closed
  /-- Both the finished prefix and the pending input run are stored in reverse order. -/
  go (closed pending : List (Instruction n)) (wire : Option (Fin 1 ↪ Fin n)) :
      List (Instruction n) → List (Instruction n)
    | [] => (flush closed pending wire).reverse
    | g :: gs =>
      match g with
      | .cnot _ => go (g :: flush closed pending wire) [] none gs
      | .scalarGate _ => go closed (g :: pending) wire gs
      | .h r | .phaseGate _ r =>
        if wire.all (fun s => s 0 == r 0) then go closed (g :: pending) (some r) gs
        else go (flush closed pending wire) [g] (some r) gs

private theorem resynthesizeEuler_rel {R : List (Instruction n) → List (Instruction n) → Prop}
    (refl : ∀ gs, R gs gs) (append : ∀ {xs ys us vs}, R xs ys → R us vs → R (xs ++ us) (ys ++ vs))
    (hit : ∀ r (w : EulerWord), 6 < (w.emit r).length → R (w.synthesize r) (w.emit r))
    (gs : List (Instruction n)) : R (resynthesizeEuler gs) gs := by
  have flush (closed pending orig : List (Instruction n)) (wire : Option (Fin 1 ↪ Fin n))
      (h : R closed.reverse orig) :
      R (resynthesizeEuler.flush closed pending wire).reverse (orig ++ pending.reverse) := by
    cases wire with
    | none => simpa [resynthesizeEuler.flush] using append h (refl pending.reverse)
    | some r =>
      simpa [resynthesizeEuler.flush, List.reverseAux_eq] using
        append h (EulerWord.shorten_rel refl hit r pending.reverse)
  suffices go : ∀ closed pending wire orig, R closed.reverse orig →
      R (resynthesizeEuler.go closed pending wire gs) (orig ++ pending.reverse ++ gs) by
    unfold resynthesizeEuler
    split
    · exact refl _
    · exact go [] [] none [] (refl [])
  induction gs with
  | nil => intro c p w o h; simpa [resynthesizeEuler.go] using flush c p o w h
  | cons g gs ih =>
    intro c p w o h
    cases g with
    | cnot r =>
      have h' := append (flush c p o w h) (refl [.cnot r])
      have suffix := ih (.cnot r :: resynthesizeEuler.flush c p w) [] none
        (o ++ p.reverse ++ [.cnot r]) (by simpa using h')
      rw [List.reverse_nil, List.append_nil, List.append_assoc (o ++ p.reverse),
        List.singleton_append] at suffix
      exact suffix
    | scalarGate a =>
      simpa [resynthesizeEuler.go, List.append_assoc] using ih c (.scalarGate a :: p) w o h
    | h r | phaseGate _ r =>
      simp only [resynthesizeEuler.go]
      split
      · simpa [List.append_assoc] using ih c (_ :: p) (some r) o h
      · simpa [List.append_assoc] using
          ih (resynthesizeEuler.flush c p w) [_] (some r) (o ++ p.reverse) (flush c p o w h)

/-- The Euler pass preserves the exact operator, bounds total length, and introduces no CNOTs. -/
theorem resynthesizeEuler_spec (gs : List (Instruction n)) :
    StraightLine.RefinesCost Instruction.program Instruction.isCnot (resynthesizeEuler gs) gs := by
  apply resynthesizeEuler_rel StraightLine.RefinesCost.refl (fun h k => h.append k)
  intro r w h
  exact ⟨w.denote_synthesize r, h.le, Nat.zero_le _⟩

/-- A pricing respected by strictly shorter Euler replacements is respected by the scan. -/
theorem weightedCost_resynthesizeEuler_le (price : Instruction n → ℕ)
    (bound : ∀ r (w : EulerWord), 6 < (w.emit r).length →
      StraightLine.weightedCost price (w.synthesize r) ≤ StraightLine.weightedCost price (w.emit r))
    (gs : List (Instruction n)) :
    StraightLine.weightedCost price (resynthesizeEuler gs) ≤
      StraightLine.weightedCost price gs :=
  resynthesizeEuler_rel (R := fun xs ys =>
    StraightLine.weightedCost price xs ≤ StraightLine.weightedCost price ys)
    (fun _ => le_rfl) (StraightLine.weightedCost_append_le_append price) bound gs

end QuantumProgram.Parametric
