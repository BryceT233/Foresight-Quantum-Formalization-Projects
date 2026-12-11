/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.Shor.DoublingCertificate

/-!
# Composable contracts for the reference modular doubler

Each boundary describes the whole physical memory on the same initial residue and control
branch. Implementations of the carry and subtraction blocks may be replaced independently.
The comparison flag sits on wire `flag`; the shift can use the next higher work bit.
-/

@[expose] public section

namespace QuantumProgram.Shor

/-- Boundaries between the reference shift, carry, conditional addition and cleanup. -/
inductive DoublingBoundary where
  | input | shifted | compared | reduced | output

/-- The expected physical word at one boundary. All unspecified scratch bits are zero. -/
def DoublingBoundary.word {N : ℕ} (boundary : DoublingBoundary) (width flag : ℕ)
    (i : Bool × Fin N) : BitVec width :=
  let (b, x) := i
  let wide := if b then 2 * x.val else x.val
  let wrap := b && decide (N ≤ wide)
  let result := controlledDouble N x.val b
  let flagged (y : ℕ) (f : Bool) :=
    BitVec.ofNat width (2 * y + b.toNat + (if f then 2 ^ flag else 0))
  match boundary with
  | .input => residueWord width b x.val
  | .shifted => residueWord width b wide
  | .compared => flagged wide wrap
  | .reduced => flagged result.1 wrap
  | .output => flagged result.1 result.2

/-- Verify a replacement block on every promised state at its entry boundary. -/
def checksStage {n : ℕ} (gs : List (NativeGate n)) (N flag : ℕ) (a b : DoublingBoundary) : Bool :=
  decide (∀ i : Bool × Fin N, NativeGate.run gs (a.word n flag i) = b.word n flag i)

theorem mapsWords_of_checksStage {n N flag : ℕ} {a b : DoublingBoundary}
    {gs : List (NativeGate n)} (h : checksStage gs N flag a b) :
    NativeGate.MapsWords gs (a.word (N := N) n flag) (b.word n flag) := by
  unfold NativeGate.MapsWords
  exact of_decide_eq_true h

/-- Composing four block certificates gives the ideal modular action on the complete memory. -/
theorem doubling_of_stage_contracts {n N flag : ℕ} (hN : Odd N)
    {shift carry sub clear : List (NativeGate n)}
    (hs : checksStage shift N flag .input .shifted)
    (hc : checksStage carry N flag .shifted .compared)
    (hr : checksStage sub N flag .compared .reduced)
    (he : checksStage clear N flag .reduced .output) (b : Bool) (x : Fin N) :
    NativeGate.run (shift ++ carry ++ sub ++ clear) (residueWord n b x.val) =
      residueWord n b (if b then 2 * x.val % N else x.val) := by
  have hall := (((mapsWords_of_checksStage hs).append (mapsWords_of_checksStage hc)).append
    (mapsWords_of_checksStage hr)).append (mapsWords_of_checksStage he)
  simpa [DoublingBoundary.word, controlledDouble_eq hN x.isLt, residueWord, List.append_assoc]
    using hall (b, x)

end QuantumProgram.Shor
