/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.Shor.NativeGate

/-!
# Composition of controlled modular multipliers

Each block acts on the same register layout. Wire zero holds the enable, the next
wires hold a little-endian residue, and all higher wires are clean at both boundaries.
-/

@[expose] public section

namespace QuantumProgram.Shor

/-- Whole-memory basis label with clean scratch and the control in its low bit. -/
def residueWord (n : ℕ) (enabled : Bool) (x : ℕ) : BitVec n :=
  BitVec.ofNat n (2 * x + enabled.toNat)

/-- Control and legal residue fit together without truncation. -/
theorem residueWord_toNat_of_le {n N : ℕ} (h : 2 * N ≤ 2 ^ n) (b : Bool) (x : Fin N) :
    (residueWord n b x.val).toNat = 2 * x.val + b.toNat := by
  apply Nat.mod_eq_of_lt
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> lia

/-- A physical gate list implements clean, in-place multiplication by `a` modulo `N`
when enabled and preserves the whole input word when disabled. -/
structure ImplementsControlledModMul {n : ℕ} (gs : List (NativeGate n)) (N a : ℕ) : Prop where
  /-- All legal residues and their control bit fit in the physical register. -/
  fits : 2 * N ≤ 2 ^ n
  /-- Exact whole-word action on each control branch. -/
  mapsWords (b : Bool) : NativeGate.MapsWords gs (fun x : Fin N => residueWord n b x.val)
    (fun x => residueWord n b (if b then a * x.val % N else x.val))

namespace ImplementsControlledModMul

variable {n N a b : ℕ} {gs hs : List (NativeGate n)}

/-- Run the multiplier by `a` first, then the multiplier by `b` on the same control and data. -/
theorem append (ha : ImplementsControlledModMul gs N a) (hb : ImplementsControlledModMul hs N b) :
    ImplementsControlledModMul (gs ++ hs) N ((a * b) % N) := by
  refine ⟨ha.fits, ?_⟩
  intro enabled x
  rw [NativeGate.run_append, ha.mapsWords enabled x]
  cases enabled with
  | false => exact hb.mapsWords false x
  | true =>
    let y : Fin N := ⟨a * x.val % N, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩
    simpa only [y, ↓reduceIte, Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc,
      Nat.mul_left_comm] using hb.mapsWords true y

/-- The native unitary realizes the specified basis transition with its phase preserved. -/
theorem unitary_basis (h : ImplementsControlledModMul gs N a) (enabled : Bool) (x : Fin N) :
    NativeGate.unitary gs (NativeGate.wordBasis (residueWord n enabled x.val)) =
      NativeGate.wordBasis (residueWord n enabled (if enabled then a * x.val % N else x.val)) := by
  rw [NativeGate.unitary_basis, h.mapsWords enabled x]

end ImplementsControlledModMul

end QuantumProgram.Shor
