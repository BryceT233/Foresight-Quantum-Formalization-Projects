/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Algebra.Ring.Parity

/-!
# Reduction and flag cleanup for controlled modular doubling

The reversible doubling routine shifts into an extra high bit, records whether subtraction
is needed, conditionally subtracts the odd modulus, then toggles the flag using the output
low bit. This word-level specification describes the contract of those arithmetic blocks.
-/

@[expose] public section

namespace QuantumProgram.Shor

/-- Output word and reduction flag after the shift, conditional subtraction and flag cleanup. -/
def controlledDouble (N x : ℕ) (enabled : Bool) : ℕ × Bool :=
  let wide := if enabled then 2 * x else x
  let flag := enabled && decide (N ≤ wide)
  let y := if flag then wide - N else wide
  (y, xor flag (enabled && decide (y % 2 = 1)))

/-- On every residue, controlled doubling has the expected modular action and returns its
initially clean reduction flag to zero. Oddness makes the reduced output's low bit a witness
that the subtraction occurred. -/
theorem controlledDouble_eq {N x : ℕ} (hN : Odd N) (hx : x < N) (enabled : Bool) :
    controlledDouble N x enabled = (if enabled then (2 * x) % N else x, false) := by
  obtain ⟨k, hk⟩ := hN
  cases enabled with
  | false => simp [controlledDouble]
  | true =>
    by_cases h : N ≤ 2 * x
    · have hsmall : 2 * x - N < N := by lia
      have hmod : 2 * x % N = 2 * x - N := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hsmall]
      have hodd : (2 * x - N) % 2 = 1 := by lia
      simp [controlledDouble, h, hodd, hmod]
    · simp [controlledDouble, h, Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)]

end QuantumProgram.Shor
