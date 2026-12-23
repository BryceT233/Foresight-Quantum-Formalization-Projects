/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Zero multiplicities in multinomial coefficients

Prepending a zero multiplicity leaves it unchanged.
-/

@[expose] public section

namespace TrotterError

open Finset

/-- `Nat.multinomial (Fin.cons 0 q) = Nat.multinomial q`: prepending a zero multiplicity does not
change the multinomial coefficient. -/
lemma multinomial_cons_zero {s : ℕ} (q : Fin s → ℕ) :
    Nat.multinomial (univ : Finset (Fin (s + 1))) (Fin.cons 0 q) =
      Nat.multinomial (univ : Finset (Fin s)) q := by
  unfold Nat.multinomial
  rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
  simp [Nat.factorial_zero]

end TrotterError
