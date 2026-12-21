/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Circuit.CliffordT.MultiControl

/-! # Check the gate count, bit action and coherent borrowing of multi-controlled X -/

open CategoryTheory MonoidalCategory Qudit QuantumProgram QuantumProgram.CliffordT

namespace FQFP.Audit

variable {k : ℕ}

/-- Count all emitted instructions, including the gates that restore the borrowed qubit. -/
theorem multiControlCost (hk : 3 ≤ k) :
    let gs : List (Instruction (k + 2)) := borrowedMultiControlledX k hk
    (∀ g ∈ gs, g.isGate .toffoli = true) ∧
      gs.length = (if k = 3 then 4 else if k = 4 then 10 else 8 * (k - 3)) ∧
      gs.length ≤ 8 * (k - 3) + 4 ∧ gs.length ≤ 8 * k :=
  ⟨borrowedMultiControlledX_toffoli hk, borrowedMultiControlledX_length_eq hk,
    borrowedMultiControlledX_length hk, borrowedMultiControlledX_length_le hk⟩

open scoped Fin.CommRing in
/-- Only the penultimate bit is flipped, and only if every control is one.
In particular the final bit can start in either state. -/
theorem multiControlBasis (hk : 3 ≤ k) (x : Fin (k + 2) → Fin 2) :
    let t := (Fin.last k).castSucc
    let y := if ∀ i : Fin k, x i.castSucc.castSucc = 1 then Function.update x t (x t + 1) else x
    denote (borrowedMultiControlledX k hk) (registerBasis (ZBasis 2) (k + 2) x) =
      registerBasis (ZBasis 2) (k + 2) y := by
  intro t y
  rw [borrowedMultiControlledX_basis]
  by_cases h : ∀ i : Fin k, x i.castSucc.castSucc = 1
  · simp [y, h, t, add_comm]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : x i.castSucc.castSucc = 0 := by
      generalize x i.castSucc.castSucc = b at *
      fin_cases b <;> simp_all
    have he : (∏ i : Fin k, x i.castSucc.castSucc) = 0 :=
      Finset.prod_eq_zero (f := fun j : Fin k => x j.castSucc.castSucc) (Finset.mem_univ i) hz
    simp [y, h, he]

/-- On every joint density operator the physical channel acts like the ideal controlled
gate on the data, with the identity on the borrowed wire and the reference. -/
theorem multiControlWithReference (hk : 3 ≤ k) (R : Qudit)
    (ρ : Density (qubitMemory (k + 2) ⊗ R)) :
    let data : Fin (k + 1) ↪ Fin (k + 2) := Fin.castSuccEmb
    let ideal := StraightLine.onRegister (fun _ => Qubit) data (multiControlledX k)
    let impl := program (borrowedMultiControlledX k hk)
    RealizesBorrowedSubroutine data (multiControlledX k) impl ∧
      (impl.toChannel.tensor (QuantumChannel.id R)).map ρ =
        (ideal.toChannel.tensor (QuantumChannel.id R)).map ρ :=
  ⟨borrowedMultiControlledX_correct hk, borrowedMultiControlledX_withReference hk ρ⟩

end FQFP.Audit
