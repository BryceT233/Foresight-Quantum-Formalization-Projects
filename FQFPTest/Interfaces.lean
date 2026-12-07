/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.Algebra.Word.Compatibility
import FQFP.QuantumProgram.Semantics.Cost.Oracle
import FQFP.QuantumProgram.Semantics.Output.Terminal

/-!
# Public interface regressions for observations, queries and word collection
-/

open CategoryTheory MonoidalCategory Qudit QuantumProgram
open scoped ENNReal

section Observation

variable {Store Cell : Type*} {H : Qudit}

example (c : Configuration Store Cell H) (B : Assertion Store H) :
    c.PostH B.toPositive ≤ c.state.mass := by
  fail_if_success have _ := c.PostH (fun _ => -(1 : Operator H))
  exact c.PostH_le_mass B

end Observation

section Queries

variable {Store : Type*} {S : Qudit} {n k : ℕ} (r : Fin k ↪ Fin n)
  (U : UnitaryProgram (tensorCopies S k))
  {Measurement : {w : ℕ} → (Fin w ↪ Fin n) → ℕ → Type*}
  (readout : ∀ {w m : ℕ} (wires : Fin w ↪ Fin n), Measurement wires m →
    RegisterReadout Store (fun _ => S) wires m)

-- Both instructions apply exactly U to the same wires. Only the tagged call increments the counter.
private def sameGate : OracleAlgorithm Store Unit S k (fun _ => ⟨k, r⟩) Measurement where
  localGate _ := U
  readout := readout
  circuit := .ofList [.inl (), .inr r]

example (B : Assertion (Store × ℕ) (tensorCopies S n)) (σ : Store) (i : ℕ) :
    let a := sameGate r U readout
    wp (a.compile U) B (σ, i) =
      wp (a.circuit.compile (D := fun _ => S) (a.interpretGate U) a.readout)
        (fun τ => B (τ, i + 1)) σ := by
  exact (sameGate r U readout).wp_compile_ofList U [.inl (), .inr r] rfl B σ i

example :
    let a := sameGate r U readout
    (a.compile U).AvoidsRegister (fun _ => S) (fun _ => {i | i ∉ a.circuit.support}) :=
  (sameGate r U readout).compileRegister U |>.avoidsOutsideSupport

end Queries

open FQFP

example : WordTable.collapse ([([true], 1), ([false], 2), ([true], -1)] :
    WordTable.Table Bool) = [([true], 0), ([false], 2)] := by decide
