/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.Analysis.Normed.Algebra.ProductFormula.Prefactor
import FQFP.CQM.Qudit.Channel.Capacity.Blocking
import FQFP.QuantumProgram.Logic.Source.Rules
import FQFP.QuantumProgram.Semantics.Cost.Oracle
import FQFP.QuantumProgram.Semantics.Output.Terminal

/-!
# Regression tests for observation, query identity, register size, and real-time bounds
-/

open CategoryTheory MonoidalCategory Qudit QuantumProgram
open scoped ENNReal

section Observation

variable {Store Cell : Type*} {H : Qudit} (s : CQState Store H)

example (c : Configuration Store Cell H) (B : Assertion Store H) :
    c.PostH B.toPositive ≤ c.state.mass := by
  fail_if_success have _ := c.PostH (fun _ => -(1 : Operator H))
  exact c.PostH_le_mass B

example [DecidableEq Store] : (Configuration.mk (Cell := Cell) none s).HasPostExpectation
    (fun _ => -(1 : Operator H)) (-(s.mass : ℝ)) := by
  have h := s.expectation_add 1 (-1)
  rw [add_neg_cancel, s.expectation_zero, s.expectation_one] at h
  have hn : s.expectation (-1) = -(s.mass : ℝ) := by linarith only [h]
  simpa only [hn] using
    Configuration.hasPostExpectation_terminal (Cell := Cell) s (fun _ => -(1 : Operator H))

-- A signed difference of effects also has an expectation for commands with infinite histories.
example [DecidableEq Store] (c : Configuration Store Cell H) (A B : Assertion Store H) :
    c.HasPostExpectation (fun σ => (A σ : Operator H) + -(B σ : Operator H))
      ((c.PostH A.toPositive).toReal + -(c.PostH B.toPositive).toReal) := by
  have finite (E : Assertion Store H) := (c.PostH_le_mass E).trans_lt ENNReal.coe_lt_top
  exact (c.hasPostExpectation_of_PostH_ne_top A.toPositive (finite A).ne).add
    (c.hasPostExpectation_of_PostH_ne_top B.toPositive (finite B).ne).neg

end Observation

section Registers

example (H : Qudit) : tensorCopies H 0 = 𝟙_ Qudit := rfl

example (H : Qudit) : Module.finrank ℂ (tensorCopies H 1).state = Module.finrank ℂ H.state := by
  rw [finrank_tensorCopies, pow_one]

example (H : Qudit) (n : ℕ) : tensorMemory (fun _ : Fin n => H) = tensorCopies H n := rfl

example (H K : Qudit) (Φ : QuantumChannel H K) :
    Φ.tensorCopies 0 = QuantumChannel.id (𝟙_ Qudit) := rfl

end Registers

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

section StoreAndDefinedness

example {S R : Type*} (σ : S × R) (s : S) :
    WritableStoreLens.fst.get (WritableStoreLens.fst.put σ s) = s :=
  WritableStoreLens.fst.get_put σ s

private def outsideClass (H : Qudit) : SourceAssertion Unit H :=
  ⟨fun _ => False, .total Assertion.zero⟩

private def outsideDomain (H : Qudit) : SourceAssertion Unit H :=
  ⟨fun _ => True, ⟨fun _ => False, Assertion.zero⟩⟩

example (H : Qudit) :
    (outsideClass H).toCQAssertion = (outsideDomain H).toCQAssertion ∧
      ¬ (outsideDomain H).Entails (outsideClass H) := by
  refine ⟨?_, fun h => h.1 () trivial⟩
  simp [outsideClass, outsideDomain, SourceAssertion.toCQAssertion, SourceEffect.under,
    SourceEffect.total]

example (H : Qudit) : validTot (outsideDomain H).toAssn
    (Command.assign id : Command Unit Unit H) (outsideDomain H).toAssn :=
  (SourceDerivation.assign true id (outsideDomain H)).sound

end StoreAndDefinedness

section Measurement

open DaggerCategory

example (x : Fin 2 → Effect (Qudit.std 2)) (hc : Effect.Complete x) (hd : Effect.Disjoint x)
    (a : State (Qudit.std 2)) [IsIsometry a] : ∑ i, probability a (x i) = 1 :=
  let d := daggerBiproduct (fun _ : Fin 2 => 𝟙_ Qudit)
  Effect.sum_probability_eq_one_of_complete_disjoint_bicone d.bicone d.isBilimit x hc hd a

end Measurement

section RealScalars

open NormedSpace TrotterError

-- The bound must elaborate with just the real algebra and its given star action,
-- including when the algebra is trivial.
example {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [CStarRing A] [StarModule ℝ A] {n : ℕ} (K : Fin n → A)
    (h : ∀ i, star (K i) = -(K i)) (t : ℝ) (ht : 0 ≤ t) :
    ‖lieTrotter K t - exp (t • ∑ i, K i)‖ ≤
      t ^ 2 / 2 * ∑ i, ‖⁅upperSum K i, K i⁆‖ :=
  firstOrder_bound n K h t ht

open scoped RealScalar in
example {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
    [StarRing A] [CStarRing A] [StarModule ℝ A] {n : ℕ} (K : Fin n → A)
    (h : ∀ i, star (K i) = -(K i)) (t : ℝ) (ht : 0 ≤ t) :
    ‖lieTrotter K t - exp (t • ∑ i, K i)‖ ≤
      t ^ 2 / 2 * ∑ i, ‖⁅upperSum K i, K i⁆‖ :=
  firstOrder_bound n K h t ht

end RealScalars
