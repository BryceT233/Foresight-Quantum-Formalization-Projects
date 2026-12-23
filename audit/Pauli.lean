/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch10/Exercise10_38.lean: separate the original equality from equality up to phase.
AxQM/NC/Ch11/Exercise11_20.lean: check entropy after an unread projective measurement.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Circuit.PauliString.Equivalence
import FQFP.CQM.Qudit.Measurement.Involution
import FQFP.CQM.Qudit.Error.UnitaryEvolution
import FQFP.CQM.Qudit.Entropy.VonNeumann.Unital

/-! # Sign measurements, Pauli generators and unread projective measurements -/

open Qudit QuantumProgram

namespace FQFP.Audit

/-- On a stabilized input the anticommuting check has two equally likely branches.
A commuting check preserves the stabilizer on each branch, even if its weight is zero. -/
theorem signCheck {H : Qudit} (A B : Observable H) (hA : A.val * A.val = 1)
    (ρ : Density H) (hB : B.val * ρ.op = ρ.op) (b : Bool) :
    (A.val * B.val = -(B.val * A.val) → (A.signInstrument hA).probability ρ b = 1 / 2) ∧
    (Commute B.val A.val →
      B.val * (A.signInstrument hA).branch b ρ.op = (A.signInstrument hA).branch b ρ.op) := by
  rw [Observable.signInstrument, POVM.probability_luders]
  exact ⟨fun h => A.probability_signMeasurement_of_anticommute hA B ρ hB h b,
    fun h => A.stabilizes_signInstrument_branch hA B ρ hB h b⟩

/-- Compare the conjugated X and Z on every wire, using the identity elsewhere. -/
def sameGeneratorImages {n : ℕ} (U V : unitary (Operator (qubitMemory n))) : Prop :=
  ∀ (i : Fin n) (a : Fin 4), a = 1 ∨ a = 3 →
    let P := QuantumProgram.PauliString.toOperator (Function.update 0 i a)
    U.val * P * U.val.adjoint = V.val * P * V.val.adjoint

/-- The printed exercise asks for exact equality on two wires. -/
def generatorOriginal : Prop :=
  ∀ U V : unitary (Operator (qubitMemory 2)), sameGeneratorImages U V → U = V

/-- One global phase suffices simultaneously on all amplitudes, for any wire count. -/
def generatorCorrected : Prop :=
  ∀ (n : ℕ) (U V : unitary (Operator (qubitMemory n))), sameGeneratorImages U V →
    ∃ c : ℂ, ‖c‖ = 1 ∧ U.val = c • V.val

/-- The empty circuit and a phase of π give distinct operators. -/
theorem refutesGeneratorOriginal : ¬ generatorOriginal := by
  have images {n : ℕ} (p q : UnitaryProgram (qubitMemory n))
      (h : p.AgreeOnPauliGenerators q) :
      sameGeneratorImages p.unitaryOperator q.unitaryOperator := by
    rintro i a (rfl | rfl)
    · exact h.1 i
    · exact h.2 i
  obtain ⟨p, q, h, hne, _⟩ := UnitaryProgram.exists_agreeOnPauliGenerators_ne 2
  intro he
  exact hne (congrArg Subtype.val (he _ _ (images p q h)))

/-- Apply the channel criterion to arbitrary whole-register unitary gates. -/
theorem provesGeneratorCorrected : generatorCorrected := by
  intro n U V h
  let p := UnitaryProgram.gateHom .whole (unitaryHom U)
  let q := UnitaryProgram.gateHom .whole (unitaryHom V)
  have he : p.AgreeOnPauliGenerators q :=
    ⟨fun i => h i 1 (.inl rfl), fun i => h i 3 (.inr rfl)⟩
  exact he.exists_phase

/-- One finite ensemble implements the channel on every input. Its output spectrum is
majorized by the input spectrum, so ignoring the outcome cannot reduce entropy. -/
theorem projectiveMixing {H : Qudit} {ι : Type*} [Fintype ι]
    (P : CategoryTheory.OrthogonalResolution H ι) :
    let Φ := (POVM.ofOrthogonalResolution P).luders.toChannel
    (∃ (κ : Type) (_ : Fintype κ) (p : Convexity.StdSimplex ℝ κ) (U : κ → unitary (Operator H)),
      ∀ X : Operator H, Φ.toSuperoperator X =
        ∑ k, (p.weights k : ℂ) • ((U k).val * X * (U k).val.adjoint)) ∧
    ∀ ρ : Density H, (Φ.map ρ).Majorize ρ ∧
      ρ.vonNeumannEntropy ≤ (Φ.map ρ).vonNeumannEntropy := by
  intro Φ
  have h : Φ.IsRandomUnitary := POVM.isRandomUnitary_luders_toChannel P
  refine ⟨?_, fun ρ => ⟨h.majorize_map ρ, (h.majorize_map ρ).vonNeumannEntropy_le⟩⟩
  obtain ⟨κ, _, p, U, he⟩ := h
  refine ⟨κ, inferInstance, p, U, fun X => ?_⟩
  rw [he, QuantumChannel.toSuperoperator_randomUnitaryOfDistribution, LinearMap.sum_apply]
  rfl

/-- A unital channel can only decrease each top spectral sum. This does not require
a common unitary mixture for every input. -/
theorem unitalMixing {H : Qudit} (Φ : QuantumChannel H H) (h : Φ.toSuperoperator 1 = 1)
    (ρ : Density H) :
    (∀ k, largestKSum (Φ.map ρ).eigenvalue k ≤ largestKSum ρ.eigenvalue k) ∧
      ρ.vonNeumannEntropy ≤ (Φ.map ρ).vonNeumannEntropy := by
  have hu : Φ.IsUnital := h
  exact ⟨(majorize_iff_forall_largestKSum.mp (hu.majorize_map ρ)).2,
    hu.vonNeumannEntropy_le_map ρ⟩

end FQFP.Audit
