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
import FQFP.QuantumProgram.Circuit.Parametric.RelativePhase
import FQFP.QuantumProgram.Circuit.PauliString.Guarantees
import FQFP.QuantumProgram.Circuit.PauliString.Equivalence
import FQFP.QuantumProgram.Circuit.PauliString.Stabilizer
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

open QuantumProgram.PauliString in
/-- Count the simultaneous signed eigenspace directly, independently of the
construction of the syndrome measurement. No generator count bound is assumed. -/
theorem stabilizerSectorDimension {n m : ℕ} (g : Fin m → Fin n → Fin 4)
    (hc : ∀ i j, toOperator (g i) * toOperator (g j) = toOperator (g j) * toOperator (g i))
    (hi : LinearIndependent (ZMod 2) (fun i => Qudit.PauliString.checkRow (g i)))
    (b : Fin m → Bool) :
    Module.finrank ℂ ↥(⨅ i, Module.End.eigenspace (toOperator (g i))
      (if b i then -1 else 1 : ℂ)) * 2 ^ m = 2 ^ n := by
  rw [← range_syndromeProjector g b hc]
  exact finrank_range_syndromeProjector_mul g b hc hi

/-- Measuring the first check and then all remaining checks gives exactly the
same unnormalized output on every branch, including impossible records. -/
theorem jointSignReadout {H : Qudit} {m : ℕ} (A : Fin (m + 1) → Observable H)
    (hs : ∀ i, (A i).val * (A i).val = 1) (hc : ∀ i j, Commute (A i).val (A j).val)
    (b : Fin (m + 1) → Bool) (ρ : Density H) :
    (Observable.jointInstrument A hs hc).branch b ρ.op =
      (Observable.jointInstrument (Fin.tail A) (fun i => hs i.succ)
        (fun i j => hc i.succ j.succ)).branch (Fin.tail b)
          (((A 0).signInstrument (hs 0)).branch (b 0) ρ.op) := by
  rw [Observable.jointInstrument_succ]
  rfl

open QuantumProgram.PauliString QuantumProgram.Parametric in
/-- Verify a readout and the full emitted length at one tolerance, including
the scalar instruction for each term in each slice. -/
theorem pauliCompilation {n m : ℕ} (g : Fin m → Fin n → Fin 4) (c : Fin m → ℝ)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) (ρ : Density (qubitMemory n))
    {ι : Type*} [Fintype ι] (M : POVM (qubitMemory n) ι) :
    let h := fun i => term (g i) (c i)
    let r := trotterSteps h t ε
    let xs := trotterGates g c t r
    let Φ := (StraightLine.program Instruction.program xs).toChannel
    let Ψ := QuantumChannel.ofUnitary (hamiltonianRotation (∑ i, h i) t)
    (∑ i, |M.probability (Φ.map ρ) i - M.probability (Ψ.map ρ) i|) / 2 ≤ ε ∧
      xs.length = r * (∑ i, 2 * (Qudit.PauliString.weight (g i) - 1)) +
        r * (∑ i, singleCost (g i)) + r * m := by
  intro h r xs Φ Ψ
  obtain ⟨ha, _, hc, _⟩ := trotterGates_guarantees g c t hε
  have hr := ha.readout ρ M
  refine ⟨hr.1.trans hr.2, ?_⟩
  have ht := congrFun hc GateResource.total
  rw [GateResources.count_apply] at ht
  simpa [selected] using ht

open QuantumProgram.Parametric in
/-- A half-turn exposes a discrepancy of at least two for every nonempty
repetition count, even though each individual angle tends to zero. -/
theorem relativePhaseWitness {n : ℕ} (r : Fin 1 ↪ Fin n) (k : ℕ) (hk : 0 < k) :
    let p := StraightLine.program Instruction.program (List.replicate k (.phase (Real.pi / k) r))
    let q := StraightLine.program Instruction.program ([] : List (Instruction n))
    2 ≤ (p.toChannel.toSuperoperator - q.toChannel.toSuperoperator).diamondNorm := by
  have he : (k : ℝ) * (Real.pi / k) = Real.pi := mul_div_cancel₀ _ (by positivity)
  have hl := (replicate_phase_diamond_mem_Icc r k _ (by positivity) he.le).1
  rwa [he, div_mul_cancel₀ _ Real.pi_ne_zero] at hl

end FQFP.Audit
