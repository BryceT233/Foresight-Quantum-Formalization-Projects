/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/LOCCProtocol.lean: finite protocol trees and deterministic transformation
on every branch of positive probability. Local systems here may change after a step.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.Ensemble

/-!
# Local operations and classical communication

A finite protocol can change each party's local system, including discarding it.
A measurement broadcasts its classical outcome to the continuation. Only the local
factor of the active party changes. The channel forgets the transcript, while
`Ensures` tests a predicate at every leaf of positive probability.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory DaggerCategory

namespace Qudit

/-- A finite two-way LOCC protocol from Alice and Bob's systems `A, B` to `C, D`. -/
inductive LOCCProtocol : Qudit → Qudit → Qudit → Qudit → Type 1 where
  /-- Stop without changing either system. -/
  | terminal {A B} : LOCCProtocol A B A B
  /-- Alice measures locally and announces the outcome. -/
  | aliceMeasure {A A' B C D} (n : ℕ) (I : Instrument A A' (Fin n))
      (k : Fin n → LOCCProtocol A' B C D) : LOCCProtocol A B C D
  /-- Bob measures locally and announces the outcome. -/
  | bobMeasure {A B B' C D} (n : ℕ) (I : Instrument B B' (Fin n))
      (k : Fin n → LOCCProtocol A B' C D) : LOCCProtocol A B C D
  /-- Alice acts by a local unitary. -/
  | aliceUnitary {A A' B C D} (U : A ⟶ A') [IsUnitary U]
      (k : LOCCProtocol A' B C D) : LOCCProtocol A B C D
  /-- Bob acts by a local unitary. -/
  | bobUnitary {A B B' C D} (U : B ⟶ B') [IsUnitary U]
      (k : LOCCProtocol A B' C D) : LOCCProtocol A B C D

namespace LOCCProtocol

variable {A B C D E F : Qudit}

/-- Every possible terminal state satisfies the postcondition. Impossible outcomes
require neither a normalized state nor a proof about the continuation. -/
def Ensures {A B C D : Qudit} (P : LOCCProtocol A B C D) (ρ : Density (A ⊗ B))
    (R : Density (C ⊗ D) → Prop) : Prop :=
  match P with
  | .terminal => R ρ
  | .aliceMeasure _ I k =>
    let J := I.tensorRight (QuantumChannel.id _)
    ∀ i (hi : 0 < J.probability ρ i), (k i).Ensures (J.conditional ρ i hi) R
  | .bobMeasure _ I k =>
    let J := I.tensorLeft (QuantumChannel.id _)
    ∀ i (hi : 0 < J.probability ρ i), (k i).Ensures (J.conditional ρ i hi) R
  | @aliceUnitary _ _ _ _ _ U _ k =>
    k.Ensures (((QuantumChannel.ofIsometry U).tensor (QuantumChannel.id _)).map ρ) R
  | @bobUnitary _ _ _ _ _ U _ k =>
    k.Ensures (((QuantumChannel.id _).tensor (QuantumChannel.ofIsometry U)).map ρ) R

/-- Deterministic conversion, including on branches with different classical transcripts. -/
def Transforms (P : LOCCProtocol A B C D) (ρ : Density (A ⊗ B)) (σ : Density (C ⊗ D)) : Prop :=
  P.Ensures ρ (· = σ)

/-- The quantum channel obtained by forgetting all classical outcomes. -/
def toChannel {A B C D : Qudit} (P : LOCCProtocol A B C D) : QuantumChannel (A ⊗ B) (C ⊗ D) :=
  match P with
  | .terminal => QuantumChannel.id _
  | .aliceMeasure _ I k =>
    ((I.tensorRight (QuantumChannel.id _)).postprocess fun i => (k i).toChannel).toChannel
  | .bobMeasure _ I k =>
    ((I.tensorLeft (QuantumChannel.id _)).postprocess fun i => (k i).toChannel).toChannel
  | @aliceUnitary _ _ _ _ _ U _ k =>
    k.toChannel.comp ((QuantumChannel.ofIsometry U).tensor (QuantumChannel.id _))
  | @bobUnitary _ _ _ _ _ U _ k =>
    k.toChannel.comp ((QuantumChannel.id _).tensor (QuantumChannel.ofIsometry U))

/-- Run one protocol and continue at each leaf with a second protocol. -/
def seq {A B C D : Qudit} (P : LOCCProtocol A B C D) (Q : LOCCProtocol C D E F) :
    LOCCProtocol A B E F :=
  match P with
  | .terminal => Q
  | .aliceMeasure n I k => .aliceMeasure n I (fun i => (k i).seq Q)
  | .bobMeasure n I k => .bobMeasure n I (fun i => (k i).seq Q)
  | @aliceUnitary _ _ _ _ _ U _ k => .aliceUnitary U (k.seq Q)
  | @bobUnitary _ _ _ _ _ U _ k => .bobUnitary U (k.seq Q)

/-- The postcondition for sequential composition is the precondition of its continuation. -/
theorem ensures_seq (P : LOCCProtocol A B C D) (Q : LOCCProtocol C D E F)
    (ρ : Density (A ⊗ B)) (R : Density (E ⊗ F) → Prop) :
    (P.seq Q).Ensures ρ R ↔ P.Ensures ρ (fun σ => Q.Ensures σ R) := by
  induction P <;> simp [seq, Ensures, *]

/-- Postconditions can be weakened pointwise. -/
theorem Ensures.mono {P : LOCCProtocol A B C D} {ρ : Density (A ⊗ B)}
    {R S : Density (C ⊗ D) → Prop} (h : P.Ensures ρ R) (hrs : ∀ σ, R σ → S σ) :
    P.Ensures ρ S := by
  induction P with
  | terminal => exact hrs _ h
  | aliceMeasure _ _ _ ih | bobMeasure _ _ _ ih =>
    exact fun i hi => ih i (h i hi) hrs
  | aliceUnitary _ _ ih | bobUnitary _ _ ih => exact ih h hrs

/-- Exact conversions compose even when the protocols change the local systems. -/
theorem Transforms.seq {P : LOCCProtocol A B C D} {Q : LOCCProtocol C D E F}
    {ρ : Density (A ⊗ B)} {σ : Density (C ⊗ D)} {τ : Density (E ⊗ F)}
    (h : P.Transforms ρ σ) (g : Q.Transforms σ τ) : (P.seq Q).Transforms ρ τ :=
  (ensures_seq _ _ _ _).mpr (Ensures.mono h (by rintro _ rfl; exact g))

/-- A convex constraint valid on every possible branch also holds after the
classical outcome is forgotten. -/
theorem _root_.Qudit.Instrument.map_mem_of_conditional {H K : Qudit} {ι : Type*} [Fintype ι]
    (I : Instrument H K ι) (ρ : Density H) {s : Set (Operator K)} (hs : Convex ℝ s)
    (h : ∀ i (hi : 0 < I.probability ρ i), (I.conditional ρ i hi).op ∈ s) :
    (I.toChannel.map ρ).op ∈ s := by
  obtain ⟨j, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, I.probability ρ i ≠ 0 by rw [I.sum_probability]; exact one_ne_zero)
  have hj := (I.probability_nonneg ρ j).lt_of_ne hne.symm
  let σ := I.conditional ρ j hj
  rw [← I.mix_outputEnsemble ρ σ, Ensemble.op_mix_real]
  refine hs.sum_mem (fun i _ => Ensemble.weight_nonneg _ i) (Ensemble.sum_weight _) ?_
  intro i _
  change (if hi : 0 < I.probability ρ i then I.conditional ρ i hi else σ).op ∈ s
  split
  · exact h _ _
  · exact h j hj

private lemma map_mem_postprocess {H K L : Qudit} {ι : Type*} [Fintype ι]
    (I : Instrument H K ι) (Φ : ι → QuantumChannel K L) (ρ : Density H)
    {s : Set (Operator L)} (hs : Convex ℝ s)
    (h : ∀ i (hi : 0 < I.probability ρ i), ((Φ i).map (I.conditional ρ i hi)).op ∈ s) :
    ((I.postprocess Φ).toChannel.map ρ).op ∈ s := by
  apply Instrument.map_mem_of_conditional _ _ hs
  intro i hi
  have hp : 0 < I.probability ρ i := by simpa only [Instrument.probability_postprocess] using hi
  rw [I.conditional_postprocess Φ ρ i hp]
  exact h i hp

/-- Convex output constraints are preserved by forgetting the complete transcript. -/
theorem Ensures.map_mem {P : LOCCProtocol A B C D} {ρ : Density (A ⊗ B)}
    {s : Set (Operator (C ⊗ D))} (h : P.Ensures ρ (fun σ => σ.op ∈ s)) (hs : Convex ℝ s) :
    (P.toChannel.map ρ).op ∈ s := by
  induction P with
  | terminal => simpa only [toChannel, QuantumChannel.map_id, Ensures] using h
  | aliceMeasure _ _ _ ih | bobMeasure _ _ _ ih =>
    rw [toChannel]
    exact map_mem_postprocess _ _ _ hs (fun i hi => ih i (h i hi) hs)
  | aliceUnitary _ _ ih | bobUnitary _ _ ih =>
    rw [toChannel, QuantumChannel.map_comp]
    exact ih h hs

/-- A deterministic protocol has the same output when the transcript is discarded. -/
theorem Transforms.map_eq {P : LOCCProtocol A B C D} {ρ : Density (A ⊗ B)}
    {σ : Density (C ⊗ D)} (h : P.Transforms ρ σ) : P.toChannel.map ρ = σ := by
  have hs : P.Ensures ρ (fun τ => τ.op ∈ ({σ.op} : Set (Operator (C ⊗ D)))) :=
    Ensures.mono h (by rintro _ rfl; exact Set.mem_singleton _)
  exact Density.ext (hs.map_mem (convex_singleton _))

end LOCCProtocol

namespace Density

variable {A B C D E F : Qudit}

/-- The deterministic conversion relation induced by finite-round LOCC. -/
def LOCCConvertible (ρ : Density (A ⊗ B)) (σ : Density (C ⊗ D)) : Prop :=
  ∃ P : LOCCProtocol A B C D, P.Transforms ρ σ

@[refl]
theorem LOCCConvertible.refl (ρ : Density (A ⊗ B)) : ρ.LOCCConvertible ρ :=
  ⟨.terminal, rfl⟩

theorem LOCCConvertible.trans {ρ : Density (A ⊗ B)} {σ : Density (C ⊗ D)}
    {τ : Density (E ⊗ F)} (h : ρ.LOCCConvertible σ) (g : σ.LOCCConvertible τ) :
    ρ.LOCCConvertible τ := by
  obtain ⟨P, hp⟩ := h
  obtain ⟨Q, hq⟩ := g
  exact ⟨P.seq Q, hp.seq hq⟩

end Density

end Qudit
