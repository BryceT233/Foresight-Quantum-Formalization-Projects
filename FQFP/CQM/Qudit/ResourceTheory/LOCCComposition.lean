/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/LOCCProtocol.lean: one-way protocols and their deterministic transformation
criterion, generalized here to allow different input and output systems.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.ResourceTheory.LOCC

/-!
# Composition of LOCC protocols and one-way communication

Sequential composition is associative on the protocol trees themselves. Forgetting the
classical transcript takes this composition to channel composition. A single round of
one-way communication pairs Alice's instrument with Bob's outcome-dependent unitary.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory DaggerCategory

namespace Qudit

variable {A B C D E F G H : Qudit}

/-- A channel common to all continuations can run after discarding the outcome. -/
theorem Instrument.toChannel_postprocess_comp {ι : Type*} [Fintype ι]
    (I : Instrument A B ι) (Φ : ι → QuantumChannel B C) (Ψ : QuantumChannel C D) :
    (I.postprocess (fun i => Ψ.comp (Φ i))).toChannel = Ψ.comp (I.postprocess Φ).toChannel := by
  apply QuantumChannel.ext
  apply LinearMap.ext
  intro X
  change (∑ i, (I.postprocess (fun i => Ψ.comp (Φ i))).branch i) X =
    Ψ.toSuperoperator ((∑ i, (I.postprocess Φ).branch i) X)
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  rfl

namespace LOCCProtocol

/-- Starting with the empty protocol leaves the continuation unchanged. -/
@[simp] theorem terminal_seq (P : LOCCProtocol A B C D) : terminal.seq P = P := rfl

/-- Stopping at every leaf adds no new round. -/
@[simp] theorem seq_terminal (P : LOCCProtocol A B C D) : P.seq terminal = P := by
  induction P <;> simp [seq, *]

/-- Composing three protocols in either order gives the same tree. -/
theorem seq_assoc (P : LOCCProtocol A B C D) (Q : LOCCProtocol C D E F)
    (R : LOCCProtocol E F G H) : (P.seq Q).seq R = P.seq (Q.seq R) := by
  induction P <;> simp [seq, *]

/-- Forgetting classical transcripts commutes with sequential composition. -/
theorem toChannel_seq (P : LOCCProtocol A B C D) (Q : LOCCProtocol C D E F) :
    (P.seq Q).toChannel = Q.toChannel.comp P.toChannel := by
  induction P <;> simp [seq, toChannel, *, QuantumChannel.comp_assoc, QuantumChannel.comp_id,
    Instrument.toChannel_postprocess_comp]

variable {n : ℕ} (I : Instrument A C (Fin n)) (V : Fin n → (B ⟶ D))
    [∀ i, IsUnitary (V i)]

/-- Alice makes one local measurement and sends the outcome to Bob, who applies
the corresponding unitary to his system. -/
def oneWay : LOCCProtocol A B C D :=
  .aliceMeasure n I fun i => .bobUnitary (V i) .terminal

/-- A one-way protocol succeeds deterministically exactly when Bob's correction
reaches the target for each positive-probability outcome of Alice's measurement. -/
theorem oneWay_transforms_iff (ρ : Density (A ⊗ B)) (σ : Density (C ⊗ D)) :
    (oneWay I V).Transforms ρ σ ↔
      ∀ i (hi : 0 < (I.tensorRight (QuantumChannel.id B)).probability ρ i),
        ((QuantumChannel.id C).tensor (QuantumChannel.ofIsometry (V i))).map
          ((I.tensorRight (QuantumChannel.id B)).conditional ρ i hi) = σ := Iff.rfl

/-- The channel of a one-way protocol applies Bob's correction before forgetting the label. -/
theorem toChannel_oneWay :
    (oneWay I V).toChannel =
      ((I.tensorRight (QuantumChannel.id B)).postprocess fun i =>
        (QuantumChannel.id C).tensor (QuantumChannel.ofIsometry (V i))).toChannel := by
  simp only [oneWay, toChannel, QuantumChannel.id_comp]

end LOCCProtocol

end Qudit
