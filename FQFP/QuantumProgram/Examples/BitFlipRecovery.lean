/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Syndrome
public import FQFP.QuantumProgram.Examples.BitFlipStabilizer
import FQFP.CQM.Qudit.Channel.Process.Tomography

/-!
# Exact recovery of the three-qubit bit-flip code

The same four-outcome program corrects every trace-preserving noise process
whose Kraus operators lie in the span of the identity and the three single bit
flips. On a definite error the program also records its label exactly.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Qudit

namespace QuantumProgram.BitFlipCode

/-- Measure the two parities and apply the indicated single-site correction. -/
def recovery : ProjectiveRecovery (qubitMemory 3) 4 where
  syndrome := syndrome
  isStarProjection_syndrome := isStarProjection_syndrome
  sum_syndrome := sum_syndrome
  correction := correction

/-- The measured recovery with the four possible messages retained. -/
def program := recovery.toProgram

/-- Two sequential binary stabilizer measurements implement the program's
four-outcome measurement, with the same post-measurement states. -/
theorem measure_eq_bind_parities :
    program.measure = ((parityInstrument 0).bind fun _ => parityInstrument 1).reindex
      parityEquiv :=
  syndromeInstrument_eq_bind_parities recovery.syndrome_normalized

/-- A channel that applies the indicated error. Zero denotes the identity. -/
def flipChannel (j : Fin 4) : QuantumChannel (qubitMemory 3) (qubitMemory 3) :=
  (correction j).toChannel

/-- Classical basis state for the syndrome label. -/
def labelState (j : Fin 4) : Density (std 4) := Density.pure (UnitState.ofBasis (ZBasis 4) j)

/-- Simultaneous correction by the four physical branches of the program. -/
theorem correctsErrors : CorrectsErrors encode error recovery.branchOperator :=
  fun i j => ⟨_, corrects i j⟩

/-- The repeated-bit code satisfies the algebraic error-correction conditions. -/
theorem knillLaflamme : KnillLaflamme encode error :=
  correctsErrors.knillLaflamme recovery.normalized

/-- On a definite error the output is exactly the encoded state and its error
label. The observed message reveals no information about the encoded qubit. -/
theorem recorded_flip (j : Fin 4) (ρ : Density Qubit) :
    program.recordedChannel.map ((flipChannel j).map (ρ.map encode)) =
      (ρ.map encode).tensor (labelState j) := by
  have hb (i : Fin 4) :
      recovery.toInstrument.branch i ((flipChannel j).map (ρ.map encode)).op =
        (if i = j then 1 else 0 : ℂ) • (ρ.map encode).op := by
    rw [recovery.toInstrument_branch]
    change (Superoperator.conjugate (recovery.branchOperator i) ∘ₗ
      Superoperator.conjugate (error j) ∘ₗ Superoperator.conjugate encode.hom) ρ.op =
        _ • Superoperator.conjugate encode.hom ρ.op
    rw [← Superoperator.conjugate_comp, ← Superoperator.conjugate_comp,
      show recovery.branchOperator i ∘ₗ error j ∘ₗ encode.hom =
        (if i = j then 1 else 0 : ℂ) • encode.hom from corrects i j,
      Superoperator.conjugate_smul, LinearMap.smul_apply]
    split <;> simp
  apply Density.ext
  rw [program, recovery.recordedChannel_eq_record, QuantumChannel.op_map,
    Instrument.record_apply, Density.op_tensor]
  simp only [hb, Operator.tensor_smul_left]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- Forgetting the record restores the encoded qubit as a channel identity. -/
theorem corrects_flip (j : Fin 4) :
    recovery.toChannel.Corrects encode (flipChannel j) := by
  rw [← recovery.forget_record, QuantumChannel.Corrects]
  apply QuantumChannel.ext_map_pure
  intro v
  simp only [QuantumChannel.map_comp, QuantumChannel.map_ofIsometry,
    QuantumChannel.map_partialTraceRight]
  rw [← program, recorded_flip, Density.partialTraceRight_tensor]

variable {ι : Type*} [Fintype ι] {F : ι → Operator (qubitMemory 3)}

/-- Arbitrary coherent combinations are allowed in each noise branch.
Only the whole family must preserve trace. -/
theorem corrects_span (hF : ∑ i, (F i).adjoint ∘ₗ F i = 1)
    (hs : ∀ i, F i ∈ Submodule.span ℂ (Set.range error)) :
    recovery.toChannel.Corrects encode (.ofKraus F hF) :=
  (correctsErrors_iff_corrects hF recovery.normalized).mp (correctsErrors.of_mem_span hs)

/-- Running the actual feedback program and discarding the classical label
restores the encoded state including its correlations with an arbitrary reference. -/
theorem corrects_span_withReference (hF : ∑ i, (F i).adjoint ∘ₗ F i = 1)
    (hs : ∀ i, F i ∈ Submodule.span ℂ (Set.range error)) (T : Qudit) (ρ : Density (Qubit ⊗ T)) :
    let N := QuantumChannel.ofKraus F hF
    let D := (QuantumChannel.partialTraceRight (qubitMemory 3) (std 4)).comp program.recordedChannel
    let encoded := ((QuantumChannel.ofIsometry encode).tensor (QuantumChannel.id T)).map ρ
    (D.tensor (QuantumChannel.id T)).map ((N.tensor (QuantumChannel.id T)).map encoded) =
      encoded := by
  intro N D encoded
  unfold D program
  rw [recovery.forget_record]
  exact (corrects_span hF hs).map_tensor_id T ρ

end QuantumProgram.BitFlipCode
