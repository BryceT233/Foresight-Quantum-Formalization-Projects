/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.RUS.ThreeFifths
public import FQFP.QuantumProgram.Circuit.FixedPhase
public import FQFP.QuantumProgram.Logic.RepeatUntilSuccess.Instrument
public import FQFP.CQM.Qudit.Channel.Process.Semiadditive
import FQFP.CQM.Qudit.Channel.KrausComposition

/-! # A corrected phase measurement on any wire

Lift the four corrected operators before forming their completely positive maps.
This keeps the retry identity valid on data entangled with the other wires.
-/

@[expose] public noncomputable section

open Qudit Complex
open scoped ComplexConjugate

namespace QuantumProgram.ThreeFifths

variable {n : ℕ} (r : Fin 1 ↪ Fin n)

/-- Apply a corrected readout on the designated wire of the data register. -/
def readout (a b : Fin 2) : CPMap (qubitMemory n) (qubitMemory n) :=
  CPMap.conjugate ((Register.site (fun _ => Qubit) (r 0)).liftOperator (corrected a b))

/-- Keep success separate and forget which of the three corrected retries occurred. -/
def operation (i : Fin 2) : CPMap (qubitMemory n) (qubitMemory n) :=
  if i = 0 then readout r 0 0 else readout r 0 1 + readout r 1 0 + readout r 1 1

/-- The ideal phase instruction at this site. -/
def phase := FixedPhase.act angle (.inr (.inr r))

private theorem success (A : Operator (qubitMemory n)) :
    (operation r 0).toSuperoperator A =
      ((1 - 3 / 8 : ℝ) : ℂ) • (phase r).toChannel.toSuperoperator A := by
  let L := (Register.site (fun _ => Qubit) (r 0)).liftOperator
  change Superoperator.conjugate (L (corrected 0 0)) A = _
  have he : L (Qubit.phaseShift angle).asHom.hom = (phase r).toOperator :=
    (orderedLift_site (fun _ => Qubit) r 0 _).symm
  rw [corrected_success, map_smul, he, Superoperator.conjugate_smul, LinearMap.smul_apply]
  have hs : ((3 + I) / 4) * conj ((3 + I) / 4) = ((1 - 3 / 8 : ℝ) : ℂ) := by
    norm_num [map_ofNat]
    linear_combination -I_sq / 16
  rw [hs]
  rfl

private theorem restored (a b : Fin 2) (h : ¬(a = 0 ∧ b = 0)) (A : Operator (qubitMemory n)) :
    (readout r a b).toSuperoperator A = (1 / 8 : ℂ) • A := by
  let L := (Register.site (fun _ => Qubit) (r 0)).liftOperator
  change Superoperator.conjugate (L (corrected a b)) A = _
  rw [corrected_retry a b h, map_smul, map_one, Superoperator.conjugate_smul,
    LinearMap.smul_apply]
  have hs : ((1 - I) / 4) * conj ((1 - I) / 4) = 1 / 8 := by
    norm_num [map_ofNat]
    linear_combination -I_sq / 16
  have hid : Superoperator.conjugate (1 : Operator (qubitMemory n)) A = A := by
    rw [Superoperator.conjugate_apply, LinearMap.adjoint_one]
    rfl
  split <;> simp only [neg_mul, one_mul, map_neg, mul_neg, neg_neg, hs, hid]

private theorem failure (A : Operator (qubitMemory n)) :
    (operation r 1).toSuperoperator A = ((3 / 8 : ℝ) : ℂ) • A := by
  change (readout r 0 1).toSuperoperator A + (readout r 1 0).toSuperoperator A +
    (readout r 1 1).toSuperoperator A = _
  rw [restored r 0 1 (by decide), restored r 1 0 (by decide), restored r 1 1 (by decide),
    ← add_smul, ← add_smul]
  norm_num

/-- A trace-preserving instrument, including all readouts. -/
def instrument : Instrument (qubitMemory n) (qubitMemory n) (Fin 2) where
  operation := operation r
  tracePreserving A := by
    rw [Fin.sum_univ_two, LinearMap.add_apply, success, failure, Operator.trace,
      map_add, map_smul, map_smul]
    have ht := (phase r).toChannel.tracePreserving A
    unfold Operator.trace at ht
    rw [ht]
    simp only [Operator.trace, smul_eq_mul, ofReal_sub, ofReal_one]
    ring

/-- Each attempt succeeds with probability 5/8 and otherwise permits a fresh retry. -/
theorem implements :
    RepeatUntilSuccess.Implements (instrument r) (phase r).toChannel (3 / 8) :=
  ⟨success r, failure r⟩

end QuantumProgram.ThreeFifths
