/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

import FQFP.QuantumProgram.Examples.FourQubitCSS

/-! # Signed Clifford propagation and single-site CSS recovery -/

open CategoryTheory MonoidalCategory Qudit QuantumProgram QuantumProgram.CliffordT

namespace FQFP.Audit

/-- On the supported gate set the Boolean answer decides equality up to global phase. -/
theorem cliffordChannel {n : ℕ} (gs hs : List (Instruction n))
    (a b : List (Exact.Op n)) (ha : StraightLine.translate? Exact.lower gs = some a)
    (hb : StraightLine.translate? Exact.lower hs = some b) :
    (Tableau.checkChannel gs hs = some true ↔ (program gs).toChannel = (program hs).toChannel) ∧
    (Tableau.checkChannel gs hs = some false ↔
      (program gs).toChannel ≠ (program hs).toChannel) := by
  have t := Tableau.checkChannel_iff ha hb
  refine ⟨t, ?_⟩
  rw [ne_eq, ← t]
  simp [Tableau.checkChannel, ha, hb]

/-- Exchanging X and Z changes only the global phase. A Pauli changes a generator sign.
A T gate remains outside the domain even when the two lists coincide. -/
theorem cliffordBoundaries :
    let x := Instruction.onWire .x (0 : Fin 1)
    let z := Instruction.onWire .z (0 : Fin 1)
    let t := Instruction.onWire .t (0 : Fin 1)
    (program [x, z]).toChannel = (program [z, x]).toChannel ∧
      Tableau.checkChannel [z] [] = some false ∧ Tableau.checkChannel [t] [t] = none := by
  exact ⟨Tableau.checkChannel_sound (by decide), by decide⟩

open FourQubitCSS

/-- The encoder range is the entire joint positive eigenspace of XXXX and ZZZZ. -/
theorem cssSubspace (v : (qubitMemory 4).state) :
    v ∈ LinearMap.range encode.hom ↔
      (Tableau.Row.mk (n := 4) 15 0 0).operator v = v ∧
        (Tableau.Row.mk (n := 4) 0 15 0).operator v = v := by
  rw [mem_range_encode_iff, Bool.forall_bool]
  rfl

/-- Two binary Lüders instruments suffice for the feedback program. -/
theorem cssMeasurement (k : Fin 4) :
    (recovery k).toProgram.measure =
      ((checks.first.signInstrument checks.first_sq).bind fun _ =>
        checks.second.signInstrument checks.second_sq).reindex labels :=
  measure_eq_bind k

/-- Fix the recovery location before choosing the local channel or joint input. -/
theorem cssWithReference (k : Fin 4) (N : QuantumChannel Qubit Qubit)
    (T : Qudit) (ρ : Density (qubitMemory 2 ⊗ T)) :
    let noise := (Register.site (fun _ => Qubit) k).liftChannel N
    let encoded := ((QuantumChannel.ofIsometry encode).tensor (.id T)).map ρ
    let discard := QuantumChannel.partialTraceRight (qubitMemory 4) (std 4)
    let restore := discard.comp (recovery k).toProgram.recordedChannel
    (restore.tensor (.id T)).map ((noise.tensor (.id T)).map encoded) = encoded :=
  (corrects_local k N).map_tensor_id T ρ

end FQFP.Audit
