/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

import FQFP.QuantumProgram.Circuit.CliffordT.Sampling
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

open Tableau in
/-- Uniform tapes give the physical record distribution. Normalizing a possible
branch recovers a state stabilized by every output Z row. -/
theorem adaptiveClifford {n k : ℕ} (c : Tableau.Circuit n) (bs : List Bool)
    (hk : c.height ≤ k) :
    let t := Frame.initial n
    let r := c.run t bs
    let X := c.branch bs (Frame.zeroState n).op
    (Circuit.average k (fun l => if (c.sample t l).1 = bs then 1 else 0) : ℂ) = X.trace ∧
      (r.mass : ℂ) = X.trace ∧
      (X.trace ≠ 0 → ∀ i : Fin n,
        r.frame.zs[i.val].operator * (X.trace⁻¹ • X) = X.trace⁻¹ • X) ∧
      ∀ l, (c.sample t l).2 * (n + 1) ≤ 5 * c.height * (n + 1) ^ 2 := by
  intro t r X
  refine ⟨c.sample_probability bs hk, (c.probability bs).symm, ?_, ?_⟩
  · intro hn i
    have hp : r.mass ≠ 0 := by
      intro h
      apply hn
      rw [show X.trace = (r.mass : ℂ) from c.probability bs, h, Rat.cast_zero]
    obtain ⟨σ, hs, he⟩ := c.conditional bs hp
    change σ.op = X.trace⁻¹ • X at he
    rw [← he]
    exact hs.fixed i
  · intro l
    rw [c.sample_work]
    exact c.run_width_work _ _

open Tableau in
/-- On a potentially short tape, count a failure as zero in the event
indicator. No conditioning on successful runs is allowed. -/
theorem checkedClifford {n k : ℕ} (c : Tableau.Circuit n) (bs : List Bool)
    (hk : bs.length ≤ k) :
    let t := Frame.initial n
    (Circuit.average k (fun l =>
      if (c.sample? t l).map Prod.fst = some bs then 1 else 0) : ℂ) =
        (c.branch bs (Frame.zeroState n).op).trace ∧
      ∀ l w, c.sample? t l = some (bs, w) → w = (c.run t bs).work :=
  ⟨c.sample?_probability bs hk, fun l w => c.sample?_work _ l bs w⟩

end FQFP.Audit
