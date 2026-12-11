/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.Shor.ControlledXor
public import FQFP.QuantumProgram.Examples.Shor.CycleSlice

/-!
# Checking first-round state preparation in a semiclassical Shor circuit

The wire numbers and gate fields follow `evaluator.ir` in RSA_Shor_autooptimization.
A slice contains the circuit header, its actual cycle count `m`, and its complete first
cycle. Only the common-control CNOT preparation is recognized. The remaining cycles,
sampling and classical postprocessing are outside this certificate.
-/

@[expose] public section

namespace QuantumProgram.Shor

/-- A circuit slice submitted to the first-round preparation checker. -/
abbrev FirstRound := CycleSlice

namespace FirstRound

export CycleSlice (mk)

/-- Number of physical wires following the control. -/
def tailWidth (r : FirstRound) : Nat := r.numQubits - 1

/-- Read a work-register bit in little-endian order, retaining the supplied spectator word. -/
def word (r : FirstRound) (value : Nat) (spectators : Fin r.tailWidth → Fin 2)
    (i : Fin r.tailWidth) : Fin 2 :=
  if i.val < r.workWidth then (if value.testBit i.val then 1 else 0) else spectators i

/-- Enforce the public layout, valid modular base and descending-power first-round convention. -/
def validHeader (r : FirstRound) : Bool :=
  r.validCycle && r.cycle.roundIndex == 0

/-- Read the physical target of a common-control CNOT as an index in the tail. -/
def decodeGate (r : FirstRound) (g : RawGate) : Option (Fin r.tailWidth) :=
  match g with
  | ⟨"CNOT", [0, t + 1]⟩ => if h : t < r.tailWidth ∧ t < r.workWidth then some ⟨t, h.1⟩ else none
  | _ => none

/-- Decode all gates, preserving order. Only CNOTs from wire zero to a work wire qualify. -/
def decodeTargets (r : FirstRound) : Option (List (Fin r.tailWidth)) :=
  r.cycle.gates.mapM r.decodeGate

private theorem decodeGate_some {r : FirstRound} {g : RawGate} {t : Fin r.tailWidth}
    (h : r.decodeGate g = some t) : g = ⟨"CNOT", [0, t.val + 1]⟩ := by
  unfold decodeGate at h
  split at h
  · split at h
    · cases Option.some.inj h
      rfl
    · contradiction
  · contradiction

private theorem decodeList_some (r : FirstRound) (gs : List RawGate) {ts : List (Fin r.tailWidth)}
    (h : gs.mapM r.decodeGate = some ts) :
    gs = ts.map (fun t => ⟨"CNOT", [0, t.val + 1]⟩) := by
  induction gs generalizing ts with
  | nil =>
    have he : [] = ts := Option.some.inj h
    simp [← he]
  | cons g gs ih =>
    cases hg : r.decodeGate g <;> cases ht : gs.mapM r.decodeGate <;>
      simp [List.mapM_cons, hg, ht] at h
    subst ts
    simp [decodeGate_some hg, ih ht]

/-- Inspect the gate list against the independently computed first multiplier.
Returns its decoded targets in the original order upon success. -/
def check (r : FirstRound) : Option (List (Fin r.tailWidth)) := do
  guard r.validHeader
  let ts ← r.decodeTargets
  let v := roundMultiplier r.N r.a (r.m - 1)
  if ts.Nodup ∧ ∀ i, i ∈ ts ↔ r.word 1 0 i ≠ r.word v 0 i then some ts else none

private theorem check_spec {r : FirstRound} {ts : List (Fin r.tailWidth)}
    (h : r.check = some ts) :
    r.validHeader = true ∧ r.decodeTargets = some ts ∧ ts.Nodup ∧
      ∀ i, i ∈ ts ↔ r.word 1 0 i ≠ r.word (roundMultiplier r.N r.a (r.m - 1)) 0 i := by
  cases hh : r.validHeader with
  | false => simp [check, hh, guard] at h
  | true =>
    cases ht : r.decodeTargets with
    | none => simp [check, hh, ht, guard] at h
    | some xs =>
      obtain ⟨hm, rfl⟩ : (_ ∧ _) ∧ xs = ts := by simpa [check, hh, ht, guard] using h
      exact ⟨rfl, rfl, hm⟩

/-- The witness accounts for every raw opcode and physical operand in execution order. -/
theorem check_gates {r : FirstRound} {ts : List (Fin r.tailWidth)} (h : r.check = some ts) :
    r.cycle.gates = ts.map (fun t => ⟨"CNOT", [0, t.val + 1]⟩) :=
  decodeList_some r _ (check_spec h).2.1

/-- On every accepted slice the decoded physical circuit prepares the first modular power
with the correct relative phase. The input work word is one and spectator bits are arbitrary. -/
theorem check_basis {r : FirstRound} {ts : List (Fin r.tailWidth)} (h : r.check = some ts)
    (b : Fin 2) (s : Fin r.tailWidth → Fin 2) :
    r.decodeTargets = some ts ∧
      CliffordT.denote (ts.map headCnot) (controlledBasis b (r.word 1 s)) =
        controlledBasis b
          (if b = 0 then r.word 1 s else r.word (r.a ^ (2 ^ (r.m - 1)) % r.N) s) := by
  obtain ⟨_, hdecode, hd, hm⟩ := check_spec h
  refine ⟨hdecode, prepare_basis _ _ _ hd (fun i => ?_) b⟩
  rw [hm, roundMultiplier_eq]
  by_cases hi : i.val < r.workWidth <;> simp [word, hi]

/-- Linear extension to a coherent control, including its relative phase. -/
theorem check_superposition {r : FirstRound} {ts : List (Fin r.tailWidth)}
    (h : r.check = some ts) (α β : ℂ) (s : Fin r.tailWidth → Fin 2) :
    CliffordT.denote (ts.map headCnot)
        (α • controlledBasis 0 (r.word 1 s) + β • controlledBasis 1 (r.word 1 s)) =
      α • controlledBasis 0 (r.word 1 s) +
        β • controlledBasis 1 (r.word (r.a ^ (2 ^ (r.m - 1)) % r.N) s) := by
  simp only [map_add, map_smul, (check_basis h 0 s).2, (check_basis h 1 s).2,
    one_ne_zero, ↓reduceIte]

end FirstRound
end QuantumProgram.Shor
