/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Optimize
public import FQFP.QuantumProgram.Circuit.Parametric.PhasePolynomial

/-!
# T-count reduction by collecting phases on equal parities

Translate CNOT, T, S and Z into the symbolic phase language. Recover native gates from
the resulting sums and fuse squares on the same accumulator before scoring the circuit.
-/

@[expose] public section

open Qudit

namespace QuantumProgram.CliffordT

variable {n : ℕ}

namespace Parity

open Parametric (PhaseAngle)

/-- Symbolic multiples of π/4 for native diagonal gates. -/
def encode : Instruction n → Option (List (Parametric.Instruction n))
  | ⟨.cnot, r⟩ => some [.cnot r]
  | ⟨.t, w⟩ => some [.phaseGate (.piMul (1 / 4)) w]
  | ⟨.s, w⟩ => some [.phaseGate .halfPi w]
  | ⟨.z, w⟩ => some [.phaseGate (.sum .halfPi .halfPi) w]
  | _ => none

private theorem t_angle : (PhaseAngle.piMul (1 / 4)).value = Real.pi / 4 := by
  simp [PhaseAngle.value]
  ring

private theorem z_angle : (PhaseAngle.sum .halfPi .halfPi).value = Real.pi := by
  simp [PhaseAngle.value]

private theorem encode_sound {g : Instruction n} {ys : List (Parametric.Instruction n)}
    (h : encode g = some ys) : Parametric.denote ys = g.program.toOperator := by
  obtain ⟨g, w⟩ := g
  cases g <;> cases h <;> simp only [StraightLine.denote_singleton]
  · change StraightLine.singleSiteLift (fun _ => Qubit) w
      (Qubit.phaseShift (PhaseAngle.sum .halfPi .halfPi).value) = _
    rw [z_angle, Qubit.phaseShift_pi]
    rfl
  · rfl
  · change StraightLine.singleSiteLift (fun _ => Qubit) w
      (Qubit.phaseShift (PhaseAngle.piMul (1 / 4)).value) = _
    rw [t_angle]
    rfl
  · rfl

/-- Only accept the symbolic constants produced by the native encoder. -/
def gates (w : Fin 1 ↪ Fin n) : PhaseAngle → Option (List (Instruction n))
  | .piMul q => if q = 1 / 4 then some [⟨.t, w⟩] else none
  | .halfPi => some [⟨.s, w⟩]
  | .sum a b => return (← gates w a) ++ (← gates w b)
  | _ => none

private theorem gates_sound (w : Fin 1 ↪ Fin n) (a : PhaseAngle) {ys : List (Instruction n)}
    (h : gates w a = some ys) :
    denote ys = (Parametric.Instruction.phaseGate a w).program.toOperator := by
  cases a with
  | piMul q =>
    simp only [gates] at h
    split at h
    · subst q
      obtain rfl := Option.some.inj h
      rw [denote_cons, denote_nil, one_mul,
        ← encode_sound (g := ⟨.t, w⟩) (ys := [.phaseGate (.piMul (1 / 4)) w]) rfl]
      simp only [StraightLine.denote_singleton]
    · contradiction
  | halfPi =>
    obtain rfl := Option.some.inj h
    rw [denote_cons, denote_nil, one_mul]
    rfl
  | sum a b =>
    rw [gates] at h
    obtain ⟨xs, hx, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, hz, he⟩ := Option.bind_eq_some_iff.mp ht
    obtain rfl := Option.some.inj he
    rw [denote_append, gates_sound w a hx, gates_sound w b hz, Parametric.phaseGate_mul]
    change StraightLine.singleSiteLift (fun _ => Qubit) w
      (Qubit.phaseShift (a.fuse b).value) = _
    rw [PhaseAngle.value_fuse]
    rfl
  | _ => contradiction
termination_by structural a

/-- Return a symbolic CNOT–phase block to the native instruction set. -/
def decode : Parametric.Instruction n → Option (List (Instruction n))
  | .cnot r => some [⟨.cnot, r⟩]
  | .phaseGate a w => gates w a
  | _ => none

private theorem decode_sound {g : Parametric.Instruction n} {ys : List (Instruction n)}
    (h : decode g = some ys) : denote ys = g.program.toOperator := by
  cases g with
  | cnot =>
    obtain rfl := Option.some.inj h
    rw [denote_cons, denote_nil, one_mul]
    rfl
  | phaseGate a w => exact gates_sound w a h
  | _ => contradiction

/-- This raw candidate may spend additional CNOTs to reduce the number of T gates. -/
def collect (gs : List (Instruction n)) : List (Instruction n) := Id.run do
  unless 2 ≤ gs.countP (Instruction.isGate .t) do return gs
  let some xs := StraightLine.translate? encode gs | return gs
  let some ys := Parametric.PhasePolynomial.sharedCandidate xs | return gs
  let some zs := StraightLine.translate? decode ys | return gs
  return fuseSquares zs

theorem denote_collect (gs : List (Instruction n)) : denote (collect gs) = denote gs := by
  unfold collect
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  exact (fuseSquares_spec _).denote_eq.trans
    ((StraightLine.denote_translate Parametric.Instruction.program Instruction.program
      decode_sound ‹_›).trans ((Parametric.PhasePolynomial.sharedCandidate_sound ‹_›).trans
        (StraightLine.denote_translate Instruction.program Parametric.Instruction.program
          encode_sound ‹_›)))

end Parity

/-- Resynthesize native CNOT–phase runs, leaving other instructions as barriers. -/
def collectPhases (gs : List (Instruction n)) :=
  StraightLine.mapRuns (fun g => (Parity.encode g).isSome) Parity.collect gs

theorem denote_collectPhases (gs : List (Instruction n)) :
    denote (collectPhases gs) = denote gs :=
  StraightLine.denote_mapRuns Instruction.program _ Parity.denote_collect gs

end QuantumProgram.CliffordT
