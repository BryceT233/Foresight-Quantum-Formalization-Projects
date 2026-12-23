/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Parametric

/-!
# Exact periods of rational multiples of π

Only inspect explicit syntax. Arbitrary real parameters and Euler coordinates are opaque.
-/

@[expose] public section

namespace QuantumProgram.Parametric

open Complex Qudit

/-- Recover an exact rational coefficient of π, including in mixed symbolic sums. -/
def PhaseAngle.piCoeff? : PhaseAngle → Option ℚ
  | .radians _ | .euler .. => none
  | .piMul q => some q
  | .halfPi => some (1 / 2)
  | .negHalfPi => some (-1 / 2)
  | .sum a b => return (← a.piCoeff?) + (← b.piCoeff?)

theorem PhaseAngle.value_of_piCoeff {a : PhaseAngle} {q : ℚ} (h : a.piCoeff? = some q) :
    a.value = q * Real.pi := by
  cases a with
  | radians | euler => contradiction
  | piMul => cases h; rfl
  | halfPi | negHalfPi =>
    cases h
    simp only [value]
    push_cast
    ring
  | sum a b =>
    obtain ⟨i, hi, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj hk
    rw [value, value_of_piCoeff hi, value_of_piCoeff hj, Rat.cast_add, add_mul]
termination_by structural a

/-- Test divisibility by a full turn, including negative and zero angles. -/
def PhaseAngle.isFullTurn (a : PhaseAngle) : Bool :=
  match a.quarterTurns? with
  | some k => decide (k = 0)
  | none =>
    match a.piCoeff? with
    | none => false
    | some q => decide (q = (⌊q / 2⌋ : ℤ) * 2)

/-- A zero quarter-turn residue suffices for the full-turn test. -/
theorem PhaseAngle.isFullTurn_of_quarterTurns {a : PhaseAngle} (h : a.quarterTurns? = some 0) :
    a.isFullTurn = true := by
  simp [isFullTurn, h]

theorem PhaseAngle.exp_of_isFullTurn {a : PhaseAngle} (h : a.isFullTurn = true) :
    exp (a.value * I) = 1 := by
  unfold isFullTurn at h
  split at h
  · rename_i k hk
    obtain rfl := of_decide_eq_true h
    have e : Qubit.phaseShift a.value = 1 := by simp [phaseShift_of_quarterTurns hk]
    have hd := congrArg (fun u => endToMatrix 2 u 1 1) e
    simpa [Qubit.phaseShift, endToMatrix_matrixToEnd] using hd
  · split at h
    · contradiction
    · rename_i q hq
      rw [value_of_piCoeff hq]
      apply exp_eq_one_iff.mpr
      refine ⟨⌊q / 2⌋, ?_⟩
      conv => lhs; rw [of_decide_eq_true h]
      push_cast
      ring

variable {n : ℕ}

/-- Drop a phase only with an exact proof of its period, including for scalar gates. -/
def Instruction.isFullTurn : Instruction n → Bool
  | .phaseGate a _ | .scalarGate a => a.isFullTurn
  | _ => false

theorem Instruction.toOperator_of_isFullTurn {g : Instruction n} (h : g.isFullTurn = true) :
    g.program.toOperator = 1 := by
  cases g with
  | h | cnot => contradiction
  | scalarGate a => rw [toOperator_scalarGate, PhaseAngle.exp_of_isFullTurn h, one_smul]
  | phaseGate a r =>
    have e : Qubit.phaseShift a.value = 1 := by
      apply (endToMatrix 2).injective
      simp [Qubit.phaseShift, endToMatrix_matrixToEnd, Matrix.one_fin_two,
        PhaseAngle.exp_of_isFullTurn (a := a) h]
    change StraightLine.singleSiteLift (fun _ => Qubit) r (Qubit.phaseShift a.value) = 1
    rw [e, map_one]

end QuantumProgram.Parametric
