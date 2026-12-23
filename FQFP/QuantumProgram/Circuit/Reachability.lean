/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/UniversalityReduction.lean, Evolution.realizes_of_universal.
reachable_le uses the generator reduction with explicit FQFP instruction witnesses.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Equivalence
public import FQFP.QuantumProgram.Circuit.Parametric
import FQFP.QuantumProgram.Circuit.PauliString.Synthesis

/-! # Exact and approximate reachability

Words are in execution order. Use the exact submonoid before coherent control.
The projective submonoid permits a single phase on the whole operator.
-/

@[expose] public section

open Qudit

namespace QuantumProgram.StraightLine

variable {H : Qudit} {G : Type*} (act : G → UnitaryProgram H)

/-- Operators of finite words, including the empty word. -/
def reachable : Submonoid (Operator H) where
  carrier := {U | ∃ xs, denote act xs = U}
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨xs, rfl⟩ ⟨ys, rfl⟩
    exact ⟨ys ++ xs, denote_append ..⟩

/-- A single instruction is a witness of reachability. -/
theorem mem_reachable (g : G) : (act g).toOperator ∈ reachable act :=
  ⟨[g], denote_singleton ..⟩

/-- A resource closed under composition need only implement the generators. -/
theorem reachable_le {S : Submonoid (Operator H)} :
    reachable act ≤ S ↔ ∀ g, (act g).toOperator ∈ S := by
  refine ⟨fun h g => h (mem_reachable act g), fun h U hU => ?_⟩
  obtain ⟨xs, rfl⟩ := hU
  induction xs with
  | nil => exact S.one_mem
  | cons g xs ih => rw [denote_cons]; exact S.mul_mem ih (h g)

/-- Words up to a common unit scalar, for use as unconditionally executed channels. -/
def projective : Submonoid (Operator H) where
  carrier := {U | ∃ (xs : List G) (z : ℂ), ‖z‖ = 1 ∧ U = z • denote act xs}
  one_mem' := ⟨[], 1, norm_one, by rw [one_smul, denote_nil]⟩
  mul_mem' := by
    rintro _ _ ⟨xs, z, hz, rfl⟩ ⟨ys, w, hw, rfl⟩
    refine ⟨ys ++ xs, z * w, by rw [norm_mul, hz, hw, one_mul], ?_⟩
    rw [denote_append, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Every exact realization also realizes the channel. -/
theorem reachable_le_projective : reachable act ≤ projective act := by
  rintro _ ⟨xs, rfl⟩
  exact ⟨xs, 1, norm_one, (one_smul _ _).symm⟩

/-- Membership up to phase is exactly channel implementation by some finite word. -/
theorem mem_projective_iff (p : UnitaryProgram H) :
    p.toOperator ∈ projective act ↔ ∃ xs, p.toChannel = (program act xs).toChannel :=
  exists_congr fun _ => UnitaryProgram.toChannel_eq_iff_exists_phase.symm

/-- All unitaries are limits of operators in the specified resource model. -/
def ApproximatelyUniversal (S : Submonoid (Operator H)) : Prop :=
  ∀ U : unitary (Operator H), U.val ∈ S.topologicalClosure

/-- An approximate implementation of each generator transfers universality. -/
theorem ApproximatelyUniversal.of_generators {S : Submonoid (Operator H)}
    (hu : ApproximatelyUniversal (reachable act))
    (h : ∀ g, (act g).toOperator ∈ S.topologicalClosure) :
    ApproximatelyUniversal S :=
  fun U => (reachable act).topologicalClosure_minimal ((reachable_le act).mpr h)
    S.isClosed_topologicalClosure (hu U)

/-- A finite word at any positive tolerance characterizes operator-norm density. -/
theorem approximatelyUniversal_iff :
    ApproximatelyUniversal (reachable act) ↔
      ∀ (U : unitary (Operator H)) (ε : ℝ), 0 < ε →
        ∃ xs, ‖denote act xs - U.val‖ < ε := by
  constructor
  · intro h U ε he
    obtain ⟨_, ⟨xs, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp (h U) ε he
    exact ⟨xs, by rwa [dist_comm, dist_eq_norm] at hx⟩
  · intro h U
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨xs, hx⟩ := h U ε he
    exact ⟨_, ⟨xs, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩

/-- The parameterized instruction set is universal in operator norm, even on zero wires. -/
theorem parametric_universal (n : ℕ) :
    ApproximatelyUniversal (reachable (Parametric.Instruction.program (n := n))) := by
  apply (approximatelyUniversal_iff _).mpr
  intro U ε he
  obtain ⟨xs, hx, _⟩ := PauliString.exists_unitary_synthesis_length U (half_pos he)
  exact ⟨xs, hx.trans_lt (half_lt_self he)⟩

end QuantumProgram.StraightLine
