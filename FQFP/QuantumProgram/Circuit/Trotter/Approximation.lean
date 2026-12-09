/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine.Approximate
public import FQFP.QuantumProgram.Circuit.Trotter

/-! # Trotter simulation as a budgeted straight-line replacement -/

@[expose] public section

open Qudit

namespace QuantumProgram

variable {S : Qudit} {m : ℕ} (h : Fin m → selfAdjoint (Operator S))

/-- Approximate one joint Hamiltonian rotation by its list of elementary term rotations.
The rational tolerance is the error charged to subsequent straight-line passes. -/
noncomputable def trotterApproximation (t : ℝ) (ε : ℚ≥0) (hε : 0 < ε) :
    StraightLine.Approximation id [hamiltonianGate (∑ j, h j) t] := by
  let steps := trotterSteps h t ε
  let slice := (List.finRange m).map fun j => hamiltonianGate (h j) (t / steps)
  refine ⟨(List.replicate steps ()).flatMap (fun _ => slice), ε, ?_⟩
  have hs : StraightLine.denote id slice = (trotterStep h (t / steps)).toOperator := by
    simp only [StraightLine.denote, StraightLine.program, List.map_id_fun, id_eq]
    rfl
  unfold StraightLine.Within
  rw [StraightLine.denote_flatMap (fun _ : Unit => trotterStep h (t / steps)) id
    (fun _ => slice) (fun _ => hs), StraightLine.denote_singleton]
  have total : (∑ j, h j).val = ∑ j, (h j).val :=
    map_sum (selfAdjoint (Operator S)).subtype h Finset.univ
  have bound := trotterSimulation_error_le h t (ε := (ε : ℝ)) (by exact_mod_cast hε)
  simp only [StraightLine.denote, StraightLine.program, List.map_replicate, id_eq,
    toOperator_hamiltonianGate, hamiltonianRotation_val, hamiltonianGenerator, total]
  rw [← Complex.coe_smul, smul_smul, mul_comm (t : ℂ)]
  exact bound

end QuantumProgram
