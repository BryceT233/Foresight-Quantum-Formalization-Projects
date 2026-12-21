/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch9/Problem9_1.lean: distinguish the printed identity from its correction.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Error.Alberti

/-! # Check the two readings of the fidelity formula in Problem 9.1 -/

open Qudit

namespace FQFP.Audit

/-- The right side uses all positive definite tests, with no normalization constraint. -/
noncomputable def albertiInfimum {H : Qudit} (ρ σ : Density H) : ℝ :=
  sInf {z : ℝ | ∃ P : Operator H, IsStrictlyPositive P ∧
    (P * ρ.op).trace.re * (Ring.inverse P * σ.op).trace.re = z}

/-- The printed left side uses the root fidelity. -/
def albertiOriginal : Prop :=
  ∀ (H : Qudit) (ρ σ : Density H), ρ.fidelity σ = albertiInfimum ρ σ

/-- The same infimum with the square on the left. -/
def albertiCorrected : Prop :=
  ∀ (H : Qudit) (ρ σ : Density H), ρ.fidelity σ ^ 2 = albertiInfimum ρ σ

/-- A qubit pair already contradicts the universal statement. -/
theorem refutesAlbertiOriginal : ¬ albertiOriginal := by
  obtain ⟨ρ, σ, h⟩ := Density.exists_sInf_lt_fidelity
  exact fun h0 => h.ne (h0 Qubit ρ σ).symm

/-- No invertibility or commutativity assumption on the two states is required. -/
theorem provesAlbertiCorrected : albertiCorrected :=
  fun _ ρ σ => ρ.fidelity_sq_eq_sInf σ

end FQFP.Audit
