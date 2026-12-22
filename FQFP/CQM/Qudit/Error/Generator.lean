/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.UnitaryEvolution
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Unitary

/-! # A bounded Hamiltonian for any unitary

For the synthesis problem of Nielsen and Chuang, Problem 4.3(1), use the negative
principal argument. This gives a norm bound of π, allowing both signs of energy.
-/

public section

namespace Qudit.Operator

open NormedSpace

/-- A unit-time Schrödinger generator with a uniform norm bound, including at eigenvalue -1. -/
theorem exists_generator_norm_le_pi {H : Qudit} (U : unitary (Operator H)) :
    ∃ A : selfAdjoint (Operator H), ‖A.val‖ ≤ Real.pi ∧ exp (-Complex.I • A.val) = U.val := by
  let e : Operator H ≃⋆ₐ[ℂ] (H.state →L[ℂ] H.state) :=
    .ofAlgEquiv (Module.End.toContinuousLinearMap H.state) (fun _ => rfl)
  let V : unitary (H.state →L[ℂ] H.state) := ⟨e U.val, Unitary.map_mem e U.property⟩
  let B := Unitary.borelArg V
  have hb : IsSelfAdjoint (e.symm B.val) := by
    rw [IsSelfAdjoint, ← map_star, B.property]
  refine ⟨⟨-e.symm B.val, hb.neg⟩, ?_, ?_⟩
  · change ‖-e.symm B.val‖ ≤ _
    rw [norm_neg]
    exact Unitary.norm_borelArg_le_pi V
  · apply e.injective
    change e.toStarAlgHom (exp (-Complex.I • -e.symm B.val)) = _
    rw [neg_smul, smul_neg, neg_neg, e.toStarAlgHom.map_exp, map_smul]
    change exp (Complex.I • e (e.symm B.val)) = _
    rw [e.apply_symm_apply]
    exact Unitary.exp_I_smul_borelArg V

end Qudit.Operator
