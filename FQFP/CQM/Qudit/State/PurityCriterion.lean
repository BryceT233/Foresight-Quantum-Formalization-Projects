/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch2/Exercise2_71.lean: State.purity_le_one and State.purity_eq_one_iff_isPure
become Density.purity_le_one and Density.purity_eq_one_iff_isPure. The equality proof
counts positive eigenvalues using FQFP's rank criterion.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Pure
public import FQFP.CQM.Qudit.State.Purity

/-! # The purity criterion (Nielsen and Chuang, Exercise 2.71) -/

public section

namespace Qudit.Density

variable {H : Qudit}

private lemma eigenvalue_sq_le (ρ : Density H) (i : Fin (Module.finrank ℂ H.state)) :
    ρ.eigenvalue i ^ 2 ≤ ρ.eigenvalue i := by
  rw [sq]
  exact mul_le_of_le_one_right (ρ.eigenvalue_nonneg i) (ρ.eigenvalue_le_one i)

/-- The purity of a density operator is at most one. -/
theorem purity_le_one (ρ : Density H) : ρ.purity ≤ 1 := by
  rw [purity_eq_sum_sq, ← ρ.sum_eigenvalue]
  exact Finset.sum_le_sum fun i _ => eigenvalue_sq_le ρ i

/-- Purity reaches one precisely for a pure state, in any finite dimension. -/
theorem purity_eq_one_iff_isPure (ρ : Density H) : ρ.purity = 1 ↔ ρ.IsPure := by
  constructor
  · intro h
    rw [purity_eq_sum_sq, ← ρ.sum_eigenvalue,
      Finset.sum_eq_sum_iff_of_le fun i _ => eigenvalue_sq_le ρ i] at h
    have he (i : ρ.PositiveEigenIndex) : ρ.eigenvalue i.val = 1 :=
      (eq_zero_or_one_of_sq_eq_self (h i.val (Finset.mem_univ _))).resolve_left i.property.ne'
    have ht := ρ.sum_eigenvalue
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < ρ.eigenvalue i) ρ.eigenvalue,
      Finset.sum_eq_zero (s := Finset.univ) (f := fun i : {i // ¬0 < ρ.eigenvalue i} =>
        ρ.eigenvalue i.val) (fun i _ => le_antisymm (not_lt.mp i.property)
          (ρ.eigenvalue_nonneg i.val)), add_zero] at ht
    rw [isPure_iff_finrank_range_eq_one, ← card_positiveEigenIndex]
    simpa [he] using ht
  · rintro ⟨v, rfl⟩
    rw [purity, sq, pure_mul_self]
    exact congrArg Complex.re (pure v).trace_one

end Qudit.Density
