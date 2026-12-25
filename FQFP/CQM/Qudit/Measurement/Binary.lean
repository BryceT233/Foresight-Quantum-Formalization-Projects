/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg, Leonardo A. Lessa, Rodolfo R. Soldati
-/

/-
leanprover-community/physlib @ 101e93cf91f0304f5ab9bfbfdec6cebcc031f7cd
QuantumInfo/ResourceTheory/HypothesisTesting.lean: the single-alternative Rényi converse bound.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.POVM
import Mathlib.Tactic.FinCases

/-! # The binary measurement of an effect -/

@[expose] public noncomputable section

namespace Qudit.POVM

variable {H : Qudit}

/-- Test an effect, with outcome zero denoting acceptance. -/
def binary (T : Set.Icc (0 : Operator H) 1) : POVM H (Fin 2) where
  op := ![T.val, 1 - T.val]
  positive i := by
    fin_cases i
    · exact LinearMap.nonneg_iff_isPositive.mp T.property.1
    · exact LinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr T.property.2)
  sum_op := by simp [Fin.sum_univ_two]

end Qudit.POVM
