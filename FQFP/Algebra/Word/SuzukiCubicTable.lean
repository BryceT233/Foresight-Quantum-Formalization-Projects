/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Lie.BCH.SuzukiCubic
public import FQFP.Algebra.Word.CoeffTable
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Module

/-!
# The Suzuki cubic in word certificates

The quintic and septic certificates encode the parameter as a central letter.
The cubic relation involves only that letter, so its value is independent of
the scale and order of the two ordinary letters.
-/

@[expose] public section

namespace FQFP.SuzukiSepticCertificate

/-- An integer coefficient table with a central scalar and two ordered letters. -/
abbrev ParamTable := CoeffWordTable.Table ℤ (Option (Fin 2))

/-- The parameter's integral cubic relation. -/
def cubicRelationTable : ParamTable :=
  [([], 1), ([none], -12), ([none, none], 48), ([none, none, none], -60)]

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Evaluate a central-parameter table while preserving the ordinary letter order. -/
noncomputable def evaluate (p : ℝ) (letters : Fin 2 → A) (t : ParamTable) : A :=
  CoeffWordTable.eval (Int.castRingHom ℝ)
    (fun x ↦ match x with | none => p • 1 | some i => letters i) t

/-- The cubic relation evaluates to the sum of the cubed Suzuki stage weights. -/
lemma evaluate_cubicRelationTable (letters : Fin 2 → A) (p : ℝ) :
    evaluate p letters cubicRelationTable = BCH.suzukiCubicCoeff p • (1 : A) := by
  norm_num [evaluate, cubicRelationTable, CoeffWordTable.eval, BCH.suzukiCubicCoeff,
    smul_mul_assoc, smul_smul]
  module

end FQFP.SuzukiSepticCertificate
