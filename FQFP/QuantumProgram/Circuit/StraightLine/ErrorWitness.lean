/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/ApproxErrorTight.lean: input witnesses for a gate-error lower bound.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine.Approximate

/-! # Lower bounds and refutations for circuit approximation certificates -/

public section

open Qudit

namespace QuantumProgram.StraightLine

variable {G : Type*} {H : Qudit} {act : G → UnitaryProgram H} {xs ys : List G}
  {ε : ℚ≥0}

/-- A single input supplies a rigorous lower bound on the worst-case error. -/
lemma error_ge_of_input (act : G → UnitaryProgram H) (ys xs : List G) (v : UnitState H) :
    ‖denote act ys v.val - denote act xs v.val‖ ≤ ‖denote act ys - denote act xs‖ := by
  simpa only [LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply,
    Operator.norm_toContinuousLinearMap, v.norm_eq_one, mul_one] using
    (LinearMap.toContinuousLinearMap (denote act ys - denote act xs)).le_opNorm v.val

/-- A counterexample on one input rules out the proposed rational certificate. -/
lemma not_within_of_input (v : UnitState H)
    (h : (ε : ℝ) < ‖denote act ys v.val - denote act xs v.val‖) : ¬ Within act ε ys xs :=
  fun hw => h.not_ge ((error_ge_of_input act ys xs v).trans hw)

/-- Combine the observed lower bound with an independently certified upper bound. -/
lemma Within.error_mem_Icc (h : Within act ε ys xs) (v : UnitState H) :
    ‖denote act ys - denote act xs‖ ∈
      Set.Icc ‖denote act ys v.val - denote act xs v.val‖ (ε : ℝ) :=
  ⟨error_ge_of_input act ys xs v, h⟩

end QuantumProgram.StraightLine
