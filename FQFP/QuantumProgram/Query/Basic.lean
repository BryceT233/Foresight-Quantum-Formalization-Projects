/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/BitOracleQueryCircuit.lean and
AxQM/Postulates/API/SearchLowerBoundMultiSolution.lean: queryPureState and searchSetQueryState
share run. The prepared input includes any initial gate. We use FQFP unit states directly.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.POVM

/-! # Pure query algorithms with an input-independent unitary schedule -/

@[expose] public noncomputable section

open Qudit

namespace QuantumProgram.Query

variable {H : Qudit}

/-- Each step calls the same oracle once and then applies the next fixed gate. -/
def run (ψ : UnitState H) (U : ℕ → H.state ≃ₗᵢ[ℂ] H.state)
    (O : H.state ≃ₗᵢ[ℂ] H.state) : ℕ → UnitState H
  | 0 => ψ
  | k + 1 => ⟨U k (O (run ψ U O k).val), by
      rw [state.normalized_iff_norm_eq_one, LinearIsometryEquiv.norm_map,
        LinearIsometryEquiv.norm_map, UnitState.norm_eq_one]⟩

/-- State vector after the last oracle call and its following gate. -/
theorem run_succ (ψ : UnitState H) (U : ℕ → H.state ≃ₗᵢ[ℂ] H.state)
    (O : H.state ≃ₗᵢ[ℂ] H.state) (k : ℕ) :
    (run ψ U O (k + 1)).val = U k (O (run ψ U O k).val) := rfl

end QuantumProgram.Query
