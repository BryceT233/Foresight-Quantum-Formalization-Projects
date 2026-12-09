/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Calculus.Taylor

/-!
# Sharp norm limits from a leading Taylor term

Taking norms in the normalized vector limit gives
`tendsto_inv_pow_mul_norm_of_isLittleO` for positive times.
-/

@[expose] public noncomputable section

open Asymptotics Filter
open scoped Topology

namespace TrotterError

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm of a curve with a leading power term has the sharp coefficient as
its normalized limit from positive times. -/
theorem tendsto_inv_pow_mul_norm_of_isLittleO {F : ℝ → E} {n : ℕ} {L : E}
    (hF : (fun t ↦ F t - t ^ n • L) =o[𝓝 (0 : ℝ)] (fun t ↦ t ^ n)) :
    Tendsto (fun t ↦ (t ^ n)⁻¹ * ‖F t‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖L‖) := by
  apply ((tendsto_inv_pow_smul_of_isLittleO hF).norm.mono_left (nhdsGT_le_nhdsNE 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht n))]

end TrotterError
