/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for product states and the action of a gate on one site.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/HSpace/LocalGate.lean
Qhl/Logic/ForRule.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.CQM.Qudit.Monoidal

/-!
# Finite tensor registers indexed by site count

The empty register is the tensor unit. Both homogeneous and heterogeneous registers use
the same right-associated tensor product, including its trailing unit.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Qudit

/-- The ordered tensor product of a family of sites. -/
def tensorRegister : {n : ℕ} → (Fin n → Qudit) → Qudit
  | 0, _ => 𝟙_ Qudit
  | _ + 1, D => D 0 ⊗ tensorRegister (Fin.tail D)

/-- The tensor product of exactly `n` copies of a qudit. -/
abbrev tensorCopies (H : Qudit) (n : ℕ) := tensorRegister (fun _ : Fin n => H)

/-- The dimension of a register of identical sites. -/
theorem finrank_tensorCopies (H : Qudit) (n : ℕ) :
    Module.finrank ℂ (tensorCopies H n).state = Module.finrank ℂ H.state ^ n := by
  induction n with
  | zero => exact (Module.finrank_self ℂ).trans (pow_zero _).symm
  | succ n ih =>
    change Module.finrank ℂ (H.state ⊗[ℂ] (tensorCopies H n).state) = _
    rw [Module.finrank_tensorProduct, ih, pow_succ']

end Qudit
