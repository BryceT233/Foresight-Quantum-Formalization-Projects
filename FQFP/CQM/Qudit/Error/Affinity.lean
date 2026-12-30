/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/Affinity.lean: State.affinity, affinity_self, affinity_comm,
affinity_nonneg, affinity_le_fidelity and affinity_le_one become the corresponding
Density declarations. We use Operator.sqrt and derive the upper endpoint from root
fidelity. We also evaluate pure states and arbitrary finite tensor powers.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.Fidelity
public import FQFP.CQM.Qudit.State.TensorPower

/-! # Quantum affinity

The trace of the product of the positive square roots measures overlap. For pure
states it is squared fidelity, whereas for general states we use the upper bound
by root fidelity. Independent copies multiply affinities.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped ComplexOrder

namespace Qudit.Density

variable {H K : Qudit}

/-- Quantum affinity, the Hilbert–Schmidt inner product of the two square roots. -/
def affinity (ρ σ : Density H) : ℝ := (ρ.op.sqrt * σ.op.sqrt).trace.re

/-- The trace defining the affinity has zero imaginary part. -/
lemma ofReal_affinity (ρ σ : Density H) :
    (ρ.affinity σ : ℂ) = (ρ.op.sqrt * σ.op.sqrt).trace :=
  Complex.ext rfl (Complex.nonneg_iff.mp
    (ρ.op.sqrt_positive.trace_mul_nonneg σ.op.sqrt_positive)).2

/-- Affinity is symmetric even for noncommuting states. -/
lemma affinity_comm (ρ σ : Density H) : ρ.affinity σ = σ.affinity ρ := by
  rw [affinity, affinity, Operator.trace, Operator.trace, LinearMap.trace_mul_comm]

/-- Every state has unit affinity with itself. -/
lemma affinity_self (ρ : Density H) : ρ.affinity ρ = 1 := by
  rw [affinity, ρ.op.sqrt_mul_sqrt ρ.positive, ρ.trace_one, Complex.one_re]

/-- The trace pairing of two positive square roots is nonnegative. -/
lemma affinity_nonneg (ρ σ : Density H) : 0 ≤ ρ.affinity σ :=
  ρ.op.sqrt_positive.re_trace_mul_nonneg σ.op.sqrt_positive

/-- Root fidelity bounds affinity from above. -/
lemma affinity_le_fidelity (ρ σ : Density H) : ρ.affinity σ ≤ ρ.fidelity σ :=
  (Complex.re_le_norm _).trans (LinearMap.norm_trace_le_traceNorm _)

/-- Affinity is at most one. -/
lemma affinity_le_one (ρ σ : Density H) : ρ.affinity σ ≤ 1 :=
  (ρ.affinity_le_fidelity σ).trans (ρ.fidelity_le_one σ)

/-- Unit affinity characterizes identical states. -/
lemma affinity_eq_one_iff (ρ σ : Density H) : ρ.affinity σ = 1 ↔ ρ = σ := by
  refine ⟨fun h => (ρ.fidelity_eq_one_iff σ).mp
    (le_antisymm (ρ.fidelity_le_one σ) (h ▸ ρ.affinity_le_fidelity σ)), ?_⟩
  rintro rfl
  exact ρ.affinity_self

/-- For two pure states affinity is the squared absolute inner product. -/
lemma affinity_pure_pure (v w : UnitState H) :
    (pure v).affinity (pure w) = ‖inner ℂ v.val w.val‖ ^ 2 := by
  rw [affinity, Operator.sqrt_eq_self _ (pure v).positive (pure_mul_self v),
    Operator.sqrt_eq_self _ (pure w).positive (pure_mul_self w),
    ← fidelity_pure_pure, fidelity_pure_pure_sq]
  unfold expectation expectationComplex Operator.trace
  rw [LinearMap.trace_mul_comm]

/-- Affinity is multiplicative for independent preparations. -/
lemma affinity_tensor (ρ σ : Density H) (τ υ : Density K) :
    (ρ.tensor τ).affinity (σ.tensor υ) = ρ.affinity σ * τ.affinity υ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ofReal_affinity, ofReal_affinity, ofReal_affinity, op_tensor,
    op_tensor, Operator.sqrt_tensor _ _ ρ.positive τ.positive,
    Operator.sqrt_tensor _ _ σ.positive υ.positive, Operator.tensor_mul_tensor,
    Operator.trace_tensor]

/-- The affinity of two blocks of identical copies decays as a power. -/
lemma affinity_tensorCopies (ρ σ : Density H) (n : ℕ) :
    (ρ.tensorCopies n).affinity (σ.tensorCopies n) = ρ.affinity σ ^ n := by
  induction n with
  | zero => exact tensorUnit.affinity_self.trans (pow_zero _).symm
  | succ n ih =>
    exact (affinity_tensor ρ σ (ρ.tensorCopies n) (σ.tensorCopies n)).trans
      (by rw [ih, pow_succ'])

end Qudit.Density
