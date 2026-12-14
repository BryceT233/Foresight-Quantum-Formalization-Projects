/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Basic
public import FQFP.CQM.Qudit.Error.DiamondNorm
public import FQFP.CQM.Qudit.Error.FidelityTensor
public import FQFP.CQM.Qudit.Error.TraceDistance
import FQFP.CQM.Qudit.Channel.Dilation.Basic

/-!
# Contractivity and composable channel errors

Every quantum channel contracts the trace norm on arbitrary operators, including after
extension by an identity channel. This follows by factoring the channel into an isometry
and a partial trace. The diamond norm is one whenever the input admits a density state.
Sequential errors add when each step's error is bounded uniformly over all input states.

## Main definitions and results

* `Qudit.QuantumChannel.traceNorm_amplify_le` covers arbitrary finite reference systems.
* `Qudit.QuantumChannel.diamondNorm_eq_one` gives the norm for a nontrivial input space.
* `Qudit.QuantumChannel.traceDistance_map_le`: contractivity of trace distance under a channel.
* `Qudit.QuantumChannel.traceDistance_comp_map_le`: error bounds for sequential channel composition.
* `Qudit.QuantumChannel.trajectory`: states evolving along a sequence of channels.
* `Qudit.QuantumChannel.traceDistance_trajectory_le`: accumulated error along a channel trajectory.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped BigOperators

namespace Qudit

noncomputable section

/-- An isometric conjugation preserves the trace norm, even between different spaces. -/
lemma Superoperator.traceNorm_conjugate_of_isIsometry {H K : Qudit} (V : H ⟶ K)
    [DaggerCategory.IsIsometry V] (X : Operator H) :
    LinearMap.traceNorm (conjugate V.hom X) = LinearMap.traceNorm X :=
  Operator.traceNorm_isometry_sandwich X (LIOfIsIsometry V) (LIOfIsIsometry V)

/-- Discarding the right factor contracts the trace norm of any operator. -/
lemma Operator.traceNorm_partialTraceRight_le {H K : Qudit} (X : Operator (H ⊗ K)) :
    LinearMap.traceNorm (partialTraceRight X) ≤ LinearMap.traceNorm X := by
  apply LinearMap.traceNorm_le (LinearMap.traceNorm_nonneg X)
  intro B
  rw [LinearMap.trace_mul_partialTraceRight, mul_comm]
  exact (LinearMap.norm_trace_mul_le X (tensorOneHom H K B.toLinearMap)).trans
    (mul_le_mul_of_nonneg_right (norm_tensorOneHom_le K B.toLinearMap)
      (LinearMap.traceNorm_nonneg X))

/-- The diamond norm controls the unamplified output trace norm on density operators. -/
lemma Superoperator.traceNorm_apply_density_le_diamondNorm {H J : Qudit}
    (Φ : Superoperator H J) (ρ : Density H) : LinearMap.traceNorm (Φ ρ.op) ≤ Φ.diamondNorm := by
  have hb : LinearMap.traceNorm (Operator.tensor ρ.op ρ.op) = 1 := by
    rw [Operator.traceNorm_tensor, ρ.traceNorm_op, mul_one]
  simpa only [Superoperator.amplify, Superoperator.tensor_apply, LinearMap.id_apply,
    Operator.traceNorm_tensor, ρ.traceNorm_op, mul_one] using
    Φ.traceNorm_amplify_le_diamondNorm _ hb.le

namespace QuantumChannel

variable {H K L : Qudit}

/-- Every quantum channel contracts the trace norm on all input operators. -/
theorem traceNorm_apply_le (Φ : QuantumChannel H K) (X : Operator H) :
    LinearMap.traceNorm (Φ.toSuperoperator X) ≤ LinearMap.traceNorm X := by
  obtain ⟨n, V, hV, hΦ⟩ := Φ.exists_dilation
  rw [hΦ, LinearMap.comp_apply]
  exact (Operator.traceNorm_partialTraceRight_le _).trans_eq
    (Superoperator.traceNorm_conjugate_of_isIsometry V X)

/-- A finite reference system preserves trace-norm contractivity. -/
theorem traceNorm_amplify_le (Φ : QuantumChannel H K) (R : Qudit) (X : Operator (H ⊗ R)) :
    LinearMap.traceNorm (Φ.toSuperoperator.amplify R X) ≤ LinearMap.traceNorm X :=
  (Φ.tensor (id R)).traceNorm_apply_le X

/-- The diamond norm of a channel is at most one, including for a zero-dimensional input. -/
theorem diamondNorm_le_one (Φ : QuantumChannel H K) : Φ.toSuperoperator.diamondNorm ≤ 1 :=
  Φ.toSuperoperator.diamondNorm_le fun X hX => (Φ.traceNorm_amplify_le H X).trans hX

/-- Every channel on a nontrivial input space has diamond norm one. -/
theorem diamondNorm_eq_one [Nontrivial H.state] (Φ : QuantumChannel H K) :
    Φ.toSuperoperator.diamondNorm = 1 := by
  let ρ := Density.maximallyMixed H (Module.finrank_pos (R := ℂ)).ne'
  exact le_antisymm Φ.diamondNorm_le_one
    ((Φ.map ρ).traceNorm_op.symm.trans_le
      (Φ.toSuperoperator.traceNorm_apply_density_le_diamondNorm ρ))

/-- A channel with zero-dimensional input has zero diamond norm. -/
theorem diamondNorm_eq_zero_of_subsingleton [Subsingleton H.state] (Φ : QuantumChannel H K) :
    Φ.toSuperoperator.diamondNorm = 0 := by
  have h : Φ.toSuperoperator = 0 := by
    ext X : 1
    rw [Subsingleton.elim X 0, map_zero, map_zero]
  rw [h, Superoperator.diamondNorm_zero]

/-- A uniform one-step error bound on a reference system accumulates linearly under
repetition with the same reference system. -/
theorem traceNorm_amplify_pow_sub_pow_le (Φ Ψ : QuantumChannel H H) (n : ℕ) (R : Qudit)
    {b : ℝ} (hb : 0 ≤ b) (hstep : ∀ Y : Operator (H ⊗ R),
      LinearMap.traceNorm (Φ.toSuperoperator.amplify R Y - Ψ.toSuperoperator.amplify R Y) ≤
        b * LinearMap.traceNorm Y) (X : Operator (H ⊗ R)) :
    LinearMap.traceNorm ((Φ.toSuperoperator ^ n).amplify R X -
      (Ψ.toSuperoperator ^ n).amplify R X) ≤ n * b * LinearMap.traceNorm X := by
  rw [Superoperator.amplify_pow, Superoperator.amplify_pow, mul_assoc]
  refine Superoperator.traceNorm_pow_sub_pow_le_of_step _ _ n
    (Φ.traceNorm_amplify_le R) (Ψ.traceNorm_amplify_le R) ?_ X le_rfl
  exact fun Y hY => (hstep Y).trans (mul_le_mul_of_nonneg_left hY hb)

/-- Repeating two channels accumulates at most their one-step diamond error per step. -/
theorem diamondNorm_pow_sub_pow_le (Φ Ψ : QuantumChannel H H) (n : ℕ) :
    (Φ.toSuperoperator ^ n - Ψ.toSuperoperator ^ n : Superoperator H H).diamondNorm ≤
      n * (Φ.toSuperoperator - Ψ.toSuperoperator).diamondNorm :=
  Superoperator.diamondNorm_pow_sub_pow_le _ _ n
    (Φ.traceNorm_amplify_le H) (Ψ.traceNorm_amplify_le H)

/-- Applying the same quantum channel cannot increase trace distance. -/
theorem traceDistance_map_le (Φ : QuantumChannel H K) (ρ σ : Density H) :
    (Φ.map ρ).traceDistance (Φ.map σ) ≤ ρ.traceDistance σ := by
  rw [Density.traceDistance, Density.traceDistance, op_map, op_map, ← map_sub]
  exact div_le_div_of_nonneg_right (Φ.traceNorm_apply_le _) zero_le_two

/-- Contractivity also holds for arbitrary, possibly entangled, reference-system inputs. -/
theorem traceDistance_tensor_id_map_le (Φ : QuantumChannel H K) (R : Qudit)
    (ρ σ : Density (H ⊗ R)) :
    ((Φ.tensor (id R)).map ρ).traceDistance ((Φ.tensor (id R)).map σ) ≤
      ρ.traceDistance σ :=
  (Φ.tensor (id R)).traceDistance_map_le ρ σ

/-- A uniform single-step channel error adds to the incoming state error. -/
theorem traceDistance_map_map_le (Φ Ψ : QuantumChannel H K) {ε : ℝ}
    (hε : ∀ τ : Density H, (Φ.map τ).traceDistance (Ψ.map τ) ≤ ε)
    (ρ σ : Density H) :
    (Φ.map ρ).traceDistance (Ψ.map σ) ≤ ρ.traceDistance σ + ε :=
  (Density.traceDistance_triangle _ (Φ.map σ) _).trans
    (add_le_add (Φ.traceDistance_map_le ρ σ) (hε σ))

/-- Two sequential approximations have error at most the sum of their uniform bounds. -/
theorem traceDistance_comp_map_le (Φ Ψ : QuantumChannel H K)
    (Φ' Ψ' : QuantumChannel K L) {ε δ : ℝ}
    (hε : ∀ τ : Density H, (Φ.map τ).traceDistance (Ψ.map τ) ≤ ε)
    (hδ : ∀ τ : Density K, (Φ'.map τ).traceDistance (Ψ'.map τ) ≤ δ)
    (ρ : Density H) :
    ((Φ'.comp Φ).map ρ).traceDistance ((Ψ'.comp Ψ).map ρ) ≤ ε + δ := by
  rw [map_comp, map_comp]
  exact (Φ'.traceDistance_map_map_le Ψ' hδ _ _).trans (add_le_add (hε ρ) le_rfl)

/-- Run a sequence of channels, allowing the state space to change at each step. -/
def trajectory {S : ℕ → Qudit} (Φ : ∀ n, QuantumChannel (S n) (S (n + 1)))
    (ρ : Density (S 0)) : ∀ n, Density (S n)
  | 0 => ρ
  | n + 1 => (Φ n).map (trajectory Φ ρ n)

/-- Finite sequential error is bounded by initial error plus the sum of uniform step errors. -/
theorem traceDistance_trajectory_le {S : ℕ → Qudit}
    (Φ Ψ : ∀ n, QuantumChannel (S n) (S (n + 1))) (ε : ℕ → ℝ)
    (hε : ∀ n (τ : Density (S n)), ((Φ n).map τ).traceDistance ((Ψ n).map τ) ≤ ε n)
    (ρ σ : Density (S 0)) (n : ℕ) :
    (trajectory Φ ρ n).traceDistance (trajectory Ψ σ n) ≤
      ρ.traceDistance σ + ∑ i ∈ Finset.range n, ε i := by
  induction n with
  | zero => simp only [trajectory, Finset.range_zero, Finset.sum_empty, add_zero, le_refl]
  | succ n ih =>
    calc
      _ ≤ (trajectory Φ ρ n).traceDistance (trajectory Ψ σ n) + ε n :=
        (Φ n).traceDistance_map_map_le (Ψ n) (hε n) _ _
      _ ≤ (ρ.traceDistance σ + ∑ i ∈ Finset.range n, ε i) + ε n :=
        add_le_add ih le_rfl
      _ = _ := by rw [Finset.sum_range_succ, add_assoc]

end QuantumChannel

/-- Discarding the left factor contracts the trace norm of any operator. -/
lemma Operator.traceNorm_partialTraceLeft_le {H K : Qudit} (X : Operator (H ⊗ K)) :
    LinearMap.traceNorm (partialTraceLeft X) ≤ LinearMap.traceNorm X :=
  (QuantumChannel.partialTraceLeft H K).traceNorm_apply_le X

namespace Density

variable {H K : Qudit}

/-- Discarding the right subsystem contracts trace distance. -/
theorem traceDistance_partialTraceRight_le (ρ σ : Density (H ⊗ K)) :
    ρ.partialTraceRight.traceDistance σ.partialTraceRight ≤ ρ.traceDistance σ :=
  (QuantumChannel.partialTraceRight H K).traceDistance_map_le ρ σ

/-- Discarding the left subsystem contracts trace distance. -/
theorem traceDistance_partialTraceLeft_le (ρ σ : Density (H ⊗ K)) :
    ρ.partialTraceLeft.traceDistance σ.partialTraceLeft ≤ ρ.traceDistance σ :=
  (QuantumChannel.partialTraceLeft H K).traceDistance_map_le ρ σ

end Density

namespace POVM

/-- An event's probability is at most its probability on another state plus their trace distance. -/
theorem sum_probability_le_add_traceDistance {H : Qudit} {ι : Type*} [Fintype ι]
    (M : POVM H ι) (ρ σ : Density H) (s : Finset ι) :
    (∑ i ∈ s, M.probability ρ i) ≤ (∑ i ∈ s, M.probability σ i) + ρ.traceDistance σ :=
  sub_le_iff_le_add'.mp ((le_abs_self _).trans (M.abs_sum_probability_sub_le_traceDistance ρ σ s))

/-- Any common channel before measurement preserves a trace-distance error bound. -/
theorem abs_probability_channel_sub_le_traceDistance {H K : Qudit}
    {ι : Type*} [Fintype ι] (M : POVM K ι) (Φ : QuantumChannel H K)
    (ρ σ : Density H) (i : ι) :
    |M.probability (Φ.map ρ) i - M.probability (Φ.map σ) i| ≤ ρ.traceDistance σ :=
  (M.abs_probability_sub_le_traceDistance _ _ i).trans (Φ.traceDistance_map_le ρ σ)

end POVM

end

end Qudit
