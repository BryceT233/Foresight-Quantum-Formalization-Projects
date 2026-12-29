/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch9/Exercise9_11.lean: traceDistance_replaceMix_le, replaceMix_strictlyContractive
and replaceMix_existsUnique_fixedPoint become traceDistance_iterate_mix_replacement_le,
strictlyContractive_mix_replacement and existsUnique_fixedPoint_mix_replacement.
We build the channel using mix and replacement, and calculate the exact distance after
any number of steps before applying trace distance contractivity.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.FixedPoint
public import FQFP.CQM.Qudit.Channel.MeasurePrepare
public import FQFP.CQM.Qudit.Error.Channel

/-!
# Mixing quantum channels with a replacement channel

Nielsen and Chuang, Exercise 9.11 and Eq. (9.52), p. 408. At each step we prepare
a fixed state with probability `p` and otherwise apply `Φ`. Only the branch with
no replacements retains any dependence on the initial state.
-/

@[expose] public noncomputable section

open scoped ComplexOrder
open Filter Topology

namespace Qudit.QuantumChannel

variable {H K : Qudit} (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)

/-- Choose the first channel with probability `p` and the second with probability `1 - p`. -/
def mix (Φ Ψ : QuantumChannel H K) : QuantumChannel H K where
  toSuperoperator := (p : ℂ) • Φ.toSuperoperator + ((1 - p : ℝ) : ℂ) • Ψ.toSuperoperator
  completelyPositive := by
    intro R A hA
    rw [← Superoperator.tensorBilinear_apply, map_add, map_smul, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
    exact ((Φ.completelyPositive R A hA).smul_of_nonneg (by exact_mod_cast hp₀)).add
      ((Ψ.completelyPositive R A hA).smul_of_nonneg (by exact_mod_cast sub_nonneg.mpr hp₁))
  tracePreserving := by
    intro A
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      Operator.trace, map_add, map_smul, map_smul, ← Operator.trace, ← Operator.trace,
      Φ.tracePreserving A, Ψ.tracePreserving A, ← add_smul, ← Complex.ofReal_add,
      add_sub_cancel, Complex.ofReal_one, one_smul]

/-- Channel mixing acts on states by the same convex combination. -/
theorem mix_map (Φ Ψ : QuantumChannel H K) (ρ : Density H) :
    (mix p hp₀ hp₁ Φ Ψ).map ρ = Density.mix p hp₀ hp₁ (Φ.map ρ) (Ψ.map ρ) :=
  Density.ext rfl

variable (τ : Density H) (Φ : QuantumChannel H H)

/-- The input-dependent difference survives exactly when none of the steps replaces the state. -/
theorem traceDistance_iterate_mix_replacement (ρ σ : Density H) (n : ℕ) :
    ((mix p hp₀ hp₁ (replacement H τ) Φ).map^[n] ρ).traceDistance
      ((mix p hp₀ hp₁ (replacement H τ) Φ).map^[n] σ) =
      (1 - p) ^ n * (Φ.map^[n] ρ).traceDistance (Φ.map^[n] σ) := by
  let Ψ := mix p hp₀ hp₁ (replacement H τ) Φ
  have hd : (Ψ.map^[n] ρ).op - (Ψ.map^[n] σ).op =
      (((1 - p) ^ n : ℝ) : ℂ) • ((Φ.map^[n] ρ).op - (Φ.map^[n] σ).op) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Function.iterate_succ_apply', Ψ, mix_map, map_replacement, Density.op_mix,
        add_sub_add_left_eq_sub, ← smul_sub, op_map, ← map_sub]
      rw [ih, map_smul, smul_smul, pow_succ', Complex.ofReal_mul]
  rw [Density.traceDistance, hd, LinearMap.traceNorm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hp₁) n),
    Density.traceDistance, mul_div_assoc]

/-- The probability of no replacement bounds the fraction of initial distinguishability left. -/
theorem traceDistance_iterate_mix_replacement_le (ρ σ : Density H) (n : ℕ) :
    ((mix p hp₀ hp₁ (replacement H τ) Φ).map^[n] ρ).traceDistance
      ((mix p hp₀ hp₁ (replacement H τ) Φ).map^[n] σ) ≤
      (1 - p) ^ n * ρ.traceDistance σ := by
  rw [traceDistance_iterate_mix_replacement]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hp₁) n)
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (Φ.traceDistance_map_le _ _).trans ih

/-- Positive replacement probability strictly decreases every nonzero trace distance. -/
theorem strictlyContractive_mix_replacement (hp : 0 < p) :
    (mix p hp₀ hp₁ (replacement H τ) Φ).StrictlyContractive := by
  intro ρ σ hne
  have h := traceDistance_iterate_mix_replacement_le p hp₀ hp₁ τ Φ ρ σ 1
  rw [pow_one] at h
  exact h.trans_lt (mul_lt_of_lt_one_left (dist_pos.mpr hne) (sub_lt_self _ hp))

/-- The replacement state witnesses nonzero dimension. It need not itself be stationary. -/
theorem existsUnique_fixedPoint_mix_replacement (hp : 0 < p) :
    ∃! ρ, (mix p hp₀ hp₁ (replacement H τ) Φ).map ρ = ρ := by
  have : Nonempty (Density H) := ⟨τ⟩
  exact (strictlyContractive_mix_replacement p hp₀ hp₁ τ Φ hp).existsUnique_fixedPoint

/-- From any initial state, iterating with positive replacement probability converges
in trace distance to the stationary state. -/
theorem tendsto_iterate_mix_replacement (hp : 0 < p) {σ : Density H}
    (hσ : (mix p hp₀ hp₁ (replacement H τ) Φ).map σ = σ) (ρ : Density H) :
    Tendsto (fun n => (mix p hp₀ hp₁ (replacement H τ) Φ).map^[n] ρ) atTop (𝓝 σ) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp₁) (sub_lt_self _ hp))
  have h := traceDistance_iterate_mix_replacement_le p hp₀ hp₁ τ Φ ρ σ n
  rw [Function.iterate_fixed hσ] at h
  exact h.trans (mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hp₁) n)
    (ρ.traceDistance_le_one σ))

end Qudit.QuantumChannel
