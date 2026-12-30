/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/SearchSimulationLanding.lean: searchStepEvolution becomes matchedStep.
AxQM/NC/Ch6/Exercise6_10.lean: searchStepEvolution_exactSearch becomes exact_search.
We work directly with the two nonorthogonal directions in the full register and
use a trigonometric recurrence instead of a Bloch matrix.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Query.Continuous
import FQFP.CQM.Qudit.State.Spectral.EnergyProjection
import FQFP.CQM.Qudit.State.Pure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Exact search by matching the two phases (Nielsen and Chuang, Exercises 6.9–6.10)

Each step evolves first under the marked projector and then under the preparation
projector, for the same duration. The step count refers to these pairs of evolutions.
-/

@[expose] public noncomputable section

open Qudit Complex

namespace QuantumProgram.Query

variable {H : Qudit} (ψ : UnitState H) (S : Submodule ℂ H.state)

/-- Evolution for time t under an orthogonal projector. -/
def projectorPhase (t : ℝ) : unitary (Operator H) :=
  hamiltonianRotation ⟨S.starProjection.toLinearMap,
    (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp S.starProjection_isSymmetric⟩ t

/-- Only the component in the subspace acquires a phase. -/
theorem projectorPhase_apply (t : ℝ) (v : H.state) :
    (projectorPhase S t).val v = v + (exp (-(t : ℂ) * I) - 1) • S.starProjection v := by
  let z := -(t : ℂ) * I
  let P : Operator H := S.starProjection.toLinearMap
  have hp : P (P v) = P v :=
    Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem _)
  have he := Operator.exp_apply_of_eigenvector (T := z • P) (v := P v) (z := z)
    (by rw [LinearMap.smul_apply, hp])
  have hz := Operator.exp_apply_of_eigenvector (T := z • P) (v := v - P v) (z := 0)
    (by rw [LinearMap.smul_apply, map_sub, hp, sub_self, smul_zero, zero_smul])
  rw [projectorPhase, hamiltonianRotation_val, hamiltonianGenerator, ← Complex.coe_smul,
    smul_smul, mul_neg, ← neg_mul]
  change NormedSpace.exp (z • P) v = v + (exp z - 1) • P v
  rw [map_sub, he, exp_zero, one_smul] at hz
  rw [sub_eq_iff_eq_add.mp hz, sub_smul, one_smul]
  abel

/-- One step of the equal-phase algorithm. -/
def matchedStep (t : ℝ) : unitary (Operator H) :=
  projectorPhase (ℂ ∙ ψ.val) t * projectorPhase S t

private theorem phase_identity {a β t : ℝ} (h : Real.sin β = a * Real.sin (t / 2)) :
    let u := exp (-((t / 2 : ℝ) : ℂ) * I)
    exp (-(t : ℂ) * I) = u ^ 2 ∧
      (u ^ 2 - 1) * a = -2 * I * u * Real.sin β := by
  dsimp only
  constructor
  · rw [sq, ← exp_add]
    push_cast
    ring_nf
  · let z := ((t / 2 : ℝ) : ℂ) * I
    have hi : exp (-z) * exp z = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have hs : exp (-z) - exp z = -2 * I * Real.sin (t / 2) := by
      unfold z
      rw [← neg_mul, exp_mul_I, exp_mul_I, Complex.cos_neg, Complex.sin_neg, ofReal_sin]
      ring
    rw [neg_mul, h, ofReal_mul]
    change (exp (-z) ^ 2 - 1) * a = -2 * I * exp (-z) * (a * (Real.sin (t / 2) : ℂ))
    linear_combination (a : ℂ) * hi + (a : ℂ) * exp (-z) * hs

private theorem matched_recurrence {t β : ℝ}
    (h : Real.sin β = ‖S.starProjection ψ.val‖ * Real.sin (t / 2)) (x : ℝ) :
    let u := exp (-((t / 2 : ℝ) : ℂ) * I)
    let w (y : ℝ) := (u * Real.cos (y + β)) • ψ.val -
      (I * Real.sin y) • direction ψ S
    (matchedStep ψ S t).val (w x) = (u ^ 2) • w (x + 2 * β) := by
  let u := exp (-((t / 2 : ℝ) : ℂ) * I)
  let a := ‖S.starProjection ψ.val‖
  let g := direction ψ S
  obtain ⟨he, hu⟩ := phase_identity h
  change exp (-(t : ℂ) * I) = u ^ 2 at he
  change (u ^ 2 - 1) * (a : ℂ) = -2 * I * u * Real.sin β at hu
  have hp : S.starProjection ψ.val = (a : ℂ) • g := by
    rw [Complex.coe_smul]
    exact (NormedSpace.norm_smul_normalize _).symm
  have hs : Real.sin (x + 2 * β) = Real.sin x + 2 * Real.sin β * Real.cos (x + β) := by
    rw [← sub_eq_iff_eq_add', Real.sin_sub_sin]
    ring_nf
  have hc : Real.cos (x + 2 * β + β) =
      Real.cos (x + β) - 2 * Real.sin β * Real.sin (x + 2 * β) := by
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', Real.cos_sub_cos]
    ring_nf
    rw [Real.sin_neg]
    ring
  have hg : S.starProjection g = g :=
    Submodule.starProjection_eq_self_iff.mpr (direction_mem ψ S)
  have hg' : (ℂ ∙ ψ.val).starProjection g = (a : ℂ) • ψ.val := by
    rw [Submodule.starProjection_unit_singleton ℂ ψ.norm_eq_one, inner_direction]
  have hp' : (ℂ ∙ ψ.val).starProjection ψ.val = ψ.val := by
    rw [Submodule.starProjection_unit_singleton ℂ ψ.norm_eq_one, ψ.inner_self, one_smul]
  change (projectorPhase (ℂ ∙ ψ.val) t).val ((projectorPhase S t).val
    ((u * Real.cos (x + β)) • ψ.val - (I * Real.sin x) • g)) =
    (u ^ 2) • ((u * Real.cos (x + 2 * β + β)) • ψ.val - (I * Real.sin (x + 2 * β)) • g)
  have h₁ : (projectorPhase S t).val
      ((u * Real.cos (x + β)) • ψ.val - (I * Real.sin x) • g) =
      (u * Real.cos (x + β)) • ψ.val - (u ^ 2 * I * Real.sin (x + 2 * β)) • g := by
    rw [projectorPhase_apply, he, map_sub, map_smul, map_smul, hp, hg, smul_sub,
      smul_comm (u ^ 2 - 1) (u * _), smul_smul (u ^ 2 - 1), hu, hs, ofReal_add,
      ofReal_mul, ofReal_mul, ofReal_ofNat]
    module
  have hi : (u ^ 2 * I * Real.sin (x + 2 * β)) * (-2 * I * u * Real.sin β) =
      2 * u ^ 3 * Real.sin (x + 2 * β) * Real.sin β := by
    linear_combination -2 * u ^ 3 * Real.sin (x + 2 * β) * Real.sin β * I_sq
  rw [h₁, projectorPhase_apply, he, map_sub, map_smul, map_smul, hg', hp', smul_sub,
    smul_comm (u ^ 2 - 1) (u ^ 2 * I * _), smul_smul (u ^ 2 - 1) (a : ℂ), hu,
    smul_smul (u ^ 2 * I * _) (-2 * I * u * _), hi, hc, ofReal_sub, ofReal_mul,
    ofReal_mul, ofReal_ofNat]
  module

/-- With the phases matched, each step advances the effective angle by 2β. -/
theorem matched_orbit {t β : ℝ} (h : Real.sin β = ‖S.starProjection ψ.val‖ * Real.sin (t / 2))
    (k : ℕ) :
    let u := exp (-((t / 2 : ℝ) : ℂ) * I)
    (u * Real.cos β) • (matchedStep ψ S t ^ k).val ψ.val =
      (u ^ 2) ^ k • ((u * Real.cos (2 * k * β + β)) • ψ.val -
        (I * Real.sin (2 * k * β)) • direction ψ S) := by
  let u := exp (-((t / 2 : ℝ) : ℂ) * I)
  let V := matchedStep ψ S t
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' V, Nat.cast_succ, show 2 * ((k : ℝ) + 1) * β = 2 * k * β + 2 * β by ring]
    change (u * Real.cos β) • V.val ((V ^ k).val ψ.val) = _
    rw [← map_smul, ih, map_smul, matched_recurrence ψ S h, smul_smul, ← pow_succ]

private theorem tune {a : ℝ} (ha : 0 < a) :
    ∃ (k : ℕ) (t β : ℝ), 0 < t ∧ t ≤ Real.pi ∧ 1 ≤ k ∧
      (k : ℝ) < Real.pi / (4 * a) + 1 ∧ Real.sin β = a * Real.sin (t / 2) ∧
      0 < Real.cos β ∧ 2 * k * β + β = Real.pi / 2 := by
  let k := ⌈Real.pi / (4 * a)⌉₊
  let β := Real.pi / (4 * (k : ℝ) + 2)
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hβ : 0 < β := by unfold β; positivity
  have he : 2 * k * β + β = Real.pi / 2 := by unfold β; field_simp; ring
  have hl : β < Real.pi / 2 := by
    rw [← he]
    exact lt_add_of_pos_left _ (by positivity)
  have hs : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [Real.pi_pos])
  have hu : Real.sin β / a ≤ 1 := by
    rw [div_le_iff₀ ha, one_mul]
    apply (Real.sin_le hβ.le).trans
    have hc : Real.pi ≤ k * (4 * a) :=
      (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨k, 2 * Real.arcsin (Real.sin β / a), β, ?_, ?_, hk,
    Nat.ceil_lt_add_one (by positivity), ?_, Real.cos_pos_of_mem_Ioo ⟨by linarith, hl⟩, he⟩
  · exact mul_pos (by norm_num) (Real.arcsin_pos.mpr (by positivity))
  · linarith [Real.arcsin_le_pi_div_two (Real.sin β / a)]
  · rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.sin_arcsin (by linarith [show 0 < Real.sin β / a by positivity]) hu,
      mul_div_cancel₀ _ ha.ne']

/-- For nonzero initial overlap there is a step duration giving the exact target ray.
For uniform input this takes fewer than (π/4)√(N/M) + 1 steps. -/
theorem exact_search (h : S.starProjection ψ.val ≠ 0) :
    ∃ (k : ℕ) (t : ℝ), 0 < t ∧ t ≤ Real.pi ∧ 1 ≤ k ∧
      (k : ℝ) < Real.pi / (4 * ‖S.starProjection ψ.val‖) + 1 ∧
      ∃ g : UnitState H, g.val = direction ψ S ∧
        (Density.pure ψ).evolve (matchedStep ψ S t ^ k) = Density.pure g := by
  obtain ⟨k, t, β, ht, ht', hk, hk', hs, hc, he⟩ := tune (norm_pos_iff.mpr h)
  let g : UnitState H := ⟨direction ψ S,
    (state.normalized_iff_norm_eq_one _).mpr (NormedSpace.norm_normalize h)⟩
  refine ⟨k, t, ht, ht', hk, hk', g, rfl, ?_⟩
  have hg : g.val = direction ψ S := rfl
  let u := exp (-((t / 2 : ℝ) : ℂ) * I)
  have hu : ‖u‖ = 1 := by unfold u; rw [← ofReal_neg, norm_exp_ofReal_mul_I]
  rw [Density.evolve, Density.map_pure]
  apply (Density.pure_eq_pure_iff _ _).mpr
  refine ⟨(u ^ 2) ^ k * -I / u, by simp [norm_pow, hu], ?_⟩
  change (matchedStep ψ S t ^ k).val ψ.val = _
  apply smul_right_injective _ (show u * (Real.cos β : ℂ) ≠ 0 from
    mul_ne_zero (exp_ne_zero _) (ofReal_ne_zero.mpr hc.ne'))
  have horbit := matched_orbit ψ S hs k
  dsimp only at horbit ⊢
  unfold u at *
  rw [horbit, he, Real.cos_pi_div_two, ofReal_zero, mul_zero, zero_smul, zero_sub,
    show 2 * k * β = Real.pi / 2 - β by linarith, Real.sin_pi_div_two_sub, hg,
    smul_smul, ← neg_smul, smul_smul]
  congr 1
  field_simp [exp_ne_zero]

end QuantumProgram.Query
