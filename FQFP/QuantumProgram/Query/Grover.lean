/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/InversionAboutMean.lean: inversionAboutMean_mulVec_apply becomes
diffusion_uniform_amplitude. AxQM/Concrete/GroverRotation.lean: sin_groverAngle
becomes sin_rotation_angle, with the marked fraction derived from the register.
AxQM/Concrete/GroverSearchIterations.lean: grover_multipleSolutions_success becomes
grover_success using the floor of π/(4θ) for the initial angle θ.
AxQM/NC/Ch6/Exercise6_4.lean: grover_multipleSolutions_bornProb_solution_ge_half
is lifted to the actual register. One count works for every set of size m.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Query.Amplification
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Grover search with a known number of solutions (Nielsen and Chuang, Exercises 6.3–6.4) -/

@[expose] public noncomputable section

open Qudit Real

namespace QuantumProgram.Query

variable {H : Qudit} {ι : Type} [Fintype ι] [Nonempty ι]
  (b : OrthonormalBasis ι ℂ H.state)

/-- Inversion about the arithmetic mean of the input amplitudes (Exercise 6.2). -/
theorem diffusion_uniform_amplitude (v : H.state) (i : ι) :
    inner ℂ (b i) (diffusion (uniform b) v) =
      -(inner ℂ (b i) v) + 2 * ((∑ j, inner ℂ (b j) v) / Fintype.card ι) := by
  have he (j : ι) : inner ℂ (uniform b).val (b j) = (√(Fintype.card ι) : ℂ)⁻¹ := by
    rw [← inner_conj_symm, uniform_amplitude]
    simp
  rw [diffusion, Submodule.reflection_apply,
    Submodule.starProjection_unit_singleton ℂ (uniform b).norm_eq_one, two_smul ℕ,
    inner_sub_right, inner_add_right, inner_smul_right, uniform_amplitude,
    ← b.sum_inner_mul_inner (uniform b).val v]
  simp_rw [he, ← Finset.mul_sum]
  have h : (√(Fintype.card ι) : ℂ)⁻¹ ^ 2 = (Fintype.card ι : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, sq_sqrt (by positivity), Complex.ofReal_natCast]
  rw [div_eq_mul_inv, ← h]
  ring

/-- Sine of the rotation per query in terms of the two populations (Eq. 6.14). -/
theorem sin_rotation_angle (s : Finset ι) :
    sin (2 * angle (uniform b) (marked b s)) =
      2 * √((s.card : ℝ) * (Fintype.card ι - (s.card : ℝ))) / Fintype.card ι := by
  let S := marked b s
  have h := S.norm_sq_eq_add_norm_sq_starProjection (uniform b).val
  rw [UnitState.norm_eq_one, one_pow, uniform_weight] at h
  have hc : ‖Sᗮ.starProjection (uniform b).val‖ ^ 2 =
      (Fintype.card ι - (s.card : ℝ)) / Fintype.card ι := by
    rw [sub_div, div_self (by positivity)]
    linarith
  rw [sin_two_mul, sin_angle, cos_angle, ← sqrt_sq (norm_nonneg (S.starProjection _)),
    ← sqrt_sq (norm_nonneg (Sᗮ.starProjection _)), uniform_weight, hc,
    sqrt_div (by positivity), sqrt_div (sub_nonneg.mpr (by exact_mod_cast s.card_le_univ)),
    sqrt_mul (by positivity), mul_assoc, div_mul_div_comm, mul_self_sqrt (by positivity)]
  ring

/-- Uniform preparation followed by k pairs of phase inversion and diffusion. -/
def grover (s : Finset ι) (k : ℕ) : UnitState H :=
  run (uniform b) (fun _ => diffusion (uniform b)) (phaseOracle (marked b s)) k

/-- Exact success curve, including both the empty and the full marked set. -/
theorem grover_probability (s : Finset ι) (k : ℕ) :
    ∑ i ∈ s, (POVM.ofBasis b).probability (Density.pure (grover b s k)) i =
      sin ((2 * k + 1) * arcsin √((s.card : ℝ) / Fintype.card ι)) ^ 2 := by
  rw [probability_marked, grover, amplification_weight, angle, ← uniform_weight,
    sqrt_sq (norm_nonneg _)]

/-- A fixed query count for a known marked fraction. Dense instances need no query. -/
def iterations (p : ℝ) : ℕ := if 1 / 2 ≤ p then 0 else ⌊π / 4 / arcsin √p⌋₊

/-- At least half the probability falls on solutions, with at most (π/4)√(N/m) queries. -/
theorem grover_success {m : ℕ} (hm : 0 < m) (hmn : m ≤ Fintype.card ι) :
    let k := iterations ((m : ℝ) / Fintype.card ι)
    (k : ℝ) ≤ π / 4 * √((Fintype.card ι : ℝ) / m) ∧
      ∀ s : Finset ι, s.card = m →
        1 / 2 ≤ ∑ i ∈ s, (POVM.ofBasis b).probability (Density.pure (grover b s k)) i := by
  let p := (m : ℝ) / Fintype.card ι
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hmn)
  have he : (Fintype.card ι : ℝ) / m = p⁻¹ := (inv_div _ _).symm
  simp only [grover_probability, he, sqrt_inv]
  change ((iterations p : ℕ) : ℝ) ≤ _ ∧ _
  by_cases hd : 1 / 2 ≤ p
  · have h0 : iterations p = 0 := ite_eq_left hd
    refine ⟨by rw [h0, Nat.cast_zero]; positivity, fun s hs => ?_⟩
    rw [hs]
    change 1 / 2 ≤ sin ((2 * (iterations p : ℝ) + 1) * arcsin √p) ^ 2
    simpa [h0, sin_arcsin (by linarith [sqrt_nonneg p] : -1 ≤ √p)
      ((sqrt_le_left zero_le_one).mpr (by simpa using hp')), sq_sqrt hp.le] using hd
  let θ := arcsin √p
  have ht : 0 < θ := arcsin_pos.mpr (by positivity)
  have hu : θ ≤ π / 4 := by
    apply (arcsin_le_iff_le_sin ⟨by linarith [sqrt_nonneg p],
      (sqrt_le_left zero_le_one).mpr (by simpa using hp')⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).mpr
    rw [sin_pi_div_four, sqrt_le_left (by positivity), div_pow, sq_sqrt (by norm_num)]
    linarith
  have hk : iterations p = ⌊π / 4 / θ⌋₊ := ite_eq_right hd
  have hl := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity : 0 ≤ π / 4 / θ))
  have hr := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (π / 4 / θ))
  rw [← hk] at hl hr
  constructor
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hsin : √p ≤ θ := by
      have h := Real.sin_le ht.le
      rwa [show sin θ = √p from sin_arcsin (by linarith [sqrt_nonneg p])
        ((sqrt_le_left zero_le_one).mpr (by simpa using hp'))] at h
    exact (mul_le_mul_of_nonneg_left hsin (Nat.cast_nonneg _)).trans hl
  · intro s hs
    rw [hs]
    change 1 / 2 ≤ sin ((2 * (iterations p : ℝ) + 1) * θ) ^ 2
    have hc : cos (2 * ((2 * (iterations p : ℝ) + 1) * θ)) ≤ 0 :=
      cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    rw [sin_sq, cos_sq]
    linarith

end QuantumProgram.Query
