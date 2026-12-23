/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.RUS.PhaseMesh

/-! # Exact rational search for a forward phase word

The executable input is a rational point near the target unit complex number.
At resolution N, the target rounding costs at most 2/N. The exact test accepts
a chord of length at most 10/N, giving 12/N for the original phase.
-/

@[expose] public section

open Complex

namespace QuantumProgram.ThreeFifths

/-- Rational real and imaginary parts, with no unit-norm precondition. -/
abbrev Point := ℚ × ℚ

/-- Interpretation of a finite input. -/
noncomputable def value (p : Point) : ℂ := ⟨p.1, p.2⟩

/-- Advance one step along the orbit, multiplying by (3 + 4i)/5. -/
def advance (p : Point) : Point :=
  ((3 * p.1 - 4 * p.2) / 5, (4 * p.1 + 3 * p.2) / 5)

private theorem next {p : Point} {k : ℕ} (h : value p = factor (k * angle)) :
    value (advance p) = factor ((k + 1 : ℕ) * angle) := by
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, factor, ofReal_add, add_mul,
    exp_add, exp_angle, ← factor, ← h]
  apply Complex.ext <;> norm_num [advance, value, div_ofNat_re, div_ofNat_im] <;> ring

/-- Exact squared-distance test for the rational approximation. -/
def close (N : ℕ) (p target : Point) : Bool :=
  decide ((p.1 - target.1) ^ 2 + (p.2 - target.2) ^ 2 ≤ (10 / (N : ℚ)) ^ 2)

private theorem close_iff (N : ℕ) (p t : Point) :
    close N p t = true ↔ ‖value p - value t‖ ≤ 10 / N := by
  rw [close, decide_eq_true_eq, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    Complex.sq_norm, normSq_apply, ← sq, ← sq]
  simp only [sub_re, sub_im, value]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

/-- Scan forward from index k and current point p with a finite step budget. -/
def scan (N : ℕ) (t : Point) (k : ℕ) (p : Point) : ℕ → ℕ
  | 0 => k
  | fuel + 1 => if close N p t then k else scan N t (k + 1) (advance p) fuel

private theorem scan_spec (N : ℕ) (t : Point) (fuel k : ℕ) (p : Point)
    (hp : value p = factor (k * angle)) {j : ℕ} (hk : k ≤ j) (hj : j ≤ k + fuel)
    (hit : ‖factor (j * angle) - value t‖ ≤ 10 / N) :
    scan N t k p fuel ≤ j ∧ ‖factor (scan N t k p fuel * angle) - value t‖ ≤ 10 / N := by
  induction fuel generalizing k p with
  | zero =>
    have : k = j := by lia
    rw [scan, this]
    exact ⟨le_rfl, hit⟩
  | succ fuel ih =>
    simp only [scan, close_iff, hp]
    split <;> rename_i h
    · exact ⟨hk, h⟩
    · have hne : k ≠ j := by rintro rfl; contradiction
      exact ih _ _ (next hp) (by lia) (by lia)

/-- Search from the identity, stopping at the first successful test. If the
input is outside the promised tolerance, the final index is the fallback. -/
def search (N : ℕ) (target : Point) : ℕ := scan N target 0 (1, 0) (limit N)

/-- The step budget bounds the result even when the target is off the unit circle. -/
theorem search_le_limit (N : ℕ) (t : Point) : search N t ≤ limit N := by
  have bound (fuel k : ℕ) (p : Point) : scan N t k p fuel ≤ k + fuel := by
    induction fuel generalizing k p with
    | zero => exact le_rfl
    | succ fuel ih =>
      rw [scan]
      split
      · exact Nat.le_add_right ..
      · exact (ih (k + 1) (advance p)).trans_eq (by lia)
  simpa only [search, zero_add] using bound (limit N) 0 (1, 0)

private theorem search_of_hit {N j : ℕ} {t : Point} (hj : j ≤ limit N)
    (hit : ‖factor (j * angle) - value t‖ ≤ 10 / N) :
    search N t ≤ j ∧ ‖factor (search N t * angle) - value t‖ ≤ 10 / N :=
  scan_spec N t (limit N) 0 (1, 0) (by simp [value, factor]; rfl) (Nat.zero_le j) (by lia) hit

/-- No earlier acceptable power is skipped. -/
theorem search_le {N j : ℕ} {t : Point} (hj : j ≤ limit N)
    (hit : ‖factor (j * angle) - value t‖ ≤ 10 / N) : search N t ≤ j :=
  (search_of_hit hj hit).1

/-- Accuracy and resource certificate for the executable search. -/
theorem search_spec {N : ℕ} (hN : 0 < N) {t : Point} {a : ℝ}
    (ht : ‖factor a - value t‖ ≤ 2 / N) :
    search N t ≤ limit N ∧ ‖factor (search N t * angle) - factor a‖ ≤ 12 / N := by
  obtain ⟨j, hj, he⟩ := mesh hN a
  have hit : ‖factor (j * angle) - value t‖ ≤ 10 / N := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (factor a) _).trans ?_
    exact (add_le_add he ht).trans_eq (by ring)
  obtain ⟨hle, h⟩ := search_of_hit hj hit
  refine ⟨hle.trans hj, (norm_sub_le_norm_sub_add_norm_sub _ (value t) _).trans ?_⟩
  rw [norm_sub_rev (value t)]
  exact (add_le_add h ht).trans_eq (by ring)

/-- Coordinate rounding used to specify rational inputs for arbitrary real phases. -/
noncomputable def sample (N : ℕ) (a : ℝ) : Point :=
  (⌊(factor a).re * N⌋ / (N : ℚ), ⌊(factor a).im * N⌋ / (N : ℚ))

/-- The rounded coordinates meet the input contract of the rational search. -/
theorem sample_error {N : ℕ} (hN : 0 < N) (a : ℝ) :
    ‖factor a - value (sample N a)‖ ≤ 2 / N := by
  have h (x : ℝ) : |x - ⌊x * N⌋ / (N : ℝ)| ≤ 1 / N := by
    rw [show x - ⌊x * N⌋ / (N : ℝ) = (x * N - ⌊x * N⌋) / (N : ℝ) by
      rw [sub_div, mul_div_cancel_right₀ _ (by positivity)], abs_div, Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))).trans_le
      (by linarith [Int.lt_floor_add_one (x * N)])
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simp only [sub_re, sub_im, value, sample, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  exact (add_le_add (h _) (h _)).trans_eq (by ring)

end QuantumProgram.ThreeFifths
