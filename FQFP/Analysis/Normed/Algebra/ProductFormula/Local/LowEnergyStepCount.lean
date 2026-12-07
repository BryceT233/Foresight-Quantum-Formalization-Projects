/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Local.LowEnergySeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit step counts with logarithmic energy windows

All time-dependent quantities are dimensionless. The envelope bounds the rounded count
by a polynomial before estimating the logarithm in the leakage budget.
-/

@[expose] public noncomputable section

open Real

namespace TrotterError

/-- An upper envelope for the site count, inverse accuracy and dimensionless energy scales.
Here `s = g |t|`, `u = E |t|`, and `c` counts stages (and groups in the fixed-group bound). -/
def stepEnvelope (p : ℕ) (c k N s u ε : ℝ) : ℝ :=
  max 32 (max (p + 3 : ℝ) (max (N / ε)
    (max (2 * c * k * s) (max (8 * c * u / ε) (32 * c * k * s / ε)))))

/-- Logarithmic allowance for both the cutoff and the truncation degree. -/
def stepLog (z : ℝ) : ℝ := 16 * log z

/-- Fixed groups use multiplicity one. The uniform estimate uses the truncation allowance. -/
def stepMultiplicity (general : Bool) (p : ℕ) (z : ℝ) : ℝ :=
  if general then p + 3 + stepLog z else 1

/-- Rounded positive count for a dimensionless rate `a` and energy budget `b`. -/
def lowEnergyStepCount (p : ℕ) (a b : ℝ) : ℕ := max 1 ⌈a * (4 + b ^ (p : ℝ)⁻¹)⌉₊

theorem lowEnergyStepCount_pos (p : ℕ) (a b : ℝ) : 0 < lowEnergyStepCount p a b :=
  Nat.zero_lt_one.trans_le (le_max_left ..)

@[simp] theorem lowEnergyStepCount_zero (p : ℕ) (b : ℝ) : lowEnergyStepCount p 0 b = 1 := by
  simp [lowEnergyStepCount]

/-- Upper bound including the cost of rounding for every finite input. -/
theorem lowEnergyStepCount_le {p : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (lowEnergyStepCount p a b : ℝ) ≤ 1 + a * (4 + b ^ (p : ℝ)⁻¹) := by
  rw [lowEnergyStepCount, Nat.cast_max, max_le_iff]
  have h : 0 ≤ a * (4 + b ^ (p : ℝ)⁻¹) := by positivity
  exact ⟨by push_cast; linarith, (Nat.ceil_lt_add_one h).le.trans_eq (add_comm ..)⟩

/-- The ceiling simultaneously enforces a small step and the order-`p` energy budget. -/
theorem lowEnergyStepCount_spec {p : ℕ} (hp : 0 < p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let r : ℝ := lowEnergyStepCount p a b
    a / r ≤ 1 / 4 ∧ (a / r) ^ p * b ≤ 1 := by
  intro r
  have hr : 0 < r := by dsimp [r]; exact_mod_cast lowEnergyStepCount_pos p a b
  have h : a * (4 + b ^ (p : ℝ)⁻¹) ≤ r :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  have hroot := Real.rpow_nonneg hb (p : ℝ)⁻¹
  constructor
  · apply (div_le_iff₀ hr).mpr
    nlinarith only [h, mul_nonneg ha hroot]
  · have h' : a / r * b ^ (p : ℝ)⁻¹ ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hr]
      linarith only [h, ha, mul_add a 4 (b ^ (p : ℝ)⁻¹)]
    have hpow := pow_le_pow_left₀ (mul_nonneg (div_nonneg ha hr.le) hroot) h' p
    simpa only [mul_pow, Real.rpow_inv_natCast_pow hb hp.ne', one_pow] using hpow

/-- Count computed solely from physical parameters and the chosen envelope. -/
def simulationSteps (general : Bool) (p : ℕ) (c k s u ε z : ℝ) : ℕ :=
  lowEnergyStepCount p (2 * c * k * s * stepMultiplicity general p z)
    (8 * c * (u + 4 * k * s * stepLog z) / ε)

theorem stepEnvelope_le_iff {p : ℕ} {c k N s u ε z : ℝ} :
    stepEnvelope p c k N s u ε ≤ z ↔ 32 ≤ z ∧ (p : ℝ) + 3 ≤ z ∧ N / ε ≤ z ∧
      2 * c * k * s ≤ z ∧ 8 * c * u / ε ≤ z ∧ 32 * c * k * s / ε ≤ z := by
  simp only [stepEnvelope, max_le_iff]

/-- Even after rounding, the candidate count is polynomial in the envelope. -/
theorem simulationSteps_le_pow {p : ℕ} {c k N s u ε z : ℝ} (general : Bool)
    (hp : 1 ≤ p) (hc : 0 ≤ c) (hk : 0 ≤ k) (hs : 0 ≤ s) (hu : 0 ≤ u) (hε : 0 < ε)
    (hz : stepEnvelope p c k N s u ε ≤ z) :
    (simulationSteps general p c k s u ε z : ℝ) ≤ z ^ 10 := by
  obtain ⟨hz, hpz, _, hsz, huz, hksz⟩ := stepEnvelope_le_iff.mp hz
  have hz1 : 1 ≤ z := by linarith
  have hl : 0 ≤ stepLog z := mul_nonneg (by norm_num) (log_nonneg hz1)
  have hlz : stepLog z ≤ z ^ 2 := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < z)
    dsimp [stepLog]
    nlinarith [mul_nonneg (show 0 ≤ z - 16 by linarith) (show 0 ≤ z by linarith)]
  have hm : 0 ≤ stepMultiplicity general p z := by
    cases general
    · exact zero_le_one
    · change 0 ≤ (p : ℝ) + 3 + stepLog z
      positivity
  have hmz : stepMultiplicity general p z ≤ z ^ 3 := by
    have h2 := pow_le_pow_right₀ hz1 (show 1 ≤ 2 by decide)
    have h3 : 2 * z ^ 2 ≤ z ^ 3 := by
      rw [pow_succ z 2]
      nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ z - 2 by linarith)]
    cases general <;> simp [stepMultiplicity] <;> linarith
  let b := 8 * c * (u + 4 * k * s * stepLog z) / ε
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbz : b ≤ z ^ 4 := by
    have he : b = 8 * c * u / ε + (32 * c * k * s / ε) * stepLog z := by dsimp [b]; ring
    rw [he]
    have h := mul_le_mul hksz hlz hl (by linarith : 0 ≤ z)
    have h' := pow_le_pow_right₀ hz1 (show 1 ≤ 3 by decide)
    nlinarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ z) 3)
      (show 0 ≤ z - 2 by linarith)]
  have hroot : b ^ (p : ℝ)⁻¹ ≤ z ^ 4 := by
    apply (Real.rpow_le_rpow hb hbz (by positivity)).trans
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    simpa using Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hz1)
      (show (p : ℝ)⁻¹ ≤ 1 by rw [inv_le_one₀ (by positivity)]; exact h1)
  have ha := mul_le_mul hsz hmz hm (by linarith : 0 ≤ z)
  have hz4 : 4 ≤ z ^ 4 := by
    have := pow_le_pow_right₀ hz1 (show 1 ≤ 4 by decide)
    linarith
  have hprod := mul_le_mul ha (show 4 + b ^ (p : ℝ)⁻¹ ≤ 2 * z ^ 4 by linarith)
    (by positivity : 0 ≤ 4 + b ^ (p : ℝ)⁻¹) (by positivity : 0 ≤ z * z ^ 3)
  apply (lowEnergyStepCount_le (mul_nonneg (by positivity) hm) hb).trans
  have h8 : 1 ≤ z ^ 8 := one_le_pow₀ hz1
  have h9 := pow_le_pow_right₀ hz1 (show 9 ≤ 10 by decide)
  nlinarith only [hprod, h8, h9,
    mul_nonneg (pow_nonneg (by linarith : 0 ≤ z) 8) (show 0 ≤ z - 3 by linarith)]

/-- A common logarithmic bound for the actual per-step leakage budget after rounding. -/
theorem step_windows_le {p : ℕ} {E k g N ε r z : ℝ} (hk : 1 ≤ k) (hg : 0 ≤ g)
    (hN : 0 < N) (hε : 0 < ε) (hr : 0 < r) (hz : 32 ≤ z) (hNz : N / ε ≤ z)
    (hrz : r ≤ z ^ 10) :
    let δ := ε / (2 * r)
    let F := E + 4 * k * g * stepLog z
    fixedGroupCutoff E k g N δ ≤ F ∧ generalGroupCutoff E k g N δ ≤ F ∧
      (lowEnergyTruncation p k N δ : ℝ) ≤ stepMultiplicity true p z := by
  intro δ F
  have hz1 : 1 ≤ z := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlog : log (1 + 20 * (N / ε) * r) ≤ stepLog z := by
    apply le_trans _ (show log (z ^ 16) ≤ stepLog z by rw [Real.log_pow]; norm_num [stepLog])
    apply Real.log_le_log (by positivity)
    have h := mul_le_mul hNz hrz hr.le (by linarith : 0 ≤ z)
    have h1 := one_le_pow₀ (n := 11) hz1
    have h2 := pow_le_pow_right₀ hz1 (show 12 ≤ 16 by decide)
    nlinarith only [h, h1, h2,
      mul_nonneg (pow_nonneg (by linarith : 0 ≤ z) 11) (show 0 ≤ z - 21 by linarith)]
  have hid : N / δ = 2 * (N / ε) * r := by dsimp [δ]; field_simp
  have hd : 1 / 5 ≤ 1 - exp (-(1 / 4)) := by
    rw [exp_neg]
    have h := Real.add_one_le_exp (1 / 4)
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5 / 4)
      (show 5 / 4 ≤ exp (1 / 4) by linarith)
    rw [← one_div]
    linarith
  have hdiv : 2 * N / (k * δ * (1 - exp (-(1 / 4)))) ≤ 10 * (N / δ) := by
    apply (div_le_iff₀ (mul_pos (mul_pos (by linarith) hδ) (by linarith))).mpr
    have hkd := mul_le_mul hk hd (by norm_num) (by linarith : 0 ≤ k)
    calc
      2 * N ≤ 10 * N * (k * (1 - exp (-(1 / 4)))) := by
        nlinarith [mul_le_mul_of_nonneg_left hkd hN.le]
      _ = _ := by field_simp
  have h2 : exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [Real.exp_one_lt_three, sq_nonneg (3 - exp 1),
      mul_nonneg (sub_nonneg.mpr Real.exp_one_lt_three.le) (show 0 ≤ 3 + exp 1 by positivity)]
  have harg : 2 * N / (k * δ) ≤ 2 * (N / δ) := by
    rw [div_le_iff₀ (mul_pos (by linarith) hδ)]
    calc
      2 * N ≤ 2 * N * k := le_mul_of_one_le_right (by positivity) hk
      _ = _ := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · apply add_le_add_right (mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4 * k * g)) E
    apply (Real.log_le_log (by positivity) _).trans hlog
    rw [hid] at hdiv
    linarith
  · apply add_le_add_right (mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4 * k * g)) E
    apply (Real.log_le_log (by positivity) _).trans hlog
    rw [mul_div_assoc, hid]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 * (N / ε) * r by positivity),
      show 0 ≤ N / ε * r by positivity]
  · have hl := Real.log_nonneg hz1
    have harg' : log (2 * N / (k * δ)) ≤ stepLog z := by
      apply (Real.log_le_log (by positivity) _).trans hlog
      rw [hid] at harg
      linarith [show 0 ≤ N / ε * r by positivity]
    rw [lowEnergyTruncation, Nat.cast_max, max_le_iff]
    change _ ≤ (p : ℝ) + 3 + stepLog z ∧ _ ≤ _
    have hl' : 0 ≤ stepLog z := by dsimp [stepLog]; positivity
    constructor
    · push_cast
      linarith
    · have hceil := Nat.cast_le (α := ℝ) |>.mpr
            (Nat.ceil_le_ceil (add_le_add_left harg' 1))
      have hc := Nat.ceil_lt_add_one (show 0 ≤ stepLog z + 1 by positivity)
      change _ ≤ (p : ℝ) + 3 + stepLog z
      linarith [Nat.cast_nonneg (α := ℝ) p]

/-- Polynomial time in the site count gives an admissible polynomial envelope.
The energy assumption is the extensive bound `E ≤ N g` multiplied by total time. -/
theorem stepEnvelope_le_polynomial {p d : ℕ} {c k N s u ε A : ℝ} (hc : 0 ≤ c)
    (hk : 0 ≤ k) (hN : 1 ≤ N) (hε : 0 < ε) (hε' : ε ≤ 1) (hA : 0 ≤ A)
    (ht : s ≤ A * (N / ε) ^ d) (hu : u ≤ N * s) :
    let C : ℝ := 32 + (p + 3) + 2 * c * k * A + 8 * c * A + 32 * c * k * A
    stepEnvelope p c k N s u ε ≤ C * (N / ε) ^ (d + 2) := by
  intro C
  let q := N / ε
  have hq : 1 ≤ q := (one_le_div hε).mpr (hε'.trans hN)
  have hq' : 0 ≤ q := zero_le_one.trans hq
  have hi : 1 / ε ≤ q := div_le_div_of_nonneg_right hN hε.le
  have hqpow := one_le_pow₀ (n := d + 2) hq
  have hqlo : q ≤ q ^ (d + 2) := by
    simpa using pow_le_pow_right₀ hq (show 1 ≤ d + 2 by lia)
  have hqt := pow_le_pow_right₀ hq (show d ≤ d + 2 by lia)
  have hqs : s / ε ≤ A * q ^ (d + 2) := by
    calc
      s / ε = s * (1 / ε) := by ring
      _ ≤ (A * q ^ d) * q := mul_le_mul ht hi (by positivity) (by positivity)
      _ ≤ A * q ^ (d + 2) := by
        rw [mul_assoc, ← pow_succ]
        gcongr; lia
  have hqu : u / ε ≤ A * q ^ (d + 2) := by
    calc
      u / ε ≤ N * s / ε := div_le_div_of_nonneg_right hu hε.le
      _ = s * q := by dsimp [q]; ring
      _ ≤ (A * q ^ d) * q := mul_le_mul_of_nonneg_right ht hq'
      _ ≤ A * q ^ (d + 2) := by
        rw [mul_assoc, ← pow_succ]
        gcongr; lia
  have hC (x : ℝ) (hx : x ≤ C) (hx' : 0 ≤ x) : x ≤ C * q ^ (d + 2) :=
    (le_mul_of_one_le_right hx' hqpow).trans (mul_le_mul_of_nonneg_right hx (by positivity))
  have hparts : 0 ≤ 2 * c * k * A ∧ 0 ≤ 8 * c * A ∧ 0 ≤ 32 * c * k * A := by
    exact ⟨by positivity, by positivity, by positivity⟩
  rcases hparts with ⟨h₁, h₂, h₃⟩
  apply stepEnvelope_le_iff.mpr
  refine ⟨hC _ (by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) p]) (by norm_num),
    hC _ (by dsimp [C]; linarith) (by positivity), ?_, ?_, ?_, ?_⟩
  · apply hqlo.trans
    apply le_mul_of_one_le_left (by positivity)
    dsimp [C]
    linarith [Nat.cast_nonneg (α := ℝ) p]
  · calc
      _ ≤ 2 * c * k * (A * q ^ (d + 2)) := by gcongr; exact ht.trans (by gcongr)
      _ = (2 * c * k * A) * q ^ (d + 2) := by ring
      _ ≤ _ := by gcongr; dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) p]
  · rw [mul_div_assoc]
    calc
      _ ≤ 8 * c * (A * q ^ (d + 2)) := by gcongr
      _ = (8 * c * A) * q ^ (d + 2) := by ring
      _ ≤ _ := by gcongr; dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) p]
  · rw [mul_div_assoc]
    calc
      _ ≤ 32 * c * k * (A * q ^ (d + 2)) := by gcongr
      _ = (32 * c * k * A) * q ^ (d + 2) := by ring
      _ ≤ _ := by gcongr; dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) p]

/-- On a polynomial envelope, the logarithmic allowance grows at most linearly in
`1 + log (N / ε)`, with a constant depending only on the polynomial. -/
theorem stepLog_polynomial_le {C q : ℝ} (hC : 1 ≤ C) (hq : 1 ≤ q) (d : ℕ) :
    stepLog (C * q ^ d) ≤ 16 * (log C + d) * (1 + log q) := by
  have hq' : 0 < q := by linarith
  rw [stepLog, log_mul (by linarith) (pow_ne_zero _ hq'.ne'), log_pow]
  nlinarith [mul_nonneg (log_nonneg hC) (log_nonneg hq), Nat.cast_nonneg (α := ℝ) d]

/-- Uniform finite versions of the fixed-group and arbitrary-group asymptotics.
The system-family constant depends on the logarithmic envelope coefficient, locality,
stage multiplicity and order. The additive one covers rounding and short times. -/
theorem simulationSteps_le_scaled (general : Bool) {p : ℕ} {c k s u ε z L H : ℝ}
    (hc : 0 ≤ c) (hk : 0 ≤ k) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hL : 1 ≤ L) (hH : 0 ≤ H) (hl : 0 ≤ stepLog z)
    (hz : stepLog z ≤ H * L) :
    let B := s * ((u + s * L) / ε) ^ (p : ℝ)⁻¹
    let V := if general then L else 1
    let C := 2 * c * k * (p + 3 + H)
    let J := (1 + 8 * c * (1 + 4 * k * H)) ^ (p : ℝ)⁻¹
    (simulationSteps general p c k s u ε z : ℝ) ≤ (1 + C * (4 + J)) * (1 + V * B) := by
  intro B V C J
  let w := (u + s * L) / ε
  let y := w ^ (p : ℝ)⁻¹
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hy : 0 ≤ y := Real.rpow_nonneg hw _
  have hV : 0 ≤ V := by cases general <;> dsimp [V] <;> linarith
  have hVL : V ≤ L := by cases general <;> dsimp [V] <;> linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hM : 0 ≤ stepMultiplicity general p z := by
    cases general
    · exact zero_le_one
    · change 0 ≤ (p : ℝ) + 3 + stepLog z
      positivity
  have hMV : stepMultiplicity general p z ≤ (p + 3 + H) * V := by
    cases general
    · change 1 ≤ _ * 1
      linarith [Nat.cast_nonneg (α := ℝ) p]
    · change (p : ℝ) + 3 + stepLog z ≤ _ * L
      nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) + 3 by positivity) (sub_nonneg.mpr hL)]
  have hsz : V * s ≤ 1 + V * (s * y) := by
    by_cases hw1 : 1 ≤ w
    · have h1 := Real.one_le_rpow hw1 (by positivity : 0 ≤ (p : ℝ)⁻¹)
      linarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hs h1) hV]
    · have h1 := (div_lt_one hε).mp (lt_of_not_ge hw1 : w < 1)
      nlinarith [mul_le_mul_of_nonneg_right hVL hs, mul_nonneg hV (mul_nonneg hs hy)]
  let b := 8 * c * (u + 4 * k * s * stepLog z) / ε
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hy' : b ^ (p : ℝ)⁻¹ ≤ J * y := by
    rw [show J * y = ((1 + 8 * c * (1 + 4 * k * H)) * w) ^ (p : ℝ)⁻¹ by
      exact (Real.mul_rpow (by positivity) hw).symm]
    apply Real.rpow_le_rpow hb _ (by positivity)
    dsimp [b, w]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hε.le
    have := mul_le_mul_of_nonneg_left hz (show 0 ≤ 8 * c * (4 * k * s) by positivity)
    nlinarith only [this, hu, mul_nonneg hs (by linarith : 0 ≤ L),
      mul_nonneg (show 0 ≤ 8 * c by positivity) (mul_nonneg hs (by linarith : 0 ≤ L)),
      mul_nonneg (show 0 ≤ 32 * c * k * H by positivity) hu]
  have ha : 2 * c * k * s * stepMultiplicity general p z ≤ C * (V * s) := by
    calc
      _ ≤ 2 * c * k * s * ((p + 3 + H) * V) := by gcongr
      _ = _ := by dsimp [C]; ring
  apply (lowEnergyStepCount_le (mul_nonneg (by positivity) hM) hb).trans
  have hab := mul_le_mul ha (add_le_add_right hy' 4) (by positivity : 0 ≤ 4 + b ^ (p : ℝ)⁻¹)
    (mul_nonneg hC (mul_nonneg hV hs))
  change _ ≤ (1 + C * (4 + J)) * (1 + V * (s * y))
  nlinarith only [hab, mul_le_mul_of_nonneg_left hsz (show 0 ≤ 4 * C by positivity),
    mul_nonneg hC hJ, mul_nonneg hV (mul_nonneg hs hy)]

/-- Fixed-order, fixed-group count when the energy-time and logarithmic window are
bounded by a common scale `W`. This also applies to a polylogarithmic scale. -/
theorem fixed_simulationSteps_le_scale {p : ℕ} {c k s u ε z W U H : ℝ} (hc : 0 ≤ c)
    (hk : 0 ≤ k) (hs : 0 ≤ s) (hu : 0 ≤ u) (hε : 0 < ε) (hW : 1 ≤ W)
    (hl : 0 ≤ stepLog z) (huW : u ≤ U * W) (hlW : stepLog z ≤ H * W)
    (hU : 0 ≤ U) (hH : 0 ≤ H) :
    (simulationSteps false p c k s u ε z : ℝ) ≤
      (1 + 2 * c * k * s * (4 + (8 * c * (U + 4 * k * s * H) / ε) ^ (p : ℝ)⁻¹)) *
        W ^ (p : ℝ)⁻¹ := by
  let j := 8 * c * (U + 4 * k * s * H) / ε
  have hj : 0 ≤ j := by dsimp [j]; positivity
  have hr := Real.one_le_rpow hW (by positivity : 0 ≤ (p : ℝ)⁻¹)
  have he : 8 * c * (u + 4 * k * s * stepLog z) / ε ≤ j * W := by
    dsimp [j]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hε.le
    calc
      _ ≤ 8 * c * (U * W + 4 * k * s * (H * W)) := by gcongr
      _ = _ := by ring
  have hroot := Real.rpow_le_rpow (by positivity) he (by positivity : 0 ≤ (p : ℝ)⁻¹)
  rw [Real.mul_rpow hj (by linarith)] at hroot
  have h := lowEnergyStepCount_le (p := p) (a := 2 * c * k * s * stepMultiplicity false p z)
    (b := 8 * c * (u + 4 * k * s * stepLog z) / ε) (by change 0 ≤ _ * 1; positivity) (by positivity)
  apply h.trans
  change 1 + _ * 1 * _ ≤ (1 + 2 * c * k * s * (4 + j ^ (p : ℝ)⁻¹)) * _
  nlinarith only [mul_le_mul_of_nonneg_left hroot (show 0 ≤ 2 * c * k * s by positivity),
    hr, mul_le_mul_of_nonneg_left hr (show 0 ≤ 8 * c * k * s by positivity)]

/-- At fixed precision the logarithmic allowance is bounded by the square-root site scale. -/
theorem one_add_log_div_le_sqrt {N ε : ℝ} (hN : 1 ≤ N) (hε : 0 < ε) (hε' : ε ≤ 1) :
    1 + log (N / ε) ≤ (3 - log ε) * sqrt N := by
  have h1 : 1 ≤ sqrt N := (Real.one_le_sqrt).mpr hN
  have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < sqrt N)
  have h3 := Real.log_sqrt (by linarith : 0 ≤ N)
  rw [Real.log_div (by linarith) hε.ne']
  nlinarith [mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hε.le hε')) (sub_nonneg.mpr h1)]

/-- The order root of the square-root site scale has exponent `1/(2p)`. -/
theorem sqrt_rpow_inv_order {N : ℝ} (hN : 0 ≤ N) (p : ℕ) :
    (sqrt N) ^ (p : ℝ)⁻¹ = N ^ (1 / (2 * (p : ℝ))) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN]
  congr 1
  ring

/-- With fixed accuracy, time, locality and group multiplicity, a square-root energy-time
bound gives a count proportional to `N^(1/(2p))`. The coefficient is independent of `N`. -/
theorem fixedSteps_le_sqrt_sites {p : ℕ} {c k N s u ε U : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hN : 1 ≤ N) (hs : 0 ≤ s) (hu : 0 ≤ u) (hε : 0 < ε) (hU : 0 ≤ U) (huN : u ≤ U * sqrt N) :
    let z := stepEnvelope p c k N s u ε
    let C := stepEnvelope p c k 1 s U ε
    let H := 48 * (log C + 1)
    (simulationSteps false p c k s u ε z : ℝ) ≤
      (1 + 2 * c * k * s * (4 + (8 * c * (U + 4 * k * s * H) / ε) ^ (p : ℝ)⁻¹)) *
        N ^ (1 / (2 * (p : ℝ))) := by
  intro z C H
  have hcenv : stepEnvelope p c k 1 s U ε ≤ C := le_rfl
  obtain ⟨hC, hCp, hCε, hCs, hCu, hCk⟩ := stepEnvelope_le_iff.mp hcenv
  have hC1 : 1 ≤ C := by linarith
  have hCN := le_mul_of_one_le_right (by linarith : 0 ≤ C) hN
  have hsqrt := (Real.one_le_sqrt).mpr hN
  have hsqrtN : sqrt N ≤ N := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ N)]
  have hz : z ≤ C * N := by
    refine stepEnvelope_le_iff.mpr ⟨hC.trans hCN, hCp.trans hCN, ?_, hCs.trans hCN, ?_,
      hCk.trans hCN⟩
    · convert mul_le_mul_of_nonneg_right hCε (by linarith : 0 ≤ N) using 1; ring
    · calc
        _ ≤ 8 * c * (U * N) / ε := by
          gcongr
          exact huN.trans (mul_le_mul_of_nonneg_left hsqrtN hU)
        _ = (8 * c * U / ε) * N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCu (by linarith)
  have hz32 := (stepEnvelope_le_iff.mp (le_refl (stepEnvelope p c k N s u ε))).1
  have hlog := Real.log_nonneg hC1
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hzlog : stepLog z ≤ H * sqrt N := by
    have h₁ := Real.log_le_log (show 0 < z by change 32 ≤ z at hz32; linarith) hz
    have h₂ := stepLog_polynomial_le hC1 hN 1
    rw [pow_one, Nat.cast_one] at h₂
    have h₃ := one_add_log_div_le_sqrt (ε := 1) hN zero_lt_one le_rfl
    simp only [div_one, Real.log_one, sub_zero] at h₃
    calc
      _ ≤ stepLog (C * N) := mul_le_mul_of_nonneg_left h₁ (by norm_num)
      _ ≤ _ := h₂.trans ((mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq
        (by dsimp [H]; ring))
  rw [← sqrt_rpow_inv_order (by linarith : 0 ≤ N)]
  exact fixed_simulationSteps_le_scale hc hk hs hu hε hsqrt
    (mul_nonneg (by norm_num) (Real.log_nonneg (by change 32 ≤ z at hz32; linarith)))
    huN hzlog hU hH

end TrotterError
