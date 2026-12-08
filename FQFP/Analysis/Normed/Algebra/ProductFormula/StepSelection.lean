/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Slice selection for product-formula simulation

The slice counts cap the exponential by requiring `r ≥ T * L`. Each power-law
term gets its own tolerance and the resulting thresholds are rounded up to a
positive natural number. Here `T` is the magnitude of the evolution time.
-/

@[expose] public noncomputable section

namespace TrotterError

/-- Threshold on the positive denominator of a term `u / R ^ p` at tolerance `ε`. -/
def rootRate (u ε : ℝ) (p : ℕ) : ℝ := (u / ε) ^ ((p : ℝ)⁻¹)

/-- Round up the slice threshold, taking `x` as the base scale and `w` as its multiplier. -/
def sliceCount (x w : ℝ) : ℕ := ⌈max 1 (x * max 1 w)⌉₊

private lemma sliceCount_pos (x w : ℝ) : 0 < sliceCount x w :=
  Nat.ceil_pos.mpr (zero_lt_one.trans_le (le_max_left ..))

private lemma mul_le_sliceCount {x y w : ℝ} (hx : 0 ≤ x) (hy : y ≤ max 1 w) :
    x * y ≤ sliceCount x w :=
  (mul_le_mul_of_nonneg_left hy hx).trans ((le_max_right ..).trans (Nat.le_ceil _))

private lemma mul_div_sliceCount_le {x g w : ℝ} (hx : 0 ≤ x) (hg : 0 ≤ g) :
    g * x / (sliceCount x w : ℝ) ≤ g := by
  have hR : 0 < (sliceCount x w : ℝ) := Nat.cast_pos.mpr (sliceCount_pos x w)
  have hscale : x ≤ sliceCount x w := by
    simpa only [mul_one] using mul_le_sliceCount hx (le_max_left 1 w)
  exact (div_le_iff₀ hR).mpr (mul_le_mul_of_nonneg_left hscale hg)

private lemma powerError_le_of_rootRate_le {x u ε w : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hε : 0 < ε) {p : ℕ} (hp : 0 < p) (hw : rootRate u ε p ≤ w) :
    x ^ p * u / (sliceCount x w : ℝ) ^ p ≤ ε := by
  have hr : 0 < (sliceCount x w : ℝ) := by exact_mod_cast sliceCount_pos x w
  have h := mul_le_sliceCount hx (hw.trans (le_max_right 1 w))
  have hpow := pow_le_pow_left₀ (mul_nonneg hx (Real.rpow_nonneg (div_nonneg hu hε.le) _)) h p
  change (x * ((u / ε) ^ ((p : ℝ)⁻¹))) ^ p ≤ _ at hpow
  rw [mul_pow, Real.rpow_inv_natCast_pow (div_nonneg hu hε.le) hp.ne'] at hpow
  rw [div_le_iff₀ (pow_pos hr p)]
  rw [← mul_div_assoc, div_le_iff₀ hε] at hpow
  exact hpow.trans_eq (mul_comm ..)

/-- Selecting the larger threshold bounds the sum of two half-weighted power errors. -/
private lemma add_powerErrors_div_two_le {x a b ε : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hε : 0 < ε) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    let R : ℝ := sliceCount x (max (rootRate a ε p) (rootRate b ε q))
    (x ^ p * a / R ^ p + x ^ q * b / R ^ q) / 2 ≤ ε := by
  let w := max (rootRate a ε p) (rootRate b ε q)
  have hleft : rootRate a ε p ≤ w := le_max_left ..
  have hright : rootRate b ε q ≤ w := le_max_right ..
  exact (div_le_div_of_nonneg_right
    (add_le_add (powerError_le_of_rootRate_le hx ha hε hp hleft)
      (powerError_le_of_rootRate_le hx hb hε hq hright)) zero_le_two).trans_eq (add_self_div_two ε)

private lemma sliceCount_le_of_rate_le {x w m c : ℝ} (hx : 1 ≤ x) (hm : 1 ≤ m)
    (hc : 1 ≤ c) (hw : w ≤ c * m) : (sliceCount x w : ℝ) ≤ (c + 1) * (x * m) := by
  have hxm : 1 ≤ x * m := one_le_mul_of_one_le_of_one_le hx hm
  have hcm : 1 ≤ c * m := one_le_mul_of_one_le_of_one_le hc hm
  have hxw : x * max 1 w ≤ c * (x * m) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (max_le hcm hw) (zero_le_one.trans hx)
  have hceil := (Nat.ceil_lt_add_one (a := max 1 (x * max 1 w))
    (zero_le_one.trans (le_max_left ..))).le
  unfold sliceCount
  rw [add_mul, one_mul]
  exact hceil.trans (add_le_add (max_le (one_le_mul_of_one_le_of_one_le hc hxm) hxw) hxm)

private lemma rootRate_mul (a u ε : ℝ) (p : ℕ) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hε : 0 < ε) : rootRate (a * u) ε p = a ^ ((p : ℝ)⁻¹) * rootRate u ε p := by
  simp only [rootRate, mul_div_assoc, Real.mul_rpow ha (div_nonneg hu hε.le)]

private lemma rootRate_one_le {u ε : ℝ} (hu : ε ≤ u) (hε : 0 < ε) (p : ℕ) :
    1 ≤ rootRate u ε p :=
  Real.one_le_rpow ((one_le_div hε).mpr hu) (by positivity)

/-- Positive slices sufficient for the two terms of the randomized Lie–Trotter bound. -/
def randomizedLieTrotterSlices (L : ℕ) (T Λ ε : ℝ) : ℕ :=
  let x := T * L
  sliceCount x (max (rootRate ((2 * Λ ^ 4 * Real.exp (2 * Λ)) * x) ε 3)
    (rootRate ((4 * Λ ^ 3 / 3 * Real.exp Λ) * x) ε 2))

/-- Capped Suzuki squared-error coefficient with half the tolerance allocated to its term. -/
def suzukiSquareCoeff (n : ℕ) (g : ℝ) : ℝ :=
  8 * g ^ (2 * n + 2) / ((n + 1).factorial : ℝ) ^ 2 * Real.exp (2 * g)

/-- Capped Suzuki mean-error coefficient with half the tolerance allocated to its term. -/
def suzukiMeanCoeff (n : ℕ) (g : ℝ) : ℝ :=
  4 * g ^ (n + 1) / (n - 1).factorial * Real.exp g

/-- Capped coefficient of the deterministic Suzuki unitary-channel error. -/
def suzukiUnitaryCoeff (n : ℕ) (g : ℝ) : ℝ :=
  4 * g ^ (n + 1) / (n + 1).factorial * Real.exp g

/-- Positive slices sufficient for the two terms of the randomized Suzuki bound. -/
def randomizedSuzukiSlices (k : ℕ+) (L : ℕ) (T Λ ε : ℝ) : ℕ :=
  let n := 2 * (k : ℕ)
  let g := (suzukiStages k : ℝ) * Λ
  let x := T * L
  sliceCount x (max (rootRate (suzukiSquareCoeff n g * x) ε (2 * n + 1))
    (rootRate (suzukiMeanCoeff n g * T) ε n))

/-- Positive slices sufficient for the fixed-order deterministic Suzuki bound. -/
def deterministicSuzukiSlices (k : ℕ+) (L : ℕ) (T Λ ε : ℝ) : ℕ :=
  let n := 2 * (k : ℕ)
  let g := (suzukiStages k : ℝ) * Λ
  let x := T * L
  sliceCount x (rootRate (suzukiUnitaryCoeff n g * x) ε n)

/-- The first-order selection always gives a positive slice count. -/
lemma randomizedLieTrotterSlices_pos (L : ℕ) (T Λ ε : ℝ) :
    0 < randomizedLieTrotterSlices L T Λ ε := sliceCount_pos ..

/-- The randomized Suzuki selection always gives a positive slice count. -/
lemma randomizedSuzukiSlices_pos (k : ℕ+) (L : ℕ) (T Λ ε : ℝ) :
    0 < randomizedSuzukiSlices k L T Λ ε := sliceCount_pos ..

/-- The deterministic Suzuki selection always gives a positive slice count. -/
lemma deterministicSuzukiSlices_pos (k : ℕ+) (L : ℕ) (T Λ ε : ℝ) :
    0 < deterministicSuzukiSlices k L T Λ ε := sliceCount_pos ..

/-- The selected first-order count makes the explicit diamond bound at most `ε`. -/
theorem randomizedLieTrotterSlices_spec (L : ℕ) {T Λ ε : ℝ}
    (hT : 0 ≤ T) (hΛ : 0 ≤ Λ) (hε : 0 < ε) :
    let c := Λ * T * (L : ℝ)
    let R : ℝ := randomizedLieTrotterSlices L T Λ ε
    c ^ 4 / R ^ 3 * Real.exp (2 * (c / R)) +
      2 * c ^ 3 / (3 * R ^ 2) * Real.exp (c / R) ≤ ε := by
  let R : ℝ := randomizedLieTrotterSlices L T Λ ε
  let x := T * (L : ℝ)
  let a := 2 * Λ ^ 4 * Real.exp (2 * Λ) * x
  let b := 4 * Λ ^ 3 / 3 * Real.exp Λ * x
  have hx : 0 ≤ x := by positivity
  have hscale : Λ * x / R ≤ Λ := mul_div_sliceCount_le hx hΛ
  change _ ≤ ε
  rw [mul_assoc Λ T]
  calc
    _ ≤ (Λ * x) ^ 4 / R ^ 3 * Real.exp (2 * Λ) +
        2 * (Λ * x) ^ 3 / (3 * R ^ 2) * Real.exp Λ := by gcongr
    _ = (x ^ 3 * a / R ^ 3 + x ^ 2 * b / R ^ 2) / 2 := by dsimp [a, b]; ring
    _ ≤ ε := add_powerErrors_div_two_le (a := a) (b := b) hx (by positivity) (by positivity)
      hε (by decide) (by decide)

/-- The selected high-order count bounds the two terms with their exponential caps. -/
theorem randomizedSuzukiSlices_spec (k : ℕ+) (L : ℕ) {T Λ ε : ℝ}
    (hT : 0 ≤ T) (hΛ : 0 ≤ Λ) (hε : 0 < ε) :
    let n := 2 * (k : ℕ)
    let g := (suzukiStages k : ℝ) * Λ
    let z := g * T
    let R : ℝ := randomizedSuzukiSlices k L T Λ ε
    4 * (z * L) ^ (2 * n + 2) / (((n + 1).factorial : ℝ) ^ 2 * R ^ (2 * n + 1)) *
      Real.exp (2 * (z * L / R)) +
      2 * z ^ (n + 1) * (L : ℝ) ^ n / ((n - 1).factorial * R ^ n) *
        Real.exp (z * L / R) ≤ ε := by
  let n := 2 * (k : ℕ)
  let g := (suzukiStages k : ℝ) * Λ
  let x := T * (L : ℝ)
  let R : ℝ := randomizedSuzukiSlices k L T Λ ε
  let a := suzukiSquareCoeff n g * x
  let b := suzukiMeanCoeff n g * T
  have hx : 0 ≤ x := by positivity
  have hg : 0 ≤ g := by positivity
  have hn : 0 < n := by dsimp [n]; have := k.pos; lia
  have hscale : g * x / R ≤ g := mul_div_sliceCount_le hx hg
  change _ ≤ ε
  rw [mul_assoc g T]
  calc
    _ ≤ 4 * (g * x) ^ (2 * n + 2) / (((n + 1).factorial : ℝ) ^ 2 * R ^ (2 * n + 1)) *
          Real.exp (2 * g) +
        2 * (g * T) ^ (n + 1) * (L : ℝ) ^ n / ((n - 1).factorial * R ^ n) * Real.exp g := by
      gcongr
    _ = (x ^ (2 * n + 1) * a / R ^ (2 * n + 1) + x ^ n * b / R ^ n) / 2 := by
      dsimp only [a, b, suzukiSquareCoeff, suzukiMeanCoeff]
      rw [mul_pow g x, mul_pow g T, show 2 * n + 2 = (2 * n + 1) + 1 by lia, pow_succ x,
        pow_succ T, show x ^ n = T ^ n * (L : ℝ) ^ n from mul_pow ..]
      ring
    _ ≤ ε := add_powerErrors_div_two_le (a := a) (b := b) hx
      (by unfold a suzukiSquareCoeff; positivity) (by unfold b suzukiMeanCoeff; positivity)
      hε (by lia) hn

/-- The deterministic count bounds the linear unitary-channel error after repetition. -/
theorem deterministicSuzukiSlices_spec (k : ℕ+) (L : ℕ) {T Λ ε : ℝ}
    (hT : 0 ≤ T) (hΛ : 0 ≤ Λ) (hε : 0 < ε) :
    let n := 2 * (k : ℕ)
    let y := (suzukiStages k : ℝ) * Λ * T * L
    let R : ℝ := deterministicSuzukiSlices k L T Λ ε
    R * (2 * (2 * ((y / R) ^ (n + 1) / (n + 1).factorial * Real.exp (y / R)))) ≤ ε := by
  let n := 2 * (k : ℕ)
  let g := (suzukiStages k : ℝ) * Λ
  let x := T * (L : ℝ)
  let R : ℝ := deterministicSuzukiSlices k L T Λ ε
  let a := suzukiUnitaryCoeff n g * x
  have hx : 0 ≤ x := by positivity
  have hg : 0 ≤ g := by positivity
  have hn : 0 < n := by dsimp [n]; have := k.pos; lia
  have hR : 0 < R := Nat.cast_pos.mpr (deterministicSuzukiSlices_pos k L T Λ ε)
  have hscale : g * x / R ≤ g := mul_div_sliceCount_le hx hg
  have ha : x ^ n * a / R ^ n ≤ ε :=
    powerError_le_of_rootRate_le (u := a) hx (by unfold a suzukiUnitaryCoeff; positivity)
      hε hn le_rfl
  change R * (2 * (2 * (((g * T * L) / R) ^ (n + 1) / _ * _))) ≤ ε
  rw [mul_assoc g T]
  calc
    _ ≤ R * (2 * (2 * ((g * x / R) ^ (n + 1) / (n + 1).factorial * Real.exp g))) := by gcongr
    _ = x ^ n * a / R ^ n := by
      dsimp only [a, suzukiUnitaryCoeff]
      rw [div_pow, mul_pow, pow_succ R, pow_succ x]
      field_simp
      ring
    _ ≤ ε := ha

private lemma rateBound_of_le {a u ε m c : ℝ} {p : ℕ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hε : 0 < ε)
    (hrate : rootRate u ε p ≤ m) (hc : a ^ ((p : ℝ)⁻¹) ≤ c) :
    rootRate (a * u) ε p ≤ c * m := by
  rw [rootRate_mul a u ε p ha hu hε]
  exact mul_le_mul hc hrate (Real.rpow_nonneg (div_nonneg hu hε.le) _)
    ((Real.rpow_nonneg ha _).trans hc)

/-- At fixed `Λ`, the first-order count grows at most as `(T L)^(3/2) / sqrt ε`
when `T * L ≥ 1` and `0 < ε ≤ 1`. -/
theorem randomizedLieTrotterSlices_le_rate (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (T ε : ℝ), 1 ≤ T * L → 0 < ε → ε ≤ 1 →
      (randomizedLieTrotterSlices L T Λ ε : ℝ) ≤
        C * (T * L * ((T * L) / ε) ^ ((2 : ℝ)⁻¹)) := by
  let a := 2 * Λ ^ 4 * Real.exp (2 * Λ)
  let b := 4 * Λ ^ 3 / 3 * Real.exp Λ
  let c := max 1 (max (a ^ ((3 : ℝ)⁻¹)) (b ^ ((2 : ℝ)⁻¹)))
  have hc : 1 ≤ c := le_max_left ..
  refine ⟨c + 1, by linarith, ?_⟩
  intro L T ε hx hε hε₁
  let x := T * (L : ℝ)
  let m := rootRate x ε 2
  have hm : 1 ≤ m := rootRate_one_le (hε₁.trans hx) hε 2
  have hroot : rootRate x ε 3 ≤ m := by
    unfold m rootRate
    norm_num only [Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hε).mpr (hε₁.trans hx)) (by norm_num)
  change (sliceCount x (max (rootRate (a * x) ε 3) (rootRate (b * x) ε 2)) : ℝ) ≤
    (c + 1) * (x * m)
  apply sliceCount_le_of_rate_le hx hm hc
  apply max_le
  · exact rateBound_of_le (by positivity) (zero_le_one.trans hx) hε hroot
      ((le_max_left ..).trans (le_max_right ..))
  · exact rateBound_of_le (by positivity) (zero_le_one.trans hx) hε le_rfl
      ((le_max_right ..).trans (le_max_right ..))

/-- At fixed `k, Λ`, the randomized Suzuki count has the two rates of the complexity bound. -/
theorem randomizedSuzukiSlices_le_rate (k : ℕ+) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    let n := 2 * (k : ℕ)
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (T ε : ℝ), 0 ≤ T → 1 ≤ T * L → 0 < ε → ε ≤ 1 →
      (randomizedSuzukiSlices k L T Λ ε : ℝ) ≤ C * (T * L *
        max (((T * L) / ε) ^ (((2 * n + 1 : ℕ) : ℝ)⁻¹)) ((T / ε) ^ ((n : ℝ)⁻¹))) := by
  let n := 2 * (k : ℕ)
  let g := (suzukiStages k : ℝ) * Λ
  let p := 2 * n + 1
  let a := suzukiSquareCoeff n g
  let b := suzukiMeanCoeff n g
  let c := max 1 (max (a ^ ((p : ℝ)⁻¹)) (b ^ ((n : ℝ)⁻¹)))
  have hc : 1 ≤ c := le_max_left ..
  have hg : 0 ≤ g := by positivity
  refine ⟨c + 1, by linarith, ?_⟩
  intro L T ε hT hx hε hε₁
  let x := T * (L : ℝ)
  let m := max (rootRate x ε p) (rootRate T ε n)
  have hm : 1 ≤ m := (rootRate_one_le (hε₁.trans hx) hε p).trans (le_max_left ..)
  change (sliceCount x (max (rootRate (a * x) ε p) (rootRate (b * T) ε n)) : ℝ) ≤
    (c + 1) * (x * m)
  apply sliceCount_le_of_rate_le hx hm hc
  apply max_le
  · exact rateBound_of_le (by unfold a suzukiSquareCoeff; positivity) (zero_le_one.trans hx) hε
      (le_max_left ..) ((le_max_left ..).trans (le_max_right ..))
  · exact rateBound_of_le (by unfold b suzukiMeanCoeff; positivity) hT hε
      (le_max_right ..) ((le_max_right ..).trans (le_max_right ..))

/-- At fixed `k, Λ`, the deterministic Suzuki count has the usual `1 / (2k)` rate. -/
theorem deterministicSuzukiSlices_le_rate (k : ℕ+) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    let n := 2 * (k : ℕ)
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (T ε : ℝ), 1 ≤ T * L → 0 < ε → ε ≤ 1 →
      (deterministicSuzukiSlices k L T Λ ε : ℝ) ≤
        C * (T * L * ((T * L) / ε) ^ ((n : ℝ)⁻¹)) := by
  let n := 2 * (k : ℕ)
  let g := (suzukiStages k : ℝ) * Λ
  let a := suzukiUnitaryCoeff n g
  let c := max 1 (a ^ ((n : ℝ)⁻¹))
  have hc : 1 ≤ c := le_max_left ..
  have hg : 0 ≤ g := by positivity
  refine ⟨c + 1, by linarith, ?_⟩
  intro L T ε hx hε hε₁
  let x := T * (L : ℝ)
  let m := rootRate x ε n
  have hm : 1 ≤ m := rootRate_one_le (hε₁.trans hx) hε n
  change (sliceCount x (rootRate (a * x) ε n) : ℝ) ≤ (c + 1) * (x * m)
  apply sliceCount_le_of_rate_le hx hm hc
  exact rateBound_of_le (by unfold a suzukiUnitaryCoeff; positivity) (zero_le_one.trans hx) hε
    le_rfl (le_max_right ..)

end TrotterError
