/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Basic
public import FQFP.Analysis.Normed.Algebra.ProductFormula.RootRate

/-!
# Slice selection for product-formula simulation

The slice counts cap the exponential by requiring `r ≥ T * L`. Each power-law
term gets its own tolerance and the resulting thresholds are rounded up to a
positive natural number. Here `T` is the magnitude of the evolution time.
-/

@[expose] public noncomputable section

namespace TrotterError

/-- Round up the slice threshold, taking `x` as the base scale and `w` as its multiplier. -/
def sliceCount (x w : ℝ) : ℕ := ⌈max 1 (x * max 1 w)⌉₊

private lemma sliceCount_pos (x w : ℝ) : 0 < sliceCount x w :=
  Nat.ceil_pos.mpr (zero_lt_one.trans_le (le_max_left ..))

/-- The selected count is the least positive integer above both thresholds. -/
lemma sliceCount_le_iff {x w : ℝ} {r : ℕ} (hx : 0 ≤ x) :
    sliceCount x w ≤ r ↔ 0 < r ∧ x ≤ r ∧ x * w ≤ r := by
  rw [sliceCount, Nat.ceil_le, max_le_iff, Nat.one_le_cast, mul_max_of_nonneg _ _ hx,
    mul_one, max_le_iff, Nat.lt_iff_add_one_le]

/-- The least count enforcing the exponential cap and one power-law error bound. -/
lemma sliceCount_rootRate_le_iff {x u ε : ℝ} {p r : ℕ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hε : 0 < ε) (hp : 0 < p) :
    sliceCount x (rootRate u ε p) ≤ r ↔
      0 < r ∧ x ≤ r ∧ x ^ p * u / (r : ℝ) ^ p ≤ ε := by
  rw [sliceCount_le_iff hx]
  exact and_congr_right fun hr ↦ and_congr_right' (mul_rootRate_le_iff hx hu hε
    (Nat.cast_pos.mpr hr) hp)

/-- With two error terms, both must meet their individual tolerances at the same count. -/
lemma sliceCount_max_rootRate_le_iff {x a b ε : ℝ} {p q r : ℕ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) (hp : 0 < p) (hq : 0 < q) :
    sliceCount x (max (rootRate a ε p) (rootRate b ε q)) ≤ r ↔
      0 < r ∧ x ≤ r ∧ x ^ p * a / (r : ℝ) ^ p ≤ ε ∧ x ^ q * b / (r : ℝ) ^ q ≤ ε := by
  rw [sliceCount_le_iff hx, mul_max_of_nonneg _ _ hx, max_le_iff]
  refine and_congr_right fun hr ↦ and_congr_right' ?_
  have hR : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [mul_rootRate_le_iff hx ha hε hR hp, mul_rootRate_le_iff hx hb hε hR hq]

private lemma mul_div_sliceCount_le {x g w : ℝ} (hx : 0 ≤ x) (hg : 0 ≤ g) :
    g * x / (sliceCount x w : ℝ) ≤ g := by
  obtain ⟨hr, hscale, _⟩ := (sliceCount_le_iff (w := w) hx).mp le_rfl
  exact (div_le_iff₀ (Nat.cast_pos.mpr hr)).mpr (mul_le_mul_of_nonneg_left hscale hg)

/-- Selecting the larger threshold bounds the sum of two half-weighted power errors. -/
private lemma add_powerErrors_div_two_le {x a b ε : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hε : 0 < ε) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    let R : ℝ := sliceCount x (max (rootRate a ε p) (rootRate b ε q))
    (x ^ p * a / R ^ p + x ^ q * b / R ^ q) / 2 ≤ ε := by
  obtain ⟨_, _, h₁, h₂⟩ := (sliceCount_max_rootRate_le_iff hx ha hb hε hp hq).mp le_rfl
  exact (div_le_div_of_nonneg_right (add_le_add h₁ h₂) zero_le_two).trans_eq (add_self_div_two ε)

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

/-- Fixed coefficients affect only the constant in a two-term slice bound. -/
private lemma exists_sliceCount_max_le_rate {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y ε : ℝ}, 1 ≤ x → 0 ≤ y → 0 < ε → ε ≤ 1 →
      (sliceCount x (max (rootRate (a * x) ε p) (rootRate (b * y) ε q)) : ℝ) ≤
        C * (x * max (rootRate x ε p) (rootRate y ε q)) := by
  let c := max 1 (max (a ^ ((p : ℝ)⁻¹)) (b ^ ((q : ℝ)⁻¹)))
  have hc : 1 ≤ c := le_max_left ..
  refine ⟨c + 1, by linarith, ?_⟩
  intro x y ε hx hy hε hε₁
  let m := max (rootRate x ε p) (rootRate y ε q)
  have hm : 1 ≤ m :=
    (Real.one_le_rpow ((one_le_div hε).mpr (hε₁.trans hx))
      (by positivity : 0 ≤ (p : ℝ)⁻¹)).trans (le_max_left ..)
  have bound {u v : ℝ} {n : ℕ} (hu : 0 ≤ u) (hv : 0 ≤ v)
      (hu' : u ^ ((n : ℝ)⁻¹) ≤ c) (hv' : rootRate v ε n ≤ m) :
      rootRate (u * v) ε n ≤ c * m := by
    rw [rootRate, mul_div_assoc, Real.mul_rpow hu (div_nonneg hv hε.le)]
    exact mul_le_mul hu' hv' (Real.rpow_nonneg (div_nonneg hv hε.le) _) (zero_le_one.trans hc)
  apply sliceCount_le_of_rate_le hx hm hc
  exact max_le
    (bound ha (zero_le_one.trans hx) ((le_max_left ..).trans (le_max_right ..)) (le_max_left ..))
    (bound hb hy ((le_max_right ..).trans (le_max_right ..)) (le_max_right ..))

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

private lemma suzukiSquareCoeff_nonneg (n : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    0 ≤ suzukiSquareCoeff n g := by
  unfold suzukiSquareCoeff
  positivity

private lemma suzukiMeanCoeff_nonneg (n : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    0 ≤ suzukiMeanCoeff n g := by
  unfold suzukiMeanCoeff
  positivity

private lemma suzukiUnitaryCoeff_nonneg (n : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    0 ≤ suzukiUnitaryCoeff n g := by
  unfold suzukiUnitaryCoeff
  positivity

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
  have hn : 0 < n := Nat.mul_pos (by decide) k.pos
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
      (mul_nonneg (suzukiSquareCoeff_nonneg n hg) hx)
      (mul_nonneg (suzukiMeanCoeff_nonneg n hg) hT) hε (by lia) hn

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
  have hn : 0 < n := Nat.mul_pos (by decide) k.pos
  obtain ⟨hr, hxR, ha⟩ := (sliceCount_rootRate_le_iff hx
    (mul_nonneg (suzukiUnitaryCoeff_nonneg n hg) hx) hε hn).mp le_rfl
  have hR : 0 < R := Nat.cast_pos.mpr hr
  have hscale : g * x / R ≤ g := (div_le_iff₀ hR).mpr (mul_le_mul_of_nonneg_left hxR hg)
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

/-- At fixed `Λ`, the first-order count grows at most as `(T L)^(3/2) / sqrt ε`
when `T * L ≥ 1` and `0 < ε ≤ 1`. -/
theorem randomizedLieTrotterSlices_le_rate (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (T ε : ℝ), 1 ≤ T * L → 0 < ε → ε ≤ 1 →
      (randomizedLieTrotterSlices L T Λ ε : ℝ) ≤
        C * (T * L * ((T * L) / ε) ^ ((2 : ℝ)⁻¹)) := by
  obtain ⟨C, hC, h⟩ := exists_sliceCount_max_le_rate
    (by positivity : 0 ≤ 2 * Λ ^ 4 * Real.exp (2 * Λ))
    (by positivity : 0 ≤ 4 * Λ ^ 3 / 3 * Real.exp Λ) 3 2
  refine ⟨C, hC, ?_⟩
  intro L T ε hx hε hε₁
  have hroot : rootRate (T * L) ε 3 ≤ rootRate (T * L) ε 2 :=
    Real.rpow_le_rpow_of_exponent_le ((one_le_div hε).mpr (hε₁.trans hx)) (by norm_num)
  specialize h hx (zero_le_one.trans hx) hε hε₁
  rw [max_eq_right hroot] at h
  exact h

/-- At fixed `k, Λ`, the randomized Suzuki count has the two rates of the complexity bound. -/
theorem randomizedSuzukiSlices_le_rate (k : ℕ+) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    let n := 2 * (k : ℕ)
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (T ε : ℝ), 0 ≤ T → 1 ≤ T * L → 0 < ε → ε ≤ 1 →
      (randomizedSuzukiSlices k L T Λ ε : ℝ) ≤ C * (T * L *
        max (((T * L) / ε) ^ (((2 * n + 1 : ℕ) : ℝ)⁻¹)) ((T / ε) ^ ((n : ℝ)⁻¹))) := by
  let n := 2 * (k : ℕ)
  let g := (suzukiStages k : ℝ) * Λ
  have hg : 0 ≤ g := by positivity
  obtain ⟨C, hC, h⟩ := exists_sliceCount_max_le_rate
    (suzukiSquareCoeff_nonneg n hg) (suzukiMeanCoeff_nonneg n hg) (2 * n + 1) n
  exact ⟨C, hC, fun _ _ _ hT hx hε hε₁ ↦ h hx hT hε hε₁⟩

/-- At fixed `k, Λ`, the deterministic Suzuki count has the usual `1 / (2k)` rate. -/
theorem deterministicSuzukiSlices_le_rate (k : ℕ+) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    let n := 2 * (k : ℕ)
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (T ε : ℝ), 1 ≤ T * L → 0 < ε → ε ≤ 1 →
      (deterministicSuzukiSlices k L T Λ ε : ℝ) ≤
        C * (T * L * ((T * L) / ε) ^ ((n : ℝ)⁻¹)) := by
  let n := 2 * (k : ℕ)
  let g := (suzukiStages k : ℝ) * Λ
  have ha := suzukiUnitaryCoeff_nonneg n (by positivity : 0 ≤ g)
  obtain ⟨C, hC, h⟩ := exists_sliceCount_max_le_rate ha ha n n
  refine ⟨C, hC, ?_⟩
  intro L T ε hx hε hε₁
  specialize h hx (zero_le_one.trans hx) hε hε₁
  rw [max_self, max_self] at h
  exact h

end TrotterError
