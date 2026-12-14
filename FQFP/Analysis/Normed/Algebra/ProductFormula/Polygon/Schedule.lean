/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Mesh and cutoffs for the polygon product formula

The time map compresses the positive auxiliary time axis to the unit physical interval.
The sine mesh and its cutoff estimates give the stage count in "Product Formulae with
Exponentially Improved Overhead", equations `eq:independent-cutoff` and
`eq:alpha-exact-stage-count`.
-/

@[expose] public section

namespace TrotterError

open Filter Finset Real
open scoped Topology

noncomputable section

/-- Physical time reached at auxiliary time `s`. -/
def sweepTime (s : ℝ) : ℝ := 1 - Real.exp (1 - Real.exp s)

/-- Physical width of cell `i` on the auxiliary grid of step `δ`. -/
def sweepWidth (δ : ℝ) (i : ℕ) : ℝ :=
  sweepTime ((i + 1 : ℝ) * δ) - sweepTime (i * δ)

/-- Physical time covered by the final Strang stage at cutoff `r`. -/
def sweepTail (δ : ℝ) (r : ℕ) : ℝ := Real.exp (1 - Real.exp (r * δ))

/-- The auxiliary and physical clocks start at zero. -/
@[simp] theorem sweepTime_zero : sweepTime 0 = 0 := by simp [sweepTime]

/-- The physical clock is increasing. -/
theorem monotone_sweepTime : Monotone sweepTime := by
  intro x y hxy
  unfold sweepTime
  exact sub_le_sub_left (Real.exp_le_exp.mpr
    (sub_le_sub_left (Real.exp_le_exp.mpr hxy) 1)) 1

/-- The physical clock approaches one as auxiliary time tends to infinity. -/
theorem tendsto_sweepTime : Tendsto sweepTime atTop (𝓝 1) := by
  have h := Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right atTop (1 : ℝ)
    (tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop))
  unfold sweepTime
  simpa [Function.comp_def, sub_eq_add_neg, add_comm] using h.const_sub 1

/-- All physical cell widths are nonnegative for a nonnegative auxiliary step. -/
theorem sweepWidth_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (i : ℕ) : 0 ≤ sweepWidth δ i :=
  sub_nonneg.mpr (monotone_sweepTime (by gcongr; linarith))

/-- The tail is positive at every finite cutoff. -/
theorem sweepTail_pos (δ : ℝ) (r : ℕ) : 0 < sweepTail δ r := Real.exp_pos _

/-- The residual physical time is the complement of the physical clock. -/
theorem sweepTail_eq_one_sub_sweepTime (δ : ℝ) (r : ℕ) :
    sweepTail δ r = 1 - sweepTime (r * δ) := by
  simp [sweepTail, sweepTime]

/-- The zero-cutoff sweep consists of one unit of physical time in its tail. -/
@[simp] theorem sweepTail_zero (δ : ℝ) : sweepTail δ 0 = 1 := by simp [sweepTail]

/-- One cell splits off from the remaining physical time when advancing the cutoff. -/
theorem sweepWidth_add_sweepTail (δ : ℝ) (r : ℕ) :
    sweepWidth δ r + sweepTail δ (r + 1) = sweepTail δ r := by
  simp only [sweepWidth, sweepTime, sweepTail, Nat.cast_add, Nat.cast_one]
  ring

/-- Advancing the cutoff decreases the residual physical time. -/
theorem antitone_sweepTail {δ : ℝ} (hδ : 0 ≤ δ) : Antitone (sweepTail δ) := by
  intro r s hrs
  unfold sweepTail
  gcongr

/-- The retained cells and the final tail cover one unit of physical time. -/
theorem sum_sweepWidth_add_sweepTail (δ : ℝ) (r : ℕ) :
    (∑ i ∈ range r, sweepWidth δ i) + sweepTail δ r = 1 := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, add_assoc, sweepWidth_add_sweepTail, ih]

/-- The residual physical time tends to zero at fixed positive grid step. -/
theorem tendsto_sweepTail {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (sweepTail δ) atTop (𝓝 0) := by
  rw [funext (sweepTail_eq_one_sub_sweepTime δ)]
  simpa only [Function.comp_def, sub_self] using
    (tendsto_sweepTime.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)).const_sub 1

/-- Auxiliary time at which the physical tail is `η`, for `0 < η ≤ 1`. -/
def sweepCutoffTime (η : ℝ) : ℝ := Real.log (1 + Real.log (1 / η))

/-- A tolerance at most one requires a nonnegative amount of auxiliary time. -/
theorem sweepCutoffTime_nonneg {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    0 ≤ sweepCutoffTime η :=
  Real.log_nonneg (le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hη).mpr hη₁)))

/-- Number of cells needed to reach the cutoff time. -/
def sweepCutoff (δ η : ℝ) : ℕ := ⌈sweepCutoffTime η / δ⌉₊

/-- Rounding up the auxiliary cutoff makes the remaining physical time at most `η`. -/
theorem sweepTail_sweepCutoff_le {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη₁ : η ≤ 1) :
    sweepTail δ (sweepCutoff δ η) ≤ η := by
  have hlog : 0 ≤ Real.log (1 / η) := log_nonneg ((le_div_iff₀ hη).mpr (by simpa))
  have hs : sweepCutoffTime η ≤ (sweepCutoff δ η : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have he := Real.exp_le_exp.mpr hs
  rw [sweepCutoffTime, Real.exp_log (by linarith : 0 < 1 + Real.log (1 / η))] at he
  rw [Real.log_div one_ne_zero hη.ne', Real.log_one] at he
  apply (Real.exp_le_exp.mpr (show 1 - Real.exp _ ≤ Real.log η by linarith [he])).trans_eq
  exact Real.exp_log hη

/-- Auxiliary step at vertex `j`, where the vertices run from `1` to `2*q-1`. -/
def polygonStep (q : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  δ * Real.sin (π / 2 * ((j : ℝ) / q))

/-- The tolerance used at each vertex, with `ρ` the radius at order `q`. -/
def polygonTailTolerance (q : ℕ) (δ ρ : ℝ) : ℝ := (δ / ρ) ^ (2 * q) / (4 * q)

/-- For a positive order and step within the radius, the tail tolerance is positive. -/
theorem polygonTailTolerance_pos {q : ℕ} (hq : 0 < q) {δ ρ : ℝ}
    (hδ : 0 < δ) (hle : δ ≤ ρ) : 0 < polygonTailTolerance q δ ρ := by
  have hρ := hδ.trans_le hle
  unfold polygonTailTolerance
  positivity

/-- At a positive order and within the radius, the tail tolerance is at most one. -/
theorem polygonTailTolerance_le_one {q : ℕ} (hq : 0 < q) {δ ρ : ℝ}
    (hδ : 0 < δ) (hle : δ ≤ ρ) : polygonTailTolerance q δ ρ ≤ 1 := by
  have hρ := hδ.trans_le hle
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  unfold polygonTailTolerance
  apply div_le_one_of_le₀ _ (by positivity)
  exact (pow_le_one₀ (by positivity) ((div_le_one hρ).mpr hle)).trans (by linarith)

/-- Cutoff at one polygon vertex. -/
def polygonCutoff (q : ℕ) (δ ρ : ℝ) (j : ℕ) : ℕ :=
  sweepCutoff (polygonStep q δ j) (polygonTailTolerance q δ ρ)

/-- All vertices have positive auxiliary steps. -/
theorem polygonStep_pos {q j : ℕ} (hj : j ∈ Ico 1 (2 * q)) {δ : ℝ} (hδ : 0 < δ) :
    0 < polygonStep q δ j := by
  obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (by lia)
  have hj' : (j : ℝ) < 2 * (q : ℝ) := by exact_mod_cast hj₂
  apply mul_pos hδ (sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  calc
    π / 2 * ((j : ℝ) / q) < π / 2 * 2 :=
      mul_lt_mul_of_pos_left ((div_lt_iff₀ hq).mpr hj') pi_div_two_pos
    _ = π := by ring

/-- Reflection of a vertex across the center preserves its auxiliary step. -/
theorem polygonStep_reflect {q j : ℕ} (hj : j ≤ 2 * q) (hq : 0 < q) (δ : ℝ) :
    polygonStep q δ (2 * q - j) = polygonStep q δ j := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  unfold polygonStep
  rw [Nat.cast_sub hj, Nat.cast_mul, Nat.cast_ofNat,
    show π / 2 * ((2 * (q : ℝ) - j) / q) = π - π / 2 * ((j : ℝ) / q) by field_simp,
    Real.sin_pi_sub]

/-- The center vertex uses the full auxiliary step. -/
theorem polygonStep_center {q : ℕ} (hq : 0 < q) (δ : ℝ) : polygonStep q δ q = δ := by
  simp [polygonStep, hq.ne']

/-- The per-vertex cutoff achieves the prescribed physical tail tolerance. -/
theorem sweepTail_polygonCutoff_le {q j : ℕ} (hj : j ∈ Ico 1 (2 * q))
    {δ ρ : ℝ} (hδ : 0 < δ) (hle : δ ≤ ρ) :
    sweepTail (polygonStep q δ j) (polygonCutoff q δ ρ j) ≤ polygonTailTolerance q δ ρ := by
  have hq : 0 < q := by have := mem_Ico.mp hj; lia
  exact sweepTail_sweepCutoff_le (polygonStep_pos hj hδ)
    (polygonTailTolerance_pos hq hδ hle) (polygonTailTolerance_le_one hq hδ hle)

/-- On the first half of the polygon the sine is bounded below by its chord. -/
theorem div_le_polygonSine {q j : ℕ} (hq : 0 < q) (hj : j ≤ q) :
    (j : ℝ) / q ≤ Real.sin (π / 2 * ((j : ℝ) / q)) := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  exact Real.le_sin_mul (by positivity) ((div_le_one hq').mpr (Nat.cast_le.mpr hj))

private theorem sum_polygon_reflect {M : Type*} [AddCommMonoid M] {q : ℕ} (hq : 0 < q)
    (f : ℕ → M) (hf : ∀ j ∈ Ico 1 q, f (2 * q - j) = f j) :
    ∑ j ∈ Ico 1 (2 * q), f j = 2 • (∑ j ∈ Ico 1 q, f j) + f q := by
  have href : (∑ j ∈ Ico 1 q, f j) = ∑ j ∈ Ico (q + 1) (2 * q), f j := by
    calc
      _ = ∑ j ∈ Ico 1 q, f (2 * q - j) := sum_congr rfl fun j hj => (hf j hj).symm
      _ = _ := by
        have h := sum_Ico_reflect f 1 (m := q) (n := 2 * q) (by lia)
        rwa [show 2 * q + 1 - q = q + 1 by lia, Nat.add_sub_cancel] at h
  rw [← sum_Ico_consecutive _ (show 1 ≤ q + 1 by lia) (show q + 1 ≤ 2 * q by lia),
    sum_Ico_succ_top hq, ← href, two_nsmul]
  ac_rfl

/-- Number of Strang stages before merging gates across stages or vertices. -/
def polygonStageCount (q : ℕ) (δ ρ : ℝ) : ℕ :=
  ∑ j ∈ Ico 1 (2 * q), (polygonCutoff q δ ρ j + 1)

/-- Each off-center step is counted twice and the center is counted once. -/
theorem polygonStageCount_eq {q : ℕ} (hq : 0 < q) (δ ρ : ℝ) :
    polygonStageCount q δ ρ =
      2 * (∑ j ∈ Ico 1 q, (polygonCutoff q δ ρ j + 1)) + polygonCutoff q δ ρ q + 1 := by
  unfold polygonStageCount
  rw [sum_polygon_reflect hq, Nat.nsmul_eq_mul, add_assoc]
  intro j hj
  unfold polygonCutoff
  rw [polygonStep_reflect (by have := (mem_Ico.mp hj).2; lia) hq]

/-- The reciprocal vertex steps are bounded by a harmonic sum on the first half. -/
theorem sum_inv_polygonStep_le {q : ℕ} (hq : 0 < q) {δ : ℝ} (hδ : 0 < δ) :
    ∑ j ∈ Ico 1 (2 * q), (polygonStep q δ j)⁻¹ ≤
      (2 * (q : ℝ) / δ) * (1 + Real.log q) := by
  have hcenter : (polygonStep q δ q)⁻¹ ≤ 2 * (polygonStep q δ q)⁻¹ := by
    rw [polygonStep_center hq δ]
    linarith [inv_nonneg.mpr hδ.le]
  have hhalf : ∀ j ∈ Icc 1 q, (polygonStep q δ j)⁻¹ ≤ ((q : ℝ) / δ) * (j : ℝ)⁻¹ := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr (by lia)
    have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have h := inv_anti₀ (mul_pos hδ (div_pos hj' hq'))
      (mul_le_mul_of_nonneg_left (div_le_polygonSine hq hj₂) hδ.le)
    unfold polygonStep
    exact h.trans_eq (by field_simp)
  have href : ∀ j ∈ Ico 1 q, (polygonStep q δ (2 * q - j))⁻¹ = (polygonStep q δ j)⁻¹ := by
    intro j hj
    rw [polygonStep_reflect (by have := (mem_Ico.mp hj).2; lia) hq]
  calc
    _ = 2 * (∑ j ∈ Ico 1 q, (polygonStep q δ j)⁻¹) + (polygonStep q δ q)⁻¹ := by
      rw [sum_polygon_reflect hq _ href, two_nsmul, two_mul]
    _ ≤ 2 * ∑ j ∈ Icc 1 q, (polygonStep q δ j)⁻¹ := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top hq, mul_add]
      exact add_le_add_right hcenter _
    _ ≤ 2 * ∑ j ∈ Icc 1 q, ((q : ℝ) / δ) * (j : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (sum_le_sum hhalf) (by norm_num)
    _ = (2 * (q : ℝ) / δ) * (harmonic q : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, ← mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log q) (by positivity)

private theorem polygonCutoffTime_le {q : ℕ} (hq : 2 ≤ q) {δ ρ : ℝ}
    (hδ : 0 < δ) (hle : δ ≤ ρ) :
    sweepCutoffTime (polygonTailTolerance q δ ρ) ≤
      3 * Real.log (q * Real.log (Real.exp 1 * ρ / δ)) := by
  have hρ := hδ.trans_le hle
  have hq' : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hq₀ : (0 : ℝ) < q := by linarith
  have hratio : 0 ≤ Real.log (ρ / δ) := log_nonneg ((one_le_div hδ).mpr hle)
  have ht : Real.log (Real.exp 1 * ρ / δ) = 1 + Real.log (ρ / δ) := by
    rw [mul_div_assoc, Real.log_mul (exp_ne_zero _) (div_ne_zero hρ.ne' hδ.ne'), Real.log_exp]
  have hinner : 1 + Real.log (1 / polygonTailTolerance q δ ρ) =
      1 + Real.log (4 * q) + (2 * (q : ℝ)) * Real.log (ρ / δ) := by
    unfold polygonTailTolerance
    rw [one_div_div, Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_div hδ.ne' hρ.ne', Real.log_div hρ.ne' hδ.ne', Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hbound : 1 + Real.log (1 / polygonTailTolerance q δ ρ) ≤
      4 * (q * (1 + Real.log (ρ / δ))) := by
    rw [hinner]
    nlinarith [Real.log_le_sub_one_of_pos (show 0 < 4 * (q : ℝ) by positivity),
      mul_nonneg hq₀.le hratio]
  have hpos : 0 < 1 + Real.log (1 / polygonTailTolerance q δ ρ) := by
    rw [hinner]
    have := Real.log_nonneg (show 1 ≤ 4 * (q : ℝ) by linarith)
    positivity
  have hlog : Real.log 2 ≤ Real.log (q * (1 + Real.log (ρ / δ))) := by
    apply Real.log_le_log (by norm_num)
    nlinarith [mul_nonneg hq₀.le hratio]
  unfold sweepCutoffTime
  rw [ht]
  calc
    _ ≤ Real.log (4 * (q * (1 + Real.log (ρ / δ)))) := Real.log_le_log hpos hbound
    _ = 2 * Real.log 2 + Real.log (q * (1 + Real.log (ρ / δ))) := by
      rw [Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow]
      norm_num
    _ ≤ _ := by linarith

/-- Pointwise stage bound with an absolute constant, for the radius range used in Theorem 2. -/
theorem polygonStageCount_le {q : ℕ} (hq : 2 ≤ q) {δ ρ : ℝ}
    (hδ : 0 < δ) (hle : δ ≤ ρ) (hδ₁ : δ ≤ 1) :
    (polygonStageCount q δ ρ : ℝ) ≤
      34 * ((q : ℝ) * Real.log q / δ) * Real.log (q * Real.log (Real.exp 1 * ρ / δ)) := by
  let L := Real.log (q * Real.log (Real.exp 1 * ρ / δ))
  let s := sweepCutoffTime (polygonTailTolerance q δ ρ)
  have hq₀ : 0 < q := by lia
  have hq' : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hρ := hδ.trans_le hle
  have hratio : 0 ≤ Real.log (ρ / δ) := log_nonneg ((one_le_div hδ).mpr hle)
  have hlogq : (1 / 2 : ℝ) ≤ Real.log q := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hlog2
    exact hlog2.trans (Real.log_le_log (by norm_num) hq')
  have hL : Real.log q ≤ L := by
    dsimp [L]
    rw [mul_div_assoc, Real.log_mul (exp_ne_zero _) (div_ne_zero hρ.ne' hδ.ne'), Real.log_exp]
    exact Real.log_le_log (by positivity)
      (by nlinarith [mul_nonneg (by positivity : 0 ≤ (q : ℝ)) hratio])
  have hs : s ≤ 3 * L := polygonCutoffTime_le hq hδ hle
  have hs₀ : 0 ≤ s :=
    sweepCutoffTime_nonneg (polygonTailTolerance_pos hq₀ hδ hle)
      (polygonTailTolerance_le_one hq₀ hδ hle)
  have hcost : ∀ j ∈ Ico 1 (2 * q), (polygonCutoff q δ ρ j : ℝ) + 1 ≤
      2 + (3 * L) * (polygonStep q δ j)⁻¹ := by
    intro j hj
    have hp := polygonStep_pos hj hδ
    have hceil := Nat.ceil_lt_add_one (div_nonneg hs₀ hp.le)
    have hd := mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr hp.le)
    change (⌈s / polygonStep q δ j⌉₊ : ℝ) + 1 ≤ _
    rw [div_eq_mul_inv] at hceil ⊢
    linarith
  have hround : 4 * (q : ℝ) ≤ 16 * ((q : ℝ) * Real.log q / δ) * L := by
    have h := mul_le_mul hlogq (hlogq.trans hL) (by norm_num) (by linarith)
    have h' : (1 / 4 : ℝ) ≤ Real.log q / δ * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith
    calc
      _ = 16 * (q : ℝ) * (1 / 4) := by ring
      _ ≤ 16 * (q : ℝ) * (Real.log q / δ * L) := by gcongr
      _ = _ := by ring
  have hharm : (2 * (q : ℝ) / δ) * (1 + Real.log q) ≤ 6 * (q * Real.log q / δ) := by
    calc
      _ ≤ (2 * (q : ℝ) / δ) * (3 * Real.log q) := by gcongr; linarith
      _ = _ := by ring
  change _ ≤ 34 * _ * L
  calc
    _ ≤ ∑ j ∈ Ico 1 (2 * q), (2 + 3 * L * (polygonStep q δ j)⁻¹) := by
      simpa only [polygonStageCount, Nat.cast_sum, Nat.cast_add, Nat.cast_one]
        using sum_le_sum hcost
    _ ≤ 4 * (q : ℝ) + 3 * L * ((2 * (q : ℝ) / δ) * (1 + Real.log q)) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Ico]
      have hcard : ((2 * q - 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
        exact_mod_cast Nat.sub_le (2 * q) 1
      have hsum := mul_le_mul_of_nonneg_left (sum_inv_polygonStep_le hq₀ hδ)
        (by linarith : 0 ≤ 3 * L)
      linarith
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hharm (by linarith : 0 ≤ 3 * L)
      nlinarith [hround, h]

end

end TrotterError
