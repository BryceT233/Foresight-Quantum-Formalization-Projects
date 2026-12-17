/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Carleman.ScalarQuadratic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Global Carleman error for the damped equation `x' = c x² - b x`

For each monomial of degree `k`, multiplication by `exp(k b t)` and the change
of time `τ = (c / b) (1 - exp(-b t))` turn the truncated evolution into the one
for `x' = x²`. This gives the exact truncation error at every order, including
order zero. If `|a c| < b`, the error is at most `|a| (|a c| / b)^N` on the
entire forward half-line. For `b > 0` and `a c ≤ b`, uniform convergence
holds precisely when `-b ≤ a c < b`. At the lower endpoint the bound is
`|a| / (N + 1)`.
-/

@[expose] public noncomputable section

open scoped Topology
open MvPolynomial Filter

namespace Carleman.DampedQuadratic

/-- The polynomial field `x ↦ c x² - b x`. -/
def vectorField (b c : ℝ) : Unit → MvPolynomial Unit ℝ :=
  fun _ => c • X () ^ 2 - b • X ()

/-- Time in the undamped quadratic equation after removing linear damping. -/
def scaledTime (b c t : ℝ) : ℝ := c / b * (1 - Real.exp (-b * t))

/-- The solution with initial value `a`, for nonzero `b` and away from the pole. -/
def solution (a b c t : ℝ) : ℝ :=
  Real.exp (-b * t) * ScalarQuadratic.solution a (scaledTime b c t)

lemma scaledTime_zero (b c : ℝ) : scaledTime b c 0 = 0 := by
  simp [scaledTime]

lemma solution_initial (a b c : ℝ) : solution a b c 0 = a := by
  simp [solution, scaledTime_zero]

private lemma exp_mul_hasDerivAt (b t : ℝ) :
    HasDerivAt (fun s => Real.exp (b * s)) (Real.exp (b * t) * b) t := by
  simpa using ((hasDerivAt_id' t).const_mul b).exp

lemma scaledTime_hasDerivAt (b c : ℝ) (hb : b ≠ 0) (t : ℝ) :
    HasDerivAt (scaledTime b c) (c * Real.exp (-b * t)) t := by
  apply (((exp_mul_hasDerivAt (-b) t).const_sub 1).const_mul (c / b)).congr_deriv
  field_simp

/-- The rescaled trajectory solves the original equation wherever the formula is regular. -/
lemma solution_hasDerivAt (a b c : ℝ) (hb : b ≠ 0) (t : ℝ)
    (ht : 1 - a * scaledTime b c t ≠ 0) :
    HasDerivAt (solution a b c) (c * solution a b c t ^ 2 - b * solution a b c t) t := by
  have h := (ScalarQuadratic.solution_hasDerivAt a _ ht).comp t (scaledTime_hasDerivAt b c hb t)
  apply ((exp_mul_hasDerivAt (-b) t).mul h).congr_deriv
  simp only [solution, Function.comp_apply]
  ring

private def coordinate (a b c : ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  carlemanLiftedApproximant (vectorField b c) (fun _ => a) N t
    ((truncTotal Unit ℝ (N + 1)).rangeRestrict (X () ^ k))

private lemma derivation_X_pow (b c : ℝ) (k : ℕ) :
    mkDerivation ℝ (vectorField b c) (X () ^ k) =
      (k : ℝ) • (c • (X () : MvPolynomial Unit ℝ) ^ (k + 1) - b • X () ^ k) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Derivation.leibniz_pow]
    simp only [Nat.add_sub_cancel, mkDerivation_X, vectorField, smul_eq_mul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, mul_sub, mul_smul_comm, mul_smul_comm,
      ← pow_add, ← pow_succ]

private lemma coordinate_hasDerivAt (a b c : ℝ) (N k : ℕ) (hk : k ≤ N) (t : ℝ) :
    HasDerivAt (coordinate a b c N k)
      ((k : ℝ) * (c * coordinate a b c N (k + 1) t - b * coordinate a b c N k t)) t := by
  unfold coordinate
  simpa only [truncTotal_X_pow, ite_eq_left (Nat.lt_succ_of_le hk), derivation_X_pow,
    map_sub, map_smul, smul_eq_mul] using
    carlemanLiftedApproximant_hasDerivAt_rangeRestrict (vectorField b c)
      (fun _ => a) N t (X () ^ k)

private lemma coordinate_initial (a b c : ℝ) (N k : ℕ) (hk : k ≤ N) :
    coordinate a b c N k 0 = a ^ k := by
  simp [coordinate, carlemanLiftedApproximant_initial_rangeRestrict, truncTotal_X_pow, hk]

private lemma coordinate_top (a b c : ℝ) (N : ℕ) (t : ℝ) :
    coordinate a b c N (N + 1) t = 0 := by
  rw [coordinate, truncTotal_rangeRestrict_eq_zero_of_isHomogeneous (N + 1)
    (isHomogeneous_X_pow (R := ℝ) () (N + 1)) le_rfl, map_zero]

private def rescaled (a b c : ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (k * b * t) * coordinate a b c N k t

private lemma rescaled_hasDerivAt (a b c : ℝ) (N k : ℕ) (hk : k ≤ N) (t : ℝ) :
    HasDerivAt (rescaled a b c N k)
      ((k : ℝ) * rescaled a b c N (k + 1) t * (c * Real.exp (-b * t))) t := by
  apply ((exp_mul_hasDerivAt (k * b) t).mul (coordinate_hasDerivAt a b c N k hk t)).congr_deriv
  have h : Real.exp (((k + 1 : ℕ) : ℝ) * b * t) * Real.exp (-b * t) =
      Real.exp (k * b * t) := by
    rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  simp only [rescaled]
  linear_combination -k * c * coordinate a b c N (k + 1) t * h

private lemma rescaled_eq (a b c : ℝ) (hb : b ≠ 0) (N k : ℕ) (hk : k ≤ N + 1) :
    rescaled a b c N k = coordinate a 0 1 N k ∘ scaledTime b c := by
  induction hk using Nat.decreasingInduction with
  | self =>
    funext t
    simp only [rescaled, Function.comp_apply, coordinate_top, mul_zero]
  | of_succ k hk ih =>
    have hk' : k ≤ N := Nat.le_of_lt_succ hk
    have h₁ := rescaled_hasDerivAt a b c N k hk'
    have h₂ (t : ℝ) := (coordinate_hasDerivAt a 0 1 N k hk' (scaledTime b c t)).comp t
      (scaledTime_hasDerivAt b c hb t)
    apply eq_of_fderiv_eq (fun t => (h₁ t).differentiableAt)
      (fun t => (h₂ t).differentiableAt) _ 0
    · simp [rescaled, scaledTime_zero, coordinate_initial a _ _ N k hk']
    · intro t
      rw [(h₁ t).hasFDerivAt.fderiv, (h₂ t).hasFDerivAt.fderiv, ih]
      simp only [Function.comp_apply, one_mul, zero_mul, sub_zero]

/-- Every retained monomial is a scaled coordinate of the undamped truncation. -/
lemma carlemanLiftedApproximant_pow_eq (a b c : ℝ) (hb : b ≠ 0) (N k : ℕ)
    (hk : k ≤ N + 1) (t : ℝ) :
    carlemanLiftedApproximant (vectorField b c) (fun _ => a) N t
        ((truncTotal Unit ℝ (N + 1)).rangeRestrict (X () ^ k)) =
      Real.exp (-(k * b * t)) * carlemanLiftedApproximant ScalarQuadratic.vectorField
        (fun _ => a) N (scaledTime b c t)
        ((truncTotal Unit ℝ (N + 1)).rangeRestrict (X () ^ k)) := by
  have h := congrFun (rescaled_eq a b c hb N k hk) t
  have hF : vectorField 0 1 = ScalarQuadratic.vectorField := by
    funext i
    simp [vectorField, ScalarQuadratic.vectorField]
  simp only [rescaled, coordinate, Function.comp_apply, hF] at h
  rw [← h, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- The recovered state is an exponential times a finite geometric sum. -/
lemma carlemanApproximant_eq_sum (a b c : ℝ) (hb : b ≠ 0) (N : ℕ) (t : ℝ) :
    carlemanApproximant (vectorField b c) (fun _ => a) N t () =
      Real.exp (-b * t) * (a * ∑ j ∈ Finset.range N, (a * scaledTime b c t) ^ j) := by
  rw [← ScalarQuadratic.carlemanApproximant_eq_sum]
  simpa only [carlemanApproximant, pow_one, Nat.cast_one, one_mul, neg_mul] using
    carlemanLiftedApproximant_pow_eq a b c hb N 1 (by lia) t

/-- Signed error, valid even when the geometric series does not converge. -/
lemma solution_sub_carlemanApproximant (a b c : ℝ) (hb : b ≠ 0) (N : ℕ) (t : ℝ)
    (ht : 1 - a * scaledTime b c t ≠ 0) :
    solution a b c t - carlemanApproximant (vectorField b c) (fun _ => a) N t () =
      solution a b c t * (a * scaledTime b c t) ^ N := by
  rw [solution, carlemanApproximant_eq_sum a b c hb, ← ScalarQuadratic.carlemanApproximant_eq_sum,
    ← mul_sub, ScalarQuadratic.solution_sub_carlemanApproximant _ _ _ ht,
    ScalarQuadratic.solution]
  ring

private lemma exp_neg_mul_le_one {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    Real.exp (-b * t) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) ht)

/-- For forward times the denominator stays positive even at the equilibrium `a c = b`. -/
lemma exp_le_one_sub_mul_scaledTime (a b c : ℝ) (hb : 0 < b) (h : a * c ≤ b)
    (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-b * t) ≤ 1 - a * scaledTime b c t := by
  rw [le_sub_comm, scaledTime, ← mul_assoc, ← mul_div_assoc]
  exact mul_le_of_le_one_left (sub_nonneg.mpr (exp_neg_mul_le_one hb ht))
    ((div_le_one hb).mpr h)

/-- The magnitude does not increase beyond the initial value on the forward half-line. -/
lemma abs_solution_le (a b c : ℝ) (hb : 0 < b) (h : a * c ≤ b) (t : ℝ) (ht : 0 ≤ t) :
    |solution a b c t| ≤ |a| := by
  have hd := exp_le_one_sub_mul_scaledTime a b c hb h t ht
  have hp := (Real.exp_pos _).trans_le hd
  rw [solution, ScalarQuadratic.solution, ← mul_div_assoc, abs_div, abs_of_pos hp, abs_mul,
    abs_of_pos (Real.exp_pos _), div_le_iff₀ hp, mul_comm]
  exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)

/-- The scalar data alone certify the initial value problem for all forward times. -/
lemma solution_hasDerivAt_of_nonneg (a b c : ℝ) (hb : 0 < b) (h : a * c ≤ b)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (solution a b c) (c * solution a b c t ^ 2 - b * solution a b c t) t := by
  have hd := exp_le_one_sub_mul_scaledTime a b c hb h t ht
  exact solution_hasDerivAt a b c hb.ne' t ((Real.exp_pos _).trans_le hd).ne'

private lemma abs_mul_scaledTime (a b c : ℝ) (hb : 0 < b) (t : ℝ) (ht : 0 ≤ t) :
    |a * scaledTime b c t| = |a * c| / b * (1 - Real.exp (-b * t)) := by
  rw [scaledTime, ← mul_assoc, ← mul_div_assoc, abs_mul, abs_div, abs_of_pos hb,
    abs_of_nonneg (sub_nonneg.mpr (exp_neg_mul_le_one hb ht))]

/-- The order-`N` error is geometrically small uniformly on `[0, ∞)`. -/
lemma abs_solution_sub_carlemanApproximant_le (a b c : ℝ) (h : |a * c| < b)
    (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    |solution a b c t - carlemanApproximant (vectorField b c) (fun _ => a) N t ()| ≤
      |a| * (|a * c| / b) ^ N := by
  have hb := (abs_nonneg _).trans_lt h
  have hac := (le_abs_self _).trans h.le
  have hd := exp_le_one_sub_mul_scaledTime a b c hb hac t ht
  rw [solution_sub_carlemanApproximant a b c hb.ne' N t ((Real.exp_pos _).trans_le hd).ne',
    abs_mul, abs_pow]
  refine mul_le_mul (abs_solution_le a b c hb hac t ht)
    (pow_le_pow_left₀ (abs_nonneg _) ?_ N) (by positivity) (abs_nonneg _)
  rw [abs_mul_scaledTime a b c hb t ht]
  exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hb.le)
    (sub_le_self _ (Real.exp_nonneg _))

/-- A sufficient integer truncation order for any positive absolute tolerance.
Order one covers the degenerate cases `a = 0` and `c = 0`. -/
lemma abs_solution_sub_carlemanApproximant_le_of_order (a b c : ℝ) (h : |a * c| < b)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ)
    (hN : max 1 ⌈Real.log (ε / |a|) / Real.log (|a * c| / b)⌉₊ ≤ N)
    (t : ℝ) (ht : 0 ≤ t) :
    |solution a b c t - carlemanApproximant (vectorField b c) (fun _ => a) N t ()| ≤ ε := by
  apply (abs_solution_sub_carlemanApproximant_le a b c h N t ht).trans
  obtain ⟨hpos, hlog⟩ := max_le_iff.mp hN
  rcases (abs_nonneg (a * c)).eq_or_lt with hz | hp
  · rw [← hz, zero_div, zero_pow (by lia : N ≠ 0), mul_zero]
    exact hε.le
  have ha : 0 < |a| := abs_pos.mpr (left_ne_zero_of_mul (abs_pos.mp hp))
  have hb := hp.trans h
  have hr := div_pos hp hb
  rw [mul_comm, ← le_div_iff₀ ha, Real.pow_le_iff_le_log hr (div_pos hε ha)]
  exact (div_le_iff_of_neg (Real.log_neg hr ((div_lt_one hb).mpr h))).mp
    (Nat.ceil_le.mp hlog)

/-- Convergence is uniform in all forward times, with no finite time cutoff. -/
lemma tendstoUniformlyOn_carlemanApproximant (a b c : ℝ) (h : |a * c| < b) :
    TendstoUniformlyOn (fun N t => carlemanApproximant (vectorField b c) (fun _ => a) N t ())
      (solution a b c) atTop (Set.Ici 0) := by
  have hb := (abs_nonneg _).trans_lt h
  have hlim : Tendsto (fun N : ℕ => |a| * (|a * c| / b) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (abs_nonneg _) hb.le) ((div_lt_one hb).mpr h)).const_mul |a|
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with N hN t ht
  rw [Real.dist_eq]
  exact (abs_solution_sub_carlemanApproximant_le a b c h N t ht).trans_lt hN

/-- The finite-time geometric ratio gives the exact pointwise convergence criterion. -/
lemma tendsto_carlemanApproximant_iff (a b c : ℝ) (hb : b ≠ 0) (t : ℝ)
    (ht : 1 - a * scaledTime b c t ≠ 0) :
    Tendsto (fun N => carlemanApproximant (vectorField b c) (fun _ => a) N t ()) atTop
      (𝓝 (solution a b c t)) ↔ |a * scaledTime b c t| < 1 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · simp [ha]
    have hs : solution a b c t ≠ 0 :=
      mul_ne_zero (Real.exp_pos _).ne' (div_ne_zero ha ht)
    apply tendsto_pow_atTop_nhds_zero_iff.mp
    have hl := ((tendsto_const_nhds (x := solution a b c t)).sub h).div_const (solution a b c t)
    simpa only [solution_sub_carlemanApproximant a b c hb _ t ht, mul_div_cancel_left₀ _ hs,
      sub_self, zero_div] using hl
  · intro h
    have hl := (tendsto_pow_atTop_nhds_zero_iff.mpr h).const_mul (solution a b c t)
    have hsub := (tendsto_const_nhds (x := solution a b c t)).sub hl
    simpa only [← solution_sub_carlemanApproximant a b c hb _ t ht, sub_sub_cancel,
      mul_zero, sub_zero] using hsub

private lemma one_sub_mul_pow_le (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (N : ℕ) :
    (1 - x) * x ^ N ≤ 1 / (N + 1) := by
  have hsum : (N + 1 : ℝ) * x ^ N ≤ ∑ j ∈ Finset.range (N + 1), x ^ j := by
    calc
      _ = ∑ _j ∈ Finset.range (N + 1), x ^ N := by simp
      _ ≤ _ := Finset.sum_le_sum fun j hj =>
        pow_le_pow_of_le_one hx hx' (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ((N + 1 : ℝ) * x ^ N) * (1 - x) := by ring
    _ ≤ (∑ j ∈ Finset.range (N + 1), x ^ j) * (1 - x) :=
      mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hx')
    _ ≤ 1 := by rw [geom_sum_mul_neg]; exact sub_le_self _ (pow_nonneg hx _)

/-- For nonpositive `a c` the decay of the solution gives an extra factor `1 / (N + 1)`.
In particular this proves algebraic uniform convergence even at `a c = -b`. -/
lemma abs_solution_sub_carlemanApproximant_le_of_mul_nonpos (a b c : ℝ)
    (hb : 0 < b) (h : a * c ≤ 0) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    |solution a b c t - carlemanApproximant (vectorField b c) (fun _ => a) N t ()| ≤
      |a| * (|a * c| / b) ^ N / (N + 1) := by
  have hq := sub_nonneg.mpr (exp_neg_mul_le_one hb ht)
  have hd : 1 ≤ 1 - a * scaledTime b c t := by
    rw [le_sub_comm, sub_self, scaledTime, ← mul_assoc, ← mul_div_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h hb.le) hq
  have hs : |solution a b c t| ≤ |a| * Real.exp (-b * t) := by
    rw [solution, ScalarQuadratic.solution, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_pos (lt_of_lt_of_le zero_lt_one hd), mul_comm]
    exact mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hd) (Real.exp_nonneg _)
  have hp := one_sub_mul_pow_le _ hq (sub_le_self _ (Real.exp_nonneg _)) N
  rw [sub_sub_cancel] at hp
  rw [solution_sub_carlemanApproximant a b c hb.ne' N t (lt_of_lt_of_le zero_lt_one hd).ne',
    abs_mul, abs_pow, abs_mul_scaledTime a b c hb t ht, mul_pow]
  calc
    _ ≤ |a| * Real.exp (-b * t) * ((|a * c| / b) ^ N * (1 - Real.exp (-b * t)) ^ N) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = |a| * (|a * c| / b) ^ N * (Real.exp (-b * t) * (1 - Real.exp (-b * t)) ^ N) := by ring
    _ ≤ _ := by
      rw [← mul_one_div _ (N + 1 : ℝ)]
      exact mul_le_mul_of_nonneg_left hp (by positivity)

private lemma tendsto_mul_scaledTime (a b c : ℝ) (hb : 0 < b) :
    Tendsto (fun t => a * scaledTime b c t) atTop (𝓝 (a * c / b)) := by
  have he : Tendsto (fun t => Real.exp (-b * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
  simpa only [scaledTime, sub_zero, mul_one, mul_div_assoc] using
    (((tendsto_const_nhds (x := (1 : ℝ))).sub he).const_mul (c / b)).const_mul a

private lemma not_tendstoUniformlyOn_of_eq (a b c : ℝ) (hb : 0 < b) (h : a * c = b) :
    ¬ TendstoUniformlyOn (fun N t => carlemanApproximant (vectorField b c) (fun _ => a) N t ())
      (solution a b c) atTop (Set.Ici 0) := by
  have ha := abs_pos.mpr (left_ne_zero_of_mul (h.trans_ne hb.ne'))
  have hlim := (tendsto_mul_scaledTime a b c hb).abs
  rw [h, div_self hb.ne', abs_one] at hlim
  intro hu
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos ha)).exists
  have hbound : |a| * 1 ^ N ≤ |a| / 2 := by
    refine le_of_tendsto ((hlim.pow N).const_mul |a|) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hd : 1 - a * scaledTime b c t = Real.exp (-b * t) := by
      rw [scaledTime, ← mul_assoc, ← mul_div_assoc, h, div_self hb.ne', one_mul, sub_sub_cancel]
    have hs : solution a b c t = a := by
      rw [solution, ScalarQuadratic.solution, hd, mul_div_cancel₀ _ (Real.exp_pos _).ne']
    have hdist := hN t ht
    rw [Real.dist_eq, solution_sub_carlemanApproximant a b c hb.ne' N t
      (hd.trans_ne (Real.exp_pos _).ne'), hs, abs_mul, abs_pow] at hdist
    exact hdist.le
  rw [one_pow, mul_one] at hbound
  exact (half_lt_self ha).not_ge hbound

/-- Sharp classification on the forward half-line in the regime without a positive pole.
At `a c = -b` the negative-feedback estimate applies. At `a c = b` the solution is
constant and each fixed-order approximation tends to zero as time grows. -/
lemma tendstoUniformlyOn_carlemanApproximant_iff (a b c : ℝ) (hb : 0 < b) (h : a * c ≤ b) :
    TendstoUniformlyOn (fun N t => carlemanApproximant (vectorField b c) (fun _ => a) N t ())
      (solution a b c) atTop (Set.Ici 0) ↔ -b ≤ a * c ∧ a * c < b := by
  constructor
  · intro hu
    have hlim : |a * c / b| ≤ 1 := by
      refine le_of_tendsto (tendsto_mul_scaledTime a b c hb).abs ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hd := exp_le_one_sub_mul_scaledTime a b c hb h t ht
      exact ((tendsto_carlemanApproximant_iff a b c hb.ne' t
        ((Real.exp_pos _).trans_le hd).ne').mp (hu.tendsto_at ht)).le
    rw [abs_div, abs_of_pos hb, div_le_one hb] at hlim
    exact ⟨(abs_le.mp hlim).1, h.lt_of_ne fun heq => not_tendstoUniformlyOn_of_eq a b c hb heq hu⟩
  · rintro ⟨hl, hr⟩
    rcases hl.eq_or_lt with heq | hlt
    · have hlim : Tendsto (fun N : ℕ => |a| / (N + 1)) atTop (𝓝 0) := by
        simpa only [mul_one_div, mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |a|
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [hlim.eventually (gt_mem_nhds hε)] with N hN t ht
      have hbound := abs_solution_sub_carlemanApproximant_le_of_mul_nonpos a b c hb
        (heq.symm.le.trans (neg_nonpos.mpr hb.le)) N t ht
      rw [← heq, abs_neg, abs_of_pos hb, div_self hb.ne', one_pow, mul_one] at hbound
      rw [Real.dist_eq]
      exact hbound.trans_lt hN
    · exact tendstoUniformlyOn_carlemanApproximant a b c (abs_lt.mpr ⟨hlt, hr⟩)

end Carleman.DampedQuadratic
