/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Scalar bounds for the low-energy defect series
-/

@[expose] public noncomputable section

open Finset Real

namespace TrotterError

/-- Three contributions to a truncated low-energy step. The energy gap appears only in
the leakage sum, which has one factor for each local bracket layer. -/
def lowEnergyTaylorBound (p m : ℕ) (rate : ℕ → ℝ) (u W gap F : ℝ) : ℝ :=
  u ^ (m + 1) * (rate m * W) +
    (∑ q ∈ Ico p m, u ^ (q + 1) / (q + 1) *
      (rate q * (W * Real.exp (3 * (q + 1) / 4 - gap)))) +
    ∑ q ∈ Ico p m, u ^ (q + 1) / (q + 1) * (rate q * F)

private lemma lowEnergyTaylorBound_le {p m : ℕ} (a : ℕ → ℝ) (ha : ∀ q, 0 ≤ a q)
    {c k g u N F : ℝ} (hc : 0 ≤ c) (hk : 0 < k) (hg : 0 ≤ g) (hu : 0 ≤ u)
    (hN : 0 ≤ N) (hF : 0 ≤ F) (gap : ℝ) :
    let x := 2 * c * k * g * u
    lowEnergyTaylorBound p m (fun q ↦ 2 * c * (2 * c * k * g) ^ q * a q) u (N * g) gap F ≤
      N / k * (x ^ (m + 1) * a m) +
      (N / k * exp (-gap)) * ∑ q ∈ Ico p m, (exp (3 / 4) * x) ^ (q + 1) * a q +
      2 * c / (p + 1) * F * u * ∑ q ∈ Ico p m, x ^ q * a q := by
  intro x
  have hbase (q : ℕ) : u ^ (q + 1) * (2 * c * (2 * c * k * g) ^ q * a q * (N * g)) =
      N / k * (x ^ (q + 1) * a q) := by
    dsimp [x]
    rw [pow_succ, pow_succ (2 * c * k * g * u), mul_pow]
    field_simp
    ring
  unfold lowEnergyTaylorBound
  rw [hbase, mul_sum, mul_sum]
  apply add_le_add (add_le_add le_rfl (sum_le_sum ?_)) (sum_le_sum ?_)
  · intro q _
    have hex : exp (3 * ((q : ℝ) + 1) / 4 - gap) = exp (3 / 4) ^ (q + 1) * exp (-gap) := by
      rw [← exp_natCast_mul, ← exp_add, Nat.cast_succ]
      congr 1
      ring
    rw [hex, mul_pow]
    calc
      _ ≤ u ^ (q + 1) * (2 * c * (2 * c * k * g) ^ q * a q *
          (N * g * (exp (3 / 4) ^ (q + 1) * exp (-gap)))) := by
        have h := ha q
        exact mul_le_mul_of_nonneg_right (div_le_self (by positivity)
          (le_add_of_nonneg_left (Nat.cast_nonneg q))) (by positivity)
      _ = _ := by linear_combination (exp (3 / 4) ^ (q + 1) * exp (-gap)) * hbase q
  · intro q hq
    have hqp : (p : ℝ) + 1 ≤ q + 1 := by exact_mod_cast Nat.succ_le_succ (mem_Ico.mp hq).1
    calc
      _ ≤ u ^ (q + 1) / (p + 1) * (2 * c * (2 * c * k * g) ^ q * a q * F) := by
        have h := ha q
        gcongr
      _ = _ := by
        dsimp [x]
        rw [pow_succ, mul_pow]
        ring

/-- A finite geometric tail, preserving the actual step size to the leading power. -/
private lemma tail_le {x r : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) (hr : r < 1) (p m : ℕ) :
    ∑ q ∈ Ico p m, x ^ q ≤ x ^ p / (1 - r) :=
  (geom_sum_Ico_le_of_lt_one hx (hxr.trans_lt hr)).trans
    (div_le_div_of_nonneg_left (pow_nonneg hx _) (sub_pos.mpr hr) (sub_le_sub_left hxr _))

private lemma geom_sum_Ico_le_one_div {x : ℝ} (hx : 0 ≤ x) (h : x < 1) (p m : ℕ) :
    ∑ q ∈ Ico p m, x ^ q ≤ 1 / (1 - x) :=
  (geom_sum_Ico_le_of_lt_one hx h).trans
    (div_le_div_of_nonneg_right (pow_le_one₀ hx h.le) (sub_nonneg.mpr h.le))

/-- The gap used for bounded group count. -/
def fixedGroupCutoff (E k g N δ : ℝ) : ℝ :=
  E + 4 * k * g * log (1 + 2 * N / (k * δ * (1 - exp (-(1 / 4)))))

/-- A truncation degree large enough for both word counts. -/
def lowEnergyTruncation (p : ℕ) (k N δ : ℝ) : ℕ :=
  max (p + 1) ⌈log (2 * N / (k * δ)) + 1⌉₊

/-- The truncated series includes the term of order `p`. -/
theorem lt_lowEnergyTruncation (p : ℕ) (k N δ : ℝ) : p < lowEnergyTruncation p k N δ :=
  Nat.lt_of_succ_le (le_max_left ..)

private lemma truncation_budget {k N δ : ℝ} (hk : 0 < k) (hN : 0 < N) (hδ : 0 < δ) (p : ℕ) :
    N / k * exp (1 - lowEnergyTruncation p k N δ) ≤ δ / 2 := by
  let m := lowEnergyTruncation p k N δ
  have hm : log (2 * N / (k * δ)) + 1 ≤ m := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right (p + 1) ⌈log (2 * N / (k * δ)) + 1⌉₊))
  have he : exp (1 - m) ≤ exp (-log (2 * N / (k * δ))) := exp_le_exp.mpr (by linarith)
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ N / k)).trans_eq
  rw [exp_neg, exp_log (by positivity)]
  field_simp

theorem le_fixedGroupCutoff {E k g N δ : ℝ} (hk : 0 < k) (hg : 0 ≤ g)
    (hN : 0 ≤ N) (hδ : 0 < δ) : E ≤ fixedGroupCutoff E k g N δ := by
  have hρ : exp (-(1 / 4)) < 1 := exp_lt_one_iff.mpr (by norm_num)
  apply le_add_of_nonneg_right
  apply mul_nonneg (by positivity) (log_nonneg _)
  exact le_add_of_nonneg_right (div_nonneg (by positivity)
    (mul_nonneg (mul_nonneg hk.le hδ.le) (sub_nonneg.mpr hρ.le)))

/-- Fixed-count scalar estimate with an explicit truncation and cutoff. -/
theorem lowEnergyTaylorBound_fixed {p : ℕ} {c k g u N E δ : ℝ} (hc : 0 ≤ c)
    (hk : 0 < k) (hg : 0 < g) (hu : 0 ≤ u) (hN : 0 < N) (hE : 0 ≤ E) (hδ : 0 < δ)
    (hstep : 2 * c * k * g * u ≤ exp (-1)) :
    let m := lowEnergyTruncation p k N δ
    let F := fixedGroupCutoff E k g N δ
    lowEnergyTaylorBound p m (fun q ↦ 2 * c * (2 * c * k * g) ^ q) u (N * g)
        ((F - E) / (4 * k * g)) F ≤
      2 * c / ((p + 1) * (1 - exp (-1))) * (2 * c * k * g * u) ^ p * F * u + δ := by
  intro m F
  let x := 2 * c * k * g * u
  let ρ := exp (-(1 / 4))
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hρ : ρ < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hr : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hF := hE.trans (le_fixedGroupCutoff hk hg.le hN.le hδ)
  have hb := lowEnergyTaylorBound_le (p := p) (m := m) (fun _ ↦ 1) (by simp) hc hk hg.le hu
    hN.le hF ((F - E) / (4 * k * g))
  simp only [mul_one] at hb
  apply hb.trans
  have htail : N / k * (x ^ (m + 1)) ≤ δ / 2 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hstep _) (by positivity)).trans
    rw [← exp_natCast_mul]
    apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)).trans
      (truncation_budget hk hN hδ p)
    push_cast
    dsimp [m]
    linarith
  have hz : exp (3 / 4) * x ≤ ρ := by
    apply (mul_le_mul_of_nonneg_left hstep (exp_nonneg _)).trans_eq
    rw [← exp_add]
    norm_num [ρ]
  have hs : ∑ q ∈ Ico p m, (exp (3 / 4) * x) ^ (q + 1) ≤ 1 / (1 - ρ) := by
    apply (sum_le_sum fun q _ ↦ (pow_le_pow_left₀ (mul_nonneg (exp_nonneg _) hx) hz _).trans
      (pow_le_pow_of_le_one (exp_nonneg _) hρ.le (Nat.le_succ q))).trans
    exact geom_sum_Ico_le_one_div (exp_nonneg _) hρ p m
  let z := 2 * N / (k * δ * (1 - ρ))
  have hzpos : 0 < z := div_pos (by positivity) (mul_pos (by positivity) (sub_pos.mpr hρ))
  have hgap : (F - E) / (4 * k * g) = log (1 + z) := by
    change (E + 4 * k * g * log (1 + z) - E) / (4 * k * g) = _
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity)]
  have hleak : N / k * exp (-((F - E) / (4 * k * g))) * (∑ q ∈ Ico p m,
      (exp (3 / 4) * x) ^ (q + 1)) ≤ δ / 2 := by
    apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
    rw [hgap, exp_neg, exp_log (by positivity)]
    have hi := inv_anti₀ hzpos (le_add_of_nonneg_left zero_le_one)
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ N / k))
      (by positivity : 0 ≤ 1 / (1 - ρ))).trans_eq
    dsimp [z]
    field_simp
  have hlow := mul_le_mul_of_nonneg_left (tail_le hx hstep hr p m)
    (show 0 ≤ 2 * c / (p + 1) * F * u by positivity)
  have he : 2 * c / (p + 1) * F * u * (x ^ p / (1 - exp (-1))) =
      2 * c / ((p + 1) * (1 - exp (-1))) * x ^ p * F * u := by rw [div_mul_eq_div_div]; ring
  exact (add_le_add (add_le_add htail hleak) hlow).trans_eq (by rw [he]; ring)

/-- Gap threshold for the estimate uniform in the number of groups. -/
def generalGroupCutoff (E k g N δ : ℝ) : ℝ := E + 4 * k * g * log (exp 2 * N / δ)

theorem le_generalGroupCutoff {E k g N δ : ℝ} (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hN : 1 ≤ N) (hδ : 0 < δ) (hδ' : δ ≤ 1) : E ≤ generalGroupCutoff E k g N δ := by
  apply le_add_of_nonneg_right
  apply mul_nonneg (by positivity) (log_nonneg _)
  rw [le_div_iff₀ hδ, one_mul]
  exact hδ'.trans (one_le_mul_of_one_le_of_one_le (one_le_exp (by norm_num)) hN)

/-- Each factorial factor `i / m` is at most `exp (i / m - 1)`.
Keeping the exponential saving pays for leakage at the paper's cutoff. -/
private lemma factorial_le_exp {m q : ℕ} (hm : 0 < m) (hq : q ≤ m) :
    (q.factorial : ℝ) ≤ (m : ℝ) ^ q * exp ((1 - q) / 2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h (n : ℕ) : (n.factorial : ℝ) ≤ (m : ℝ) ^ n * exp (n * (n + 1) / (2 * m) - n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hc : (n : ℝ) + 1 ≤ m * exp ((n + 1) / m - 1) := by
        have h := mul_le_mul_of_nonneg_left (add_one_le_exp (((n : ℝ) + 1) / m - 1)) hm'.le
        rwa [sub_add_cancel, mul_div_cancel₀ _ hm'.ne'] at h
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      apply (mul_le_mul hc ih (by positivity) (by positivity)).trans_eq
      rw [pow_succ]
      have he : exp (((n : ℝ) + 1) / m - 1) * exp (n * (n + 1) / (2 * m) - n) =
          exp ((n + 1) * (n + 1 + 1) / (2 * m) - (n + 1)) := by
        rw [← exp_add]
        congr 1
        ring
      linear_combination ((m : ℝ) ^ n * m) * he
  apply (h q).trans
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
  have hc : (q : ℝ) ≤ m := by exact_mod_cast hq
  have hh : (q : ℝ) * (q + 1) / (2 * m) ≤ (q + 1) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (q : ℝ) + 1 by positivity)]
  linarith

/-- Scalar low-energy estimate with the unweighted, multiplicity-counted word sum. -/
theorem lowEnergyTaylorBound_general {p : ℕ} {c k g u N E δ : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c)
    (hk : 1 ≤ k) (hg : 0 < g) (hu : 0 ≤ u) (hN : 1 ≤ N) (hE : 0 ≤ E)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (ht : 2 * c * lowEnergyTruncation p k N δ * k * g * u ≤ 1 / 2) :
    let m := lowEnergyTruncation p k N δ
    let F := generalGroupCutoff E k g N δ
    lowEnergyTaylorBound p m (fun q ↦ 2 * c * (2 * c * k * g) ^ q * q.factorial)
        u (N * g) ((F - E) / (4 * k * g)) F ≤
      4 * c / (p + 1) * (2 * c * m * k * g * u) ^ p * F * u + δ := by
  intro m F
  let x := 2 * c * k * g * u
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hm : 2 ≤ m := (Nat.succ_le_succ hp).trans (lt_lowEnergyTruncation ..)
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmx : m * x ≤ 1 / 2 := by dsimp [x, m]; linarith only [ht]
  have hx' : x ≤ 1 / 4 := by nlinarith [mul_le_mul_of_nonneg_right hm' hx]
  have hk' := zero_lt_one.trans_le hk
  have hN' := zero_lt_one.trans_le hN
  have hF : 0 ≤ F := hE.trans (le_generalGroupCutoff hk'.le hg.le hN hδ hδ')
  apply (lowEnergyTaylorBound_le (p := p) (m := m) (fun q ↦ (q.factorial : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) hc hk' hg.le hu hN'.le hF _).trans
  have hex (q : ℕ) (hq : q ≤ m) :
      x ^ q * q.factorial ≤ (m * x) ^ q * exp ((1 - q) / 2) := by
    rw [mul_pow (m : ℝ) x]
    simpa only [mul_left_comm, mul_assoc, mul_comm] using
      mul_le_mul_of_nonneg_left (factorial_le_exp (by lia : 0 < m) hq) (pow_nonneg hx q)
  have htail : N / k * (x ^ (m + 1) * m.factorial) ≤ δ / 2 := by
    apply (mul_le_mul_of_nonneg_left _ (by positivity)).trans (truncation_budget hk' hN' hδ p)
    have hstep := hmx.trans (show (1 / 2 : ℝ) ≤ exp (-(1 / 2)) by
      linarith [one_sub_le_exp_neg (1 / 2)])
    have hpow := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hx) hstep m
    calc
      _ = x * (x ^ m * m.factorial) := by rw [pow_succ', mul_assoc]
      _ ≤ (exp (-(1 / 2)) ^ m) * exp ((1 - m) / 2) := by
        apply (mul_le_of_le_one_left (by positivity) (show x ≤ 1 by linarith)).trans
        exact (hex m le_rfl).trans (mul_le_mul_of_nonneg_right hpow (exp_nonneg _))
      _ ≤ _ := by
        rw [← exp_natCast_mul, ← exp_add, exp_le_exp]
        linarith
  have hr : exp (1 / 4) ≤ 4 / 3 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have hseries : (∑ q ∈ Ico p m, (exp (3 / 4) * x) ^ (q + 1) * q.factorial) ≤ exp 2 / 2 := by
    calc
      _ ≤ ∑ q ∈ Ico p m, (1 / 4 * exp (5 / 4)) * (2 / 3 : ℝ) ^ q := by
        apply sum_le_sum
        intro q hq
        have he : exp (3 / 4) ^ (q + 1) * exp ((1 - q) / 2) =
            exp (5 / 4) * exp (1 / 4) ^ q := by
          rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, ← exp_add, Nat.cast_succ]
          congr 1
          ring
        calc
          _ = (x * exp (3 / 4) ^ (q + 1)) * (x ^ q * q.factorial) := by
            rw [mul_pow, pow_succ x]
            ring
          _ ≤ (x * exp (3 / 4) ^ (q + 1)) * ((m * x) ^ q * exp ((1 - q) / 2)) :=
            mul_le_mul_of_nonneg_left (hex q (mem_Ico.mp hq).2.le) (by positivity)
          _ = (x * exp (5 / 4)) * (exp (1 / 4) * (m * x)) ^ q := by
            rw [mul_pow]
            linear_combination (x * (m * x) ^ q) * he
          _ ≤ _ := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hx' (exp_nonneg _)) _ (by positivity)
              (by positivity)
            apply pow_le_pow_left₀ (by positivity)
            exact (mul_le_mul hr hmx (by positivity) (by norm_num)).trans_eq (by norm_num)
      _ ≤ (1 / 4 * exp (5 / 4)) * (1 / (1 - 2 / 3)) := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact geom_sum_Ico_le_one_div (by norm_num) (by norm_num) p m
      _ ≤ _ := by
        have hh : (3 / 2 : ℝ) ≤ exp (3 / 4) := by linarith [add_one_le_exp (3 / 4)]
        have he := mul_le_mul_of_nonneg_left hh (exp_nonneg (5 / 4))
        rw [← exp_add, show (5 / 4 + 3 / 4 : ℝ) = 2 by norm_num] at he
        linarith
  have hgap : (F - E) / (4 * k * g) = log (exp 2 * N / δ) := by
    dsimp [F, generalGroupCutoff]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity)]
  have hleak : N / k * exp (-((F - E) / (4 * k * g))) * (∑ q ∈ Ico p m,
      (exp (3 / 4) * x) ^ (q + 1) * q.factorial) ≤ δ / 2 := by
    apply (mul_le_mul_of_nonneg_left hseries (by positivity)).trans
    rw [hgap, exp_neg, exp_log (by positivity)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ (δ * N) * exp 2 by positivity)]
  have hlow : ∑ q ∈ Ico p m, x ^ q * q.factorial ≤ (m * x) ^ p / (1 - 1 / 2) := by
    apply (sum_le_sum (g := fun q ↦ (m * x) ^ q) ?_).trans
      (tail_le (by positivity) hmx (by norm_num) p m)
    intro q hq
    rw [mul_pow (m : ℝ) x, mul_comm ((m : ℝ) ^ q)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx q)
    exact_mod_cast q.factorial_le_pow.trans (Nat.pow_le_pow_left (mem_Ico.mp hq).2.le q)
  have hs := mul_le_mul_of_nonneg_left hlow
    (show 0 ≤ 2 * c / (p + 1) * F * u by positivity)
  apply (add_le_add (add_le_add htail hleak) hs).trans_eq
  dsimp [x]
  rw [show (m : ℝ) * (2 * c * k * g * u) = 2 * c * m * k * g * u by ring]
  ring

end TrotterError
