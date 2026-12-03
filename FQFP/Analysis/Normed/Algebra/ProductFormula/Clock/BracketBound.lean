/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Clock.Bracket

/-!
# Degree-wise bounds for the physical rows of a clock logarithm

The disk supremum is taken separately for every row, before summation. The
constant depends only on the number of stages, even for an infinite letter type.
-/

@[expose] public noncomputable section

namespace TrotterError.ClockBracketTerm

open FQFP Real

variable {ι : Type*}

private theorem length_weightedRows (b : ι → ℚ) (n : ℕ) (p : List ι × ℚ) :
    (weightedRows b n p).length ≤ 2 ^ p.1.length := by
  obtain ⟨w, a⟩ := p
  match w with
  | [] | [_] => simp [weightedRows]
  | i :: j :: w =>
    simp only [weightedRows, List.length_map, length_rows, List.length_cons, pow_succ]
    lia

/-- An exponential bound for the complete list of physical rows. -/
theorem length_logRows_le (b : ι → ℚ) (l : List ι) (n : ℕ) :
    (logRows b l n).length ≤ (2 ^ l.length * 4) ^ n := by
  let t := CoeffWordTable.logarithmTerms l n
  have hh : ((t.map (weightedRows b n)).map List.length).sum ≤ t.length * 2 ^ n := by
    refine (List.sum_le_length_nsmul _ (2 ^ n) ?_).trans_eq (by simp)
    intro k hk
    simp only [List.mem_map] at hk
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hk
    rw [← (CoeffWordTable.logarithmTerms_row l n hp).1]
    exact length_weightedRows b _ p
  calc
    _ = ((t.map (weightedRows b n)).map List.length).sum := by
      simp [logRows, t, List.length_flatMap, Function.comp_def]
    _ ≤ t.length * 2 ^ n := hh
    _ ≤ (2 ^ l.length * 2) ^ n * 2 ^ n :=
      Nat.mul_le_mul_right _ (CoeffWordTable.length_logarithmTerms_le l n)
    _ = _ := by rw [← mul_pow]; congr 1; ring

/-- The rational weight of each physical row is at most one in absolute value. -/
theorem logRows_weight_le (b : ι → ℚ) (hb : ∀ i, |b i| ≤ 1) (l : List ι)
    (n : ℕ) (hn : 0 < n) {p : ClockBracketTerm ι} (hp : p ∈ logRows b l n) :
    |p.weight| ≤ 1 := by
  obtain ⟨⟨w, a⟩, hw, hp⟩ := List.mem_flatMap.mp hp
  have ha := (CoeffWordTable.logarithmTerms_row l n hw).2
  match w with
  | [] | [_] => simp [weightedRows] at hp
  | i :: j :: w =>
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    have hc : |a / (n : ℚ)| ≤ 1 := by
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℚ) ≤ n), div_le_one (by positivity)]
      exact ha.trans (by exact_mod_cast hn)
    simpa only [abs_mul, one_mul] using
      mul_le_mul hc (rows_weight_le b hb i j w ht) (abs_nonneg _) zero_le_one

/-- Supremum of the absolute scalar coefficient over the closed comparison disk. -/
def diskNorm (p : ClockBracketTerm ι) (s : ℝ) : ℝ :=
  sSup {v | ∃ u : ℂ, ‖u - s‖ ≤ 1 / 8 ∧ v = |(p.weight : ℝ)| * ‖p.factor.eval u‖}

private theorem diskNorm_le (b : ι → ℚ) (hb : ∀ i, |b i| ≤ 1) (l : List ι) (n : ℕ)
    (hn : 0 < n) {p : ClockBracketTerm ι} (hp : p ∈ logRows b l n) (s : ℝ) :
    diskNorm p s ≤ (8 * exp 1) ^ n * exp 1 * (n - p.word.length).factorial * sweepWeight s := by
  have hd := logRows_degrees b l n hp
  have hw : |(p.weight : ℝ)| ≤ 1 := by exact_mod_cast logRows_weight_le b hb l n hn hp
  apply csSup_le
  · exact ⟨_, s, by simp, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  refine ((mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans_eq (one_mul _)).trans ?_
  refine (p.factor.norm_eval_le s hu).trans ?_
  have hG : 4 * exp (1 / 4) ≤ 8 * exp 1 := by
    gcongr <;> norm_num
  have he : p.factor.derivatives = n - p.word.length := by lia
  have hsum : p.factor.degree + p.factor.derivatives = n := by lia
  have hμ : 0 ≤ sweepWeight s := (exp_pos _).le
  grw [hG]
  rw [← pow_add, hsum, he]

/-- Sum of disk suprema of all rows of a fixed physical degree. The factorial
counts only the clock derivatives. This bound holds before collecting equal words. -/
theorem sum_diskNorm_logRows_le (b : ι → ℚ) (hb : ∀ i, |b i| ≤ 1) (l : List ι)
    (n d : ℕ) (hn : 0 < n) (s : ℝ) :
    (((logRows b l n).filter (fun p ↦ p.word.length = d)).map (diskNorm · s)).sum ≤
      ((2 ^ l.length * 4 : ℝ) * (8 * exp 1) * exp 1) ^ n *
        (n - d).factorial * sweepWeight s := by
  let v := (logRows b l n).filter (fun p ↦ p.word.length = d)
  let B := (8 * exp 1) ^ n * exp 1 * (n - d).factorial * sweepWeight s
  have h : (v.map (diskNorm · s)).sum ≤ (v.length : ℝ) * B := by
    refine (List.sum_le_length_nsmul _ B ?_).trans_eq (by simp)
    intro k hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    obtain ⟨hp, hd⟩ := List.mem_filter.mp hp
    simpa [B, of_decide_eq_true hd] using diskNorm_le b hb l n hn hp s
  have hc : (v.length : ℝ) ≤ (2 ^ l.length * 4 : ℝ) ^ n := by
    exact_mod_cast (List.length_filter_le ..).trans (length_logRows_le b l n)
  have he : exp 1 ≤ exp 1 ^ n := le_self_pow₀ (by simp) (by lia)
  have hB : 0 ≤ B := by dsimp [B, sweepWeight]; positivity
  refine h.trans ((mul_le_mul_of_nonneg_right hc hB).trans ?_)
  dsimp only [B]
  nth_rw 1 [mul_pow ((2 ^ l.length * 4 : ℝ) * (8 * exp 1)) (exp 1)]
  rw [mul_pow (2 ^ l.length * 4 : ℝ) (8 * exp 1)]
  unfold sweepWeight
  calc
    _ ≤ (2 ^ l.length * 4 : ℝ) ^ n * ((8 * exp 1) ^ n * (exp 1 ^ n) *
        (n - d).factorial * exp (-exp s / 4)) := by gcongr
    _ = _ := by ring

end TrotterError.ClockBracketTerm
