/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Clock.BracketBound

/-!
# Collecting equal words on a clock disk

Finite accumulation commutes with evaluation. Summing the suprema of collected
coefficients costs at most the sum of the individual row budgets, including
when several rows have the same physical word.
-/

@[expose] public noncomputable section

namespace TrotterError

open Finset

variable {ι κ E : Type*} [DecidableEq κ]

/-- Accumulate all rows for one key, retaining multiplicities. -/
def collectClockRows [AddCommMonoid E] (l : List ι) (key : ι → κ) (f : ι → E) (w : κ) : E :=
  (l.map (fun p ↦ if key p = w then f p else 0)).sum

private theorem sum_collect [AddCommMonoid E] (l : List ι) (key : ι → κ) (f : ι → E)
    (S : Finset κ) :
    ∑ w ∈ S, collectClockRows l key f w =
      (l.map (fun p ↦ if key p ∈ S then f p else 0)).sum := by
  induction l with
  | nil => simp [collectClockRows]
  | cons p l ih =>
    simp only [collectClockRows, List.map_cons, List.sum_cons, sum_add_distrib] at ih ⊢
    rw [ih]
    simp

/-- All keys in a finite row table, counted once. -/
def clockRowKeys (l : List ι) (key : ι → κ) : Finset κ := (l.map key).toFinset

/-- Collect the scalar coefficients before multiplying by the associated physical word. -/
theorem sum_collected_smul [AddCommGroup E] [Module ℂ E] (l : List ι) (key : ι → κ)
    (f : ι → ℂ) (v : κ → E) :
    ∑ w ∈ clockRowKeys l key, collectClockRows l key f w • v w =
      (l.map (fun p ↦ f p • v (key p))).sum := by
  have he (w : κ) : collectClockRows l key f w • v w =
      collectClockRows l key (fun p ↦ f p • v (key p)) w := by
    induction l with
    | nil => simp [collectClockRows]
    | cons p l ih =>
      by_cases hw : key p = w
      · simpa [collectClockRows, hw, add_smul] using congrArg (f p • v w + ·) ih
      · simpa [collectClockRows, hw] using ih
  simp_rw [he]
  rw [sum_collect]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact ite_eq_left (List.mem_toFinset.mpr (List.mem_map_of_mem hp))

/-- Disk supremum used in the coefficient row bound of a comparison cell. -/
def clockDiskSup (f : ℂ → ℂ) (s : ℝ) : ℝ :=
  sSup {v | ∃ u : ℂ, ‖u - s‖ ≤ 1 / 8 ∧ v = ‖f u‖}

/-- Adding coefficients for equal keys preserves the bound on the sum of disk suprema. -/
theorem sum_clockDiskSup_collect_le (l : List ι) (key : ι → κ) (f : ι → ℂ → ℂ)
    (B : ι → ℝ) (s : ℝ) (S : Finset κ)
    (hb : ∀ p ∈ l, ∀ u : ℂ, ‖u - s‖ ≤ 1 / 8 → ‖f p u‖ ≤ B p) :
    ∑ w ∈ S, clockDiskSup (fun u ↦ collectClockRows l key (fun p ↦ f p u) w) s ≤
      (l.map (fun p ↦ if key p ∈ S then B p else 0)).sum := by
  rw [← sum_collect]
  apply sum_le_sum
  intro w _
  apply csSup_le
  · exact ⟨_, s, by simp, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  induction l with
  | nil => simp [collectClockRows]
  | cons p l ih =>
    have ht := ih (fun a ha ↦ hb a (List.mem_cons_of_mem _ ha))
    have hp := hb p List.mem_cons_self u hu
    by_cases hw : key p = w
    · simpa only [collectClockRows, List.map_cons, List.sum_cons, hw, ite_true] using
        (norm_add_le (f p u) (collectClockRows l key (fun a ↦ f a u) w)).trans (add_le_add hp ht)
    · simpa [collectClockRows, hw] using ht

namespace ClockBracketTerm

/-- Each row budget dominates its scalar norm everywhere on the closed disk. -/
theorem le_diskNorm (p : ClockBracketTerm ι) (s : ℝ) (u : ℂ) (hu : ‖u - s‖ ≤ 1 / 8) :
    |(p.weight : ℝ)| * ‖p.factor.eval u‖ ≤ diskNorm p s := by
  unfold diskNorm
  apply le_csSup
  · refine ⟨|(p.weight : ℝ)| * ((4 * Real.exp (1 / 4)) ^ p.factor.degree *
        (8 * Real.exp 1) ^ p.factor.derivatives * Real.exp 1 * p.factor.derivatives.factorial *
        sweepWeight s), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact mul_le_mul_of_nonneg_left (p.factor.norm_eval_le s hz) (abs_nonneg _)
  · exact ⟨u, hu, rfl⟩

end ClockBracketTerm

end TrotterError

