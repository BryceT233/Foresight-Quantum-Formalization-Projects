/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.ODE.TimeOrderedExp

/-!
# Concatenation of time-dependent generators

Each field occupies a unit interval, starting with the rightmost field in the
operator word. Fields that vanish at the endpoints paste continuously.
-/

@[expose] public noncomputable section

namespace TrotterError

open Set NormedSpace MeasureTheory
open scoped RealScalar Topology Interval

variable {ι E : Type*} [Zero E]

/-- The active tile and its local clock for a word arranged in operator-product order. -/
def evolutionTile : List ι → ℝ → Option (ι × ℝ)
  | [], _ => none
  | j :: l, t => if t ≤ l.length then evolutionTile l t else some (j, t - l.length)

/-- Paste a list of unit-interval fields in operator-product order. -/
def concatenateFields (f : ι → ℝ → E) (l : List ι) (t : ℝ) : E :=
  ((evolutionTile l t).map f.uncurry).getD 0

private theorem concatenateFields_cons (f : ι → ℝ → E) (j : ι) (l : List ι) (t : ℝ) :
    concatenateFields f (j :: l) t =
      if t ≤ l.length then concatenateFields f l t else f j (t - l.length) := by
  by_cases h : t ≤ l.length <;> simp [concatenateFields, evolutionTile, h]

/-- Every active tile lies in the list and its clock lies in the unit interval. -/
theorem mem_evolutionTile (l : List ι) {t : ℝ} (ht : t ∈ Icc 0 (l.length : ℝ))
    {j : ι} {s : ℝ} (h : evolutionTile l t = some (j, s)) : j ∈ l ∧ s ∈ Icc 0 1 := by
  induction l with
  | nil => cases h
  | cons k l ih =>
    rw [evolutionTile] at h
    split at h
    · rename_i hle
      obtain ⟨hj, hs⟩ := ih ⟨ht.1, hle⟩ h
      exact ⟨List.mem_cons_of_mem _ hj, hs⟩
    · cases h
      have hh := ht.2
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hh
      exact ⟨List.mem_cons_self, by constructor <;> linarith⟩

private theorem concatenateFields_end (l : List ι) (f : ι → ℝ → E) (h : ∀ j, f j 1 = 0) :
    concatenateFields f l l.length = 0 := by
  cases l with
  | nil => rfl
  | cons j l => simp [concatenateFields_cons, h]

/-- Pasting fields with zero endpoint values preserves joint continuity in extra parameters. -/
theorem continuous_concatenateFields {P : Type*} [TopologicalSpace P] [TopologicalSpace E]
    (l : List ι) (f : ι → P → ℝ → E) (hc : ∀ j, Continuous (f j).uncurry)
    (hzero : ∀ j p, f j p 0 = 0) (hone : ∀ j p, f j p 1 = 0) :
    Continuous (fun x : P × ℝ ↦ concatenateFields (fun j ↦ f j x.1) l x.2) := by
  induction l with
  | nil => exact continuous_const
  | cons j l ih =>
    simp only [concatenateFields_cons]
    apply continuous_if_le continuous_snd continuous_const ih.continuousOn
      ((hc j).comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).continuousOn
    intro x hx
    change concatenateFields _ l x.2 = f j x.1 (x.2 - l.length)
    rw [hx, sub_self, hzero]
    exact concatenateFields_end l _ (fun j ↦ hone j x.1)

section Evolution

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A] [NormOneClass A]

/-- Time ordering depends only on the generator on the interval between its endpoints. -/
theorem timeOrderedExp_congr_interval {F G : ℝ → A} (hF : Continuous F) (hG : Continuous G)
    {a b : ℝ} (h : EqOn F G (uIcc a b)) : timeOrderedExp F a b = timeOrderedExp G a b := by
  have hh := timeOrderedExp_dist_le F G hF hG a b
  have hzero : (∫ t in a..b, ‖F t - G t‖) = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := b) (E := ℝ)]
    exact intervalIntegral.integral_congr fun t ht ↦ by simp [h ht]
  rw [hzero, abs_zero, zero_mul] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

omit [NormOneClass A] in
/-- Change of clock for a continuous generator, including decreasing clocks. -/
theorem timeOrderedExp_reparam (G : ℝ → A) (hG : Continuous G) (f v : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (v t) t) (hv : Continuous v) (a b : ℝ) :
    timeOrderedExp (fun t ↦ v t • G (f t)) a b = timeOrderedExp G (f a) (f b) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  have hB := hv.smul (hG.comp hc)
  let U := fun t ↦ timeOrderedExp G (f a) (f t)
  have hd (t : ℝ) : HasDerivAt U ((v t • G (f t)) * U t) t := by
    simpa [U, smul_mul_assoc, Function.comp_def] using
      (timeOrderedExp_hasDerivAt G hG (f a) (f t)).scomp t (hf t)
  exact congrFun (ode_solution_unique _ hB (timeOrderedExp_hasDerivAt _ hB a) hd a
    (by simp [U, timeOrderedExp_initial])) b

/-- The evolution under the concatenated field is exactly the ordered product. -/
theorem timeOrderedExp_concatenateFields (l : List ι) (f : ι → ℝ → A) (hc : ∀ j, Continuous (f j))
    (h₀ : ∀ j, f j 0 = 0) (h₁ : ∀ j, f j 1 = 0) :
    timeOrderedExp (concatenateFields f l) 0 l.length =
      (l.map fun j ↦ timeOrderedExp (f j) 0 1).prod := by
  have hcont l : Continuous (concatenateFields f l) := by
    have hh := continuous_concatenateFields (P := Unit) l (fun j _ ↦ f j)
      (fun j ↦ (hc j).comp continuous_snd) (fun j _ ↦ h₀ j) (fun j _ ↦ h₁ j)
    exact hh.comp ((continuous_const (y := ())).prodMk continuous_id)
  induction l with
  | nil => simp [timeOrderedExp_initial]
  | cons j l ih =>
    let n : ℝ := l.length
    let B := concatenateFields f (j :: l)
    have hleft : timeOrderedExp B 0 n = timeOrderedExp (concatenateFields f l) 0 n := by
      apply timeOrderedExp_congr_interval (hcont _) (hcont _)
      intro t ht
      rw [uIcc_of_le (Nat.cast_nonneg _)] at ht
      simp [concatenateFields_cons, show t ≤ (l.length : ℝ) from ht.2]
    have hright : timeOrderedExp B n (n + 1) = timeOrderedExp (f j) 0 1 := by
      have hd := timeOrderedExp_reparam (f j) (hc j) (· - n) (fun _ ↦ 1)
        (fun t ↦ (hasDerivAt_id t).sub_const n) continuous_const n (n + 1)
      simp only [one_smul, sub_self, add_sub_cancel_left] at hd
      apply Eq.trans _ hd
      apply timeOrderedExp_congr_interval (hcont _)
        ((hc j).comp (continuous_id.sub continuous_const))
      intro t ht
      rw [uIcc_of_le (by linarith : n ≤ n + 1)] at ht
      rcases ht.1.eq_or_lt with he | hlt
      · rw [← he]
        simp [concatenateFields_cons, n, concatenateFields_end _ _ h₁, h₀]
      · simp [concatenateFields_cons, n, not_le.mpr hlt]
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    change timeOrderedExp B 0 (↑(l.length + 1)) = timeOrderedExp (f j) 0 1 *
      (l.map fun k ↦ timeOrderedExp (f k) 0 1).prod
    rw [Nat.cast_add, Nat.cast_one, timeOrderedExp_mul B (hcont _) 0 n (n + 1), hright,
      hleft, ih]

end Evolution

end TrotterError
