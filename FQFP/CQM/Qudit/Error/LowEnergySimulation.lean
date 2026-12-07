/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Local.LowEnergyStepCount
public import FQFP.CQM.Qudit.Error.LowEnergyStep
public import FQFP.CQM.Qudit.Error.RestrictedEvolution
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Low-energy simulation at a prescribed accuracy
-/

@[expose] public noncomputable section

open Finset NormedSpace TrotterError TrotterError.Interaction

namespace Qudit

variable {S : Qudit} {N Υ Γ : ℕ} {D : LocalAlgebras N (Operator S)}
variable (P : ProductFormulaData Υ Γ) (K : Fin Γ → Interaction D)

/-- Full-time operator error on the input energy window, using `r` equal slices. -/
def lowEnergySimulationError (E t : ℝ) (r : ℕ) : ℝ :=
  ‖(P.eval (groupGenerator K) (t / r) ^ r - exp (t • ∑ j, groupGenerator K j)) *
    Operator.energyProjection (pooled K).total (pooled K).isSymmetric_total E‖

theorem lowEnergySimulationError_le (E t : ℝ) {r : ℕ} (hr : 0 < r) :
    lowEnergySimulationError P K E t r ≤ r * lowEnergyStepError P K E (t / r) :=
  norm_pow_sub_exactEvolution_mul_energyProjection_le _ (star_groupGenerator K) _ _
    (sum_groupGenerator K) (productFormulaEvolution P _ (star_groupGenerator K) (t / r)) E t hr

@[simp] theorem lowEnergySimulationError_zero_time (E : ℝ) (r : ℕ) :
    lowEnergySimulationError P K E 0 r = 0 := by simp [lowEnergySimulationError]

private lemma budget {r : ℕ} (hr : 0 < r) {x b t ε : ℝ}
    (hs : x ≤ b * |t / r| + ε / (2 * r)) (hb : b * |t| ≤ ε / 2) :
    r * x ≤ ε := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  apply (mul_le_mul_of_nonneg_left hs hr'.le).trans
  rw [abs_div, abs_of_pos hr']
  field_simp [hr'.ne'] at hb ⊢
  linarith

/-- Check a proposed fixed-group step count with half the budget assigned to leakage. -/
theorem lowEnergySimulationError_le_fixedGroups {k p r : ℕ} {g E ε t : ℝ} (hk : 0 < k)
    (hg : 0 < g) (hN : 0 < N) (hb : (pooled K).Bounded k g)
    (hpos : ∀ i, ((pooled K).term i).IsPositive) (hne : ∀ i, ((pooled K).support i).Nonempty)
    (hΥ : 1 ≤ Υ) (hc : P.CoeffAbsLeOne) (hp : 1 ≤ p) (ho : P.IsOrderOf p (groupGenerator K))
    (hE : 0 ≤ E) (hε : 0 < ε) (hr : 0 < r)
    (ht : 2 * (Υ * Γ : ℝ) * k * g * |t / r| ≤ Real.exp (-1))
    (henergy : 2 * (Υ * Γ : ℝ) / ((p + 1) * (1 - Real.exp (-1))) *
      (2 * (Υ * Γ : ℝ) * k * g * |t / r|) ^ p * fixedGroupCutoff E k g N (ε / (2 * r)) *
      |t| ≤ ε / 2) : lowEnergySimulationError P K E t r ≤ ε := by
  apply (lowEnergySimulationError_le P K E t hr).trans
  exact budget hr (lowEnergyStepError_le_fixedGroups P K hk hg hN hb hpos hne hΥ hc hp ho hE
    (by positivity) ht) henergy

/-- Check a proposed step count uniformly over the number of groups. -/
theorem lowEnergySimulationError_le_generalGroups {k p r : ℕ} {g E ε t : ℝ} (hk : 0 < k)
    (hg : 0 < g) (hN : 0 < N) (hb : (pooled K).Bounded k g)
    (hpos : ∀ i, ((pooled K).term i).IsPositive) (hne : ∀ i, ((pooled K).support i).Nonempty)
    (hΥ : 1 ≤ Υ) (hc : P.CoeffAbsLeOne) (hp : 1 ≤ p) (ho : P.IsOrderOf p (groupGenerator K))
    (hE : 0 ≤ E) (hε : 0 < ε) (hr : 0 < r)
    (hε' : ε ≤ 1)
    (ht : 2 * (Υ : ℝ) * lowEnergyTruncation p k N (ε / (2 * r)) * k * g * |t / r| ≤ 1 / 2)
    (henergy : 4 * (Υ : ℝ) / (p + 1) *
      (2 * Υ * lowEnergyTruncation p k N (ε / (2 * r)) * k * g * |t / r|) ^ p *
      generalGroupCutoff E k g N (ε / (2 * r)) * |t| ≤ ε / 2) :
    lowEnergySimulationError P K E t r ≤ ε := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  apply (lowEnergySimulationError_le P K E t hr).trans
  exact budget hr (lowEnergyStepError_le_generalGroups P K hk hg hN hb hpos hne hΥ hc hp ho hE
    (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith)) ht) henergy

/-- Accuracy of the explicit positive count. The envelope may be chosen at its minimum
or shared across a system family. In the general branch it is independent of `Γ`. -/
theorem lowEnergySimulationError_simulationSteps (general : Bool) {k p : ℕ} {g E ε t : ℝ}
    (hk : 0 < k)
    (hg : 0 < g) (hN : 0 < N) (hb : (pooled K).Bounded k g)
    (hpos : ∀ i, ((pooled K).term i).IsPositive) (hne : ∀ i, ((pooled K).support i).Nonempty)
    (hΥ : 1 ≤ Υ) (hc : P.CoeffAbsLeOne) (hp : 1 ≤ p) (ho : P.IsOrderOf p (groupGenerator K))
    (hE : 0 ≤ E) (hε : 0 < ε) (hε' : ε ≤ 1)
    {z : ℝ} (hz : stepEnvelope p (if general then Υ else (Υ * Γ : ℝ)) k N
      (g * |t|) (E * |t|) ε ≤ z) :
    let c : ℝ := if general then Υ else (Υ * Γ : ℝ)
    lowEnergySimulationError P K E t
      (simulationSteps general p c k (g * |t|) (E * |t|) ε z) ≤ ε := by
  intro c
  let M := stepMultiplicity general p z
  let F := E + 4 * k * g * stepLog z
  let a := 2 * c * k * (g * |t|) * M
  let b := 8 * c * (E * |t| + 4 * k * (g * |t|) * stepLog z) / ε
  let r := lowEnergyStepCount p a b
  have hr : 0 < r := lowEnergyStepCount_pos ..
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hc' : 0 ≤ c := by dsimp [c]; split <;> positivity
  obtain ⟨hz32, _, hNz, _⟩ := stepEnvelope_le_iff.mp hz
  have hl : 0 ≤ stepLog z := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hM : 0 ≤ M := by dsimp [M, stepMultiplicity]; split <;> positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb' : 0 ≤ b := by dsimp [b]; positivity
  obtain ⟨hs, he⟩ := lowEnergyStepCount_spec hp ha hb'
  change a / r ≤ 1 / 4 at hs
  change (a / r) ^ p * b ≤ 1 at he
  have hw := step_windows_le (p := p) (E := E) (g := g)
    (show (1 : ℝ) ≤ k by exact_mod_cast hk) hg.le (Nat.cast_pos.mpr hN) hε hr' hz32 hNz
    (simulationSteps_le_pow general hp hc' (Nat.cast_nonneg k) (by positivity)
      (by positivity) hε hz)
  have he' : 4 * c * (a / r) ^ p * F * |t| ≤ ε / 2 := by
    have hid : b = (8 * c * F * |t|) / ε := by dsimp [b, F]; ring
    rw [hid, ← mul_div_assoc, div_le_one hε] at he
    linarith only [he]
  have hslice : 2 * c * M * k * g * |t / r| = a / r := by
    rw [abs_div, abs_of_pos hr']
    dsimp [a]
    ring
  change lowEnergySimulationError P K E t r ≤ ε
  cases general
  · have hf : 0 ≤ fixedGroupCutoff E k g N (ε / (2 * r)) :=
      hE.trans (le_fixedGroupCutoff (by positivity) hg.le (Nat.cast_nonneg N) (by positivity))
    change 2 * (Υ * Γ : ℝ) * 1 * k * g * |t / r| = a / r at hslice
    rw [mul_one] at hslice
    apply lowEnergySimulationError_le_fixedGroups P K hk hg hN hb hpos hne hΥ hc hp ho hE hε hr
    · rw [hslice]
      linarith [Real.exp_neg_one_gt_d9]
    · rw [hslice]
      apply le_trans _ he'
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg t)
      apply mul_le_mul _ hw.1 hf (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ (a / r) ^ p)
      change 2 * c / _ ≤ 4 * c
      have hh := Real.exp_neg_one_lt_half
      apply (div_le_iff₀ (mul_pos (by positivity) (by linarith))).mpr
      have hden : 1 / 2 ≤ ((p : ℝ) + 1) * (1 - Real.exp (-1)) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p)
          (show 0 ≤ 1 - Real.exp (-1) by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hden hc']
  · let δ := ε / (2 * r)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hδ' : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hf := hE.trans (le_generalGroupCutoff (k := (k : ℝ)) (by positivity) hg.le
      (show (1 : ℝ) ≤ N by exact_mod_cast hN) hδ hδ')
    have hm : 2 * (Υ : ℝ) * lowEnergyTruncation p k N δ * k * g * |t / r| ≤ a / r := by
      rw [← hslice]
      change _ ≤ 2 * (Υ : ℝ) * stepMultiplicity true p z * k * g * |t / r|
      gcongr
      exact hw.2.2
    apply lowEnergySimulationError_le_generalGroups P K hk hg hN hb hpos hne hΥ hc hp ho hE hε hr
      hε'
    · linarith [hm]
    · apply le_trans _ he'
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg t)
      apply mul_le_mul _ hw.2.1 hf (by positivity)
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hm p) (by positivity) (by positivity)
      change 4 * c / ((p : ℝ) + 1) ≤ 4 * c
      exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) p])

/-- A sufficient step count with constants uniform over a polynomial-time system family.
For a fixed stage count the arbitrary-group branch has no dependence on the number of groups.
The explicit additive constant covers rounding when the target scale is small. -/
theorem exists_steps_le_scaled (general : Bool) {k p : ℕ} {g E ε t : ℝ} (hk : 0 < k)
    (hg : 0 < g) (hN : 0 < N) (hb : (pooled K).Bounded k g)
    (hpos : ∀ i, ((pooled K).term i).IsPositive) (hne : ∀ i, ((pooled K).support i).Nonempty)
    (hΥ : 1 ≤ Υ) (hc : P.CoeffAbsLeOne) (hp : 1 ≤ p) (ho : P.IsOrderOf p (groupGenerator K))
    (hE : 0 ≤ E) (hε : 0 < ε) (hε' : ε ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) (d : ℕ) (ht : g * |t| ≤ A * (N / ε) ^ d) (hEN : E ≤ N * g) :
    let c : ℝ := if general then Υ else (Υ * Γ : ℝ)
    let L := 1 + Real.log (N / ε)
    let B := g * |t| * ((E * |t| + g * |t| * L) / ε) ^ (p : ℝ)⁻¹
    let C : ℝ := 32 + (p + 3) + 2 * c * k * A + 8 * c * A + 32 * c * k * A
    let H := 16 * (Real.log C + (d + 2))
    let V := if general then L else 1
    let M := 2 * c * k * (p + 3 + H)
    let J := (1 + 8 * c * (1 + 4 * k * H)) ^ (p : ℝ)⁻¹
    ∃ r : ℕ, 0 < r ∧ lowEnergySimulationError P K E t r ≤ ε ∧
      (r : ℝ) ≤ (1 + M * (4 + J)) * (1 + V * B) := by
  intro c L B C H V M J
  have hc' : 0 ≤ c := by dsimp [c]; split <;> positivity
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq : 1 ≤ N / ε := (one_le_div hε).mpr (hε'.trans hn)
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [Nat.cast_nonneg (α := ℝ) p, show 0 ≤ 2 * c * k * A by positivity,
      show 0 ≤ 8 * c * A by positivity, show 0 ≤ 32 * c * k * A by positivity]
  let z := C * (N / ε) ^ (d + 2)
  have hz : stepEnvelope p c k N (g * |t|) (E * |t|) ε ≤ z :=
    stepEnvelope_le_polynomial hc' (Nat.cast_nonneg k) hn hε hε' hA ht
      ((mul_le_mul_of_nonneg_right hEN (abs_nonneg t)).trans_eq (mul_assoc ..))
  let r := simulationSteps general p c k (g * |t|) (E * |t|) ε z
  have hlog : stepLog z ≤ H * L := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using stepLog_polynomial_le hC hq (d + 2)
  have hl : 0 ≤ stepLog z := mul_nonneg (by norm_num)
    (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hq)))
  refine ⟨r, lowEnergyStepCount_pos .., lowEnergySimulationError_simulationSteps P K general
    hk hg hN hb hpos hne hΥ hc hp ho hE hε hε' hz, ?_⟩
  apply simulationSteps_le_scaled general hc' (Nat.cast_nonneg k) (by positivity) (by positivity)
    hε hε' (by dsimp [L]; linarith [Real.log_nonneg hq]) _ hl hlog
  dsimp [H]
  have := Real.log_nonneg hC
  positivity

end Qudit
