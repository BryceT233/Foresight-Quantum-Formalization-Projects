/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.NormalState.Oscillator
public import FQFP.CQM.NormalState.MeasurementExtension

/-!
# Detecting the thermal tail of the harmonic oscillator

The complementary outcome has the Boltzmann tail probability for every measurement
on the first N modes. The extended measurement attains the full trace-distance
error of the thermal simulation at every time.
-/

public section

namespace HarmonicOscillator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b : HilbertBasis ℕ ℂ H) {Δ β : ℝ} (hd : 0 < Δ) {ι : Type*} [Fintype ι]

/-- The extra outcome measures the exact thermal tail, even for an empty selection. -/
theorem probability_extend_none_thermal (hb : 0 < β) (N : ℕ)
    (M : NormalState.POVM ((spectrum b hd).modes (Finset.range N)) ι) :
    (M.extend ((spectrum b hd).modes (Finset.range N)).subtypeₗᵢ).probability
      (thermal b hd hb) none = Real.exp (-β * Δ * N) := by
  rw [M.probability_extend_subtype_none, thermal, EnergyBasis.retained_gibbs]
  by_cases hn : N = 0
  · simp [hn]
  exact ((spectrum b hd).traceDistance_evolve_gibbs hb.le (hasSum_weights b hd hb).summable
    (Finset.nonempty_range_iff.mpr hn) 0).symm.trans
      (traceDistance_simulated b hd hb (Nat.pos_of_ne_zero hn) 0)

/-- For any measurement on the retained modes, its extension distinguishes the
thermal input and the simulated state with total variation equal to the exact tail. -/
theorem totalVariation_extend_simulated (hb : 0 < β) {N : ℕ} (hn : 0 < N) (t : ℝ)
    (M : NormalState.POVM ((spectrum b hd).modes (Finset.range N)) ι) :
    let M' := M.extend ((spectrum b hd).modes (Finset.range N)).subtypeₗᵢ
    (∑ i, |M'.probability (thermal b hd hb) i -
      M'.probability (simulated b hd hb hn t) i|) / 2 = Real.exp (-β * Δ * N) := by
  intro M'
  apply le_antisymm
  · refine (M'.sum_abs_probability_sub_div_two_le_traceDistance _ _).trans_eq ?_
    have h := traceDistance_simulated b hd hb hn t
    unfold thermal at h
    rw [EnergyBasis.gibbs_stationary] at h
    exact h
  · rw [← probability_extend_none_thermal b hd hb N M]
    exact M.probability_extend_none_le_totalVariation _ _ _

end HarmonicOscillator
