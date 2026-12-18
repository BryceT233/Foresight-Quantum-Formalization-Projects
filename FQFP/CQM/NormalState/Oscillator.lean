/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.NormalState.Gibbs
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Harmonic oscillator in the number representation

The gap Δ includes the factor ℏ. We keep the zero-point energy in the Hamiltonian,
the phase and the partition function. It cancels in the normalized state.
-/

@[expose] public noncomputable section

open scoped lp
open Filter TauCeti.BoundedBorelFunction

namespace HarmonicOscillator

/-- Number states in the sequence space of square-summable amplitudes. -/
def numberBasis : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) :=
  .ofRepr (LinearIsometryEquiv.refl ℂ _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b : HilbertBasis ℕ ℂ H) {Δ β : ℝ} (hd : 0 < Δ) (hb : 0 < β)

/-- The number Hamiltonian with a positive level spacing and ground energy Δ / 2. -/
def spectrum (hd : 0 < Δ) : EnergyBasis H ℕ :=
  .diagonal b (fun n => Δ * (n + 1 / 2)) (Δ / 2) fun n => by
    linarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) n)]

/-- No finite operator norm bounds the Hamiltonian on its domain. -/
theorem unbounded (C : ℝ) :
    ∃ x : (spectrum b hd).operator.domain,
      C * ‖(x : H)‖ < ‖(spectrum b hd).operator x‖ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / Δ)
  obtain ⟨hi, he⟩ := (spectrum b hd).eigen n
  refine ⟨⟨_, hi⟩, ?_⟩
  rw [he, norm_smul, Complex.norm_real]
  change C * ‖b n‖ < ‖Δ * ((n : ℝ) + 1 / 2)‖ * ‖b n‖
  rw [b.orthonormal.1, mul_one, mul_one, Real.norm_eq_abs]
  exact lt_of_lt_of_le (by linarith [(div_lt_iff₀ hd).mp hn]) (le_abs_self _)

/-- Time evolution preserves the zero-point phase. -/
theorem evolve_number (t : ℝ) (n : ℕ) :
    (spectrum b hd).selfAdjoint.evolve t (b n) =
      Complex.exp (Complex.I * ((-t : ℝ) * (Δ * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)) • b n := by
  obtain ⟨hi, he⟩ := (spectrum b hd).eigen n
  rw [← expSymbol_apply]
  exact (spectrum b hd).selfAdjoint.evolve_eigenvector t ⟨_, hi⟩ he

/-- Consecutive Boltzmann weights have a common ratio. -/
theorem weight_eq (β : ℝ) (n : ℕ) :
    (spectrum b hd).weight β n = Real.exp (-β * (Δ / 2)) * Real.exp (-β * Δ) ^ n := by
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  change Real.exp (-β * (Δ * ((n : ℝ) + 1 / 2))) = _
  congr 1
  ring

/-- Closed form of the partition sum, including summability. -/
theorem hasSum_weights (hb : 0 < β) :
    HasSum ((spectrum b hd).weight β)
      (Real.exp (-β * (Δ / 2)) * (1 - Real.exp (-β * Δ))⁻¹) := by
  have hq : Real.exp (-β * Δ) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hb) hd)
  rw [funext (weight_eq b hd β)]
  exact (hasSum_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left _

/-- Thermal density operator of the oscillator. -/
def thermal (hb : 0 < β) : NormalState H :=
  (spectrum b hd).gibbs hb.le (hasSum_weights b hd hb).summable

/-- The state supported by the first N number states, evolved and embedded back into H. -/
def simulated (hb : 0 < β) {N : ℕ} (hn : 0 < N) (t : ℝ) : NormalState H :=
  let D := spectrum b hd
  let s := Finset.range N
  let hp := D.retained_pos hb.le (hasSum_weights b hd hb).summable
    (Finset.nonempty_range_iff.mpr hn.ne')
  (((thermal b hd hb).compress (D.modes s) hp).map (D.evolveModes s t)).map (D.modes s).subtypeₗᵢ

/-- The exact thermal simulation error is independent of the evolution time. -/
theorem traceDistance_simulated (hb : 0 < β) {N : ℕ} (hn : 0 < N) (t : ℝ) :
    ((thermal b hd hb).map ((spectrum b hd).selfAdjoint.evolve t)).traceDistance
      (simulated b hd hb hn t) = Real.exp (-β * Δ * N) := by
  refine ((spectrum b hd).traceDistance_evolve_gibbs hb.le (hasSum_weights b hd hb).summable
    (Finset.nonempty_range_iff.mpr hn.ne') t).trans ?_
  have hq : Real.exp (-β * Δ) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hb) hd)
  rw [EnergyBasis.partition, (hasSum_weights b hd hb).tsum_eq, funext (weight_eq b hd β),
    ← Finset.mul_sum, geom_sum_eq hq.ne, mul_comm (-β * Δ) (N : ℝ), Real.exp_natCast_mul]
  have hw := (Real.exp_pos (-β * (Δ / 2))).ne'
  rw [mul_div_mul_left _ _ hw, div_inv_eq_mul, ← neg_sub (Real.exp (-β * Δ)) 1,
    mul_neg, div_mul_cancel₀ _ (sub_ne_zero.mpr hq.ne)]
  ring

/-- Exact cutoff criterion for trace distance at any time. -/
theorem traceDistance_simulated_le_iff (hb : 0 < β) {N : ℕ} (hn : 0 < N) (t : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ((thermal b hd hb).map ((spectrum b hd).selfAdjoint.evolve t)).traceDistance
      (simulated b hd hb hn t) ≤ ε ↔ Real.log ε⁻¹ / (β * Δ) ≤ N := by
  rw [traceDistance_simulated, ← Real.log_le_log_iff (Real.exp_pos _) hε, Real.log_exp,
    Real.log_inv, div_le_iff₀ (mul_pos hb hd)]
  constructor <;> intro h <;> linarith

/-- One cutoff suffices for every finite measurement of the thermal system at every time. -/
theorem measurement_error_le (hb : 0 < β) {N : ℕ} (hn : 0 < N) {ε : ℝ} (hε : 0 < ε)
    (hN : Real.log ε⁻¹ / (β * Δ) ≤ N) (t : ℝ) {ι : Type*} [Fintype ι]
    (M : NormalState.POVM H ι) :
    (∑ i, |M.probability (thermal b hd hb) i -
      M.probability (simulated b hd hb hn t) i|) / 2 ≤ ε := by
  have h := (traceDistance_simulated_le_iff b hd hb hn t hε).mpr hN
  unfold thermal at h
  rw [EnergyBasis.gibbs_stationary] at h
  exact (M.sum_abs_probability_sub_div_two_le_traceDistance _ _).trans h

end HarmonicOscillator
