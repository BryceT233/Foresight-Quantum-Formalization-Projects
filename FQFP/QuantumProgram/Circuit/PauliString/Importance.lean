/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.PauliString.Sampling
public import FQFP.CQM.Qudit.Measurement.Randomized
public import FQFP.Probability.Moments.MedianOfMeans

/-! # One randomly selected Pauli term per preparation -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Qudit Convexity

namespace QuantumProgram.PauliString.Importance

open Sampling

variable {m n : ℕ} (g : Fin m → Fin n → Fin 4) (c : Fin m → ℝ)
  (ρ : Density (RegisterSpace n))

/-- Total absolute coefficient mass. -/
def mass : ℝ := ∑ i, |c i|

/-- No preparations are needed in the zero-mass case, including an empty expansion. -/
theorem zero_energy (hz : mass c = 0) : (energy g c).expectation ρ = 0 := by
  have hc := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (c i))).mp hz
  rw [expectation_energy]
  exact Finset.sum_eq_zero fun i hi => by rw [abs_eq_zero.mp (hc i hi), zero_mul]

variable {c} (h : 0 < mass c)

/-- Zero coefficients receive zero probability. -/
def distribution (h : 0 < mass c) : StdSimplex ℝ (Fin m) :=
  StdSimplex.ofWeights (fun i => |c i| / mass c) (fun _ => div_nonneg (abs_nonneg _) h.le)
    (by rw [← Finset.sum_div]; exact div_self h.ne')

/-- Joint distribution of the chosen term and the outcome of its compatible readout. -/
def law (h : 0 < mass c) : Measure (Fin m × (Fin n → Fin 2)) :=
  ((POVM.randomized (distribution h) (fun i => readout (setting (g i)))).bornPMF ρ).toMeasure

instance : IsProbabilityMeasure (law g ρ h) := by unfold law; infer_instance

variable (c)

/-- Single-shot signed energy, with constant absolute value. -/
def value (a : Fin m × (Fin n → Fin 2)) :=
  (if c a.1 < 0 then -mass c else mass c) * score (setting (g a.1)) (g a.1) a.2

variable {c}

theorem mean_value :
    ∫ a, value g c a ∂law g ρ h = (energy g c).expectation ρ := by
  rw [law, POVM.integral_randomized, expectation_energy]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Observes (setting (g i)) (g i) := (exists_setting _).choose_spec
  have hc : (distribution h).weights i * (if c i < 0 then -mass c else mass c) = c i := by
    rw [distribution, StdSimplex.weights_ofWeights]
    split
    · next hn => rw [abs_of_neg hn, mul_neg, div_mul_cancel₀ _ h.ne', neg_neg]
    · next hp => rw [abs_of_nonneg (le_of_not_gt hp), div_mul_cancel₀ _ h.ne']
  rw [expectation_eq_sum_readout hi, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [value, ← mul_assoc, hc]

theorem variance_value :
    variance (value g c) (law g ρ h) = mass c ^ 2 - (energy g c).expectation ρ ^ 2 := by
  have hs : value g c ^ 2 = fun _ => mass c ^ 2 := by
    funext a
    have ha : Observes (setting (g a.1)) (g a.1) := (exists_setting _).choose_spec
    rw [Pi.pow_apply, value, mul_pow, score_sq ha, mul_one]
    split <;> simp
  rw [variance_eq_sub (squareIntegrable _ _), mean_value, hs, integral_const, probReal_univ,
    one_smul]

open MedianOfMeans

/-- Each observation in each block costs just one preparation. -/
theorem failure_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (productLaw (law g ρ h) (MedianOfMeans.shots (mass c ^ 2) ε) (blocks 1 δ)).real {ω |
      ε ≤ |median (blocks_pos 1 Nat.one_pos hδ hδ1)
        (fun b => blockMean (value g c) (ω b)) - (energy g c).expectation ρ|} ≤ δ :=
  single_confidence _ _ (measurable_of_finite _) (squareIntegrable _ _) (mean_value g ρ h)
    ((variance_value g ρ h).trans_le (sub_le_self _ (sq_nonneg _))) hε hδ hδ1

end QuantumProgram.PauliString.Importance
