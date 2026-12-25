/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

/-
the-matter-lab/fqchem @ a4e0da36f74e29b52dd3681a57dc1938bb3d0b36
FQChem/Properties/ResponseAndEstimation/VQEMeasurement.lean: estimate, shotStatistics
and finiteShotVQE motivate estimate, mean_estimate and variance_estimate. Here each
sample is an actual Pauli readout and the joint law is a product of Born laws.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Circuit.PauliString.Readout
public import Mathlib.Probability.Moments.Variance
public import FQFP.CQM.Qudit.Measurement.BornLaw
import FQFP.QuantumProgram.Circuit.PauliString.Stabilizer

/-! # Independent Pauli measurements of an energy

Every term gets a separate batch of fresh preparations, even if settings coincide.
There is no independence assumption on the bits within a single readout.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Qudit

namespace QuantumProgram.PauliString

variable {n m : ℕ}

/-- A compatible score is always a sign, including the constant score of the identity. -/
theorem score_sq {s : Fin n → Fin 3} {g : Fin n → Fin 4} (h : Observes s g)
    (x : Fin n → Fin 2) : score s g x ^ 2 = 1 := by
  have he := Operator.pow_apply_of_eigenvector (apply_readoutBasis h x) 2
  have hs := observable_mul_self g
  rw [observable_val] at hs
  rw [sq (toOperator g), hs, one_apply_eq_self, ← Complex.ofReal_pow] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one]
  exact smul_left_injective ℂ ((readoutBasis s).toBasis.ne_zero x)
    (he.symm.trans (one_smul ℂ _).symm)

namespace Sampling

variable (g : Fin m → Fin n → Fin 4) (c : Fin m → ℝ) (ρ : Density (RegisterSpace n))

/-- The measured Hamiltonian, with no restriction on signs or duplicate words. -/
def energy : Observable (RegisterSpace n) := ∑ i, term (g i) (c i)

theorem expectation_energy :
    (energy g c).expectation ρ = ∑ i, c i * (observable (g i)).expectation ρ := by
  have hs : (energy g c).val = ∑ i, (term (g i) (c i)).val :=
    map_sum (selfAdjoint (Operator (RegisterSpace n))).subtype _ _
  rw [Observable.expectation, hs, Density.expectation_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Observable.expectation, observable_val, ← Density.expectation_smul, ← Complex.coe_smul]
    rfl

/-- A setting measuring this word. Identity sites may use any axis. -/
def setting (p : Fin n → Fin 4) := (exists_setting p).choose

/-- Sampling one full bit string per shot. -/
def law (N : ℕ) : Measure (Fin m × Fin N → Fin n → Fin 2) :=
  Measure.pi fun ij => ((readout (setting (g ij.1))).bornPMF ρ).toMeasure

instance (N : ℕ) : IsProbabilityMeasure (law g ρ N) := by
  unfold law
  infer_instance

/-- Sum of the sample means weighted by the supplied coefficients. -/
def estimate (N : ℕ) : (Fin m × Fin N → Fin n → Fin 2) → ℝ :=
  ∑ ij : Fin m × Fin N, fun ω => c ij.1 / N * score (setting (g ij.1)) (g ij.1) (ω ij)

/-- Finite records with measurable singletons admit arbitrary real scores. -/
theorem squareIntegrable {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) :
    MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq (measurable_of_finite f).aestronglyMeasurable).mpr
    Integrable.of_finite

private theorem integral_score (p : Fin n → Fin 4) :
    ∫ x, score (setting p) p x ∂((readout (setting p)).bornPMF ρ).toMeasure =
      (observable p).expectation ρ := by
  rw [POVM.integral_bornPMF]
  exact (expectation_eq_sum_readout (exists_setting p).choose_spec ρ).symm

private theorem variance_score (p : Fin n → Fin 4) :
    variance (score (setting p) p) ((readout (setting p)).bornPMF ρ).toMeasure =
      1 - (observable p).expectation ρ ^ 2 := by
  rw [variance_eq_sub (squareIntegrable _ _), integral_score]
  have hs : Observes (setting p) p := (exists_setting p).choose_spec
  simp only [Pi.pow_apply, score_sq hs, integral_const,
    probReal_univ, one_smul]

/-- The sample energy is unbiased for every input density. -/
theorem mean_estimate {N : ℕ} (hN : 0 < N) :
    ∫ ω, estimate g c N ω ∂law g ρ N = (energy g c).expectation ρ := by
  let μ := fun ij : Fin m × Fin N => ((readout (setting (g ij.1))).bornPMF ρ).toMeasure
  have h (ij : Fin m × Fin N) :
      ∫ ω, score (setting (g ij.1)) (g ij.1) (ω ij) ∂Measure.pi μ =
        (observable (g ij.1)).expectation ρ := by
    have hm := measurePreserving_eval μ ij
    have hf := (measurable_of_finite (score (setting (g ij.1)) (g ij.1))).aestronglyMeasurable
      (μ := (Measure.pi μ).map (Function.eval ij))
    rw [← integral_map hm.measurable.aemeasurable hf, hm.map_eq]
    exact integral_score ρ _
  change ∫ ω, estimate g c N ω ∂Measure.pi μ = _
  simp only [estimate, Finset.sum_apply]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite), expectation_energy]
  simp_rw [integral_const_mul, h]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]

/-- Exact independent-shot variance. -/
theorem variance_estimate {N : ℕ} (hN : 0 < N) :
    variance (estimate g c N) (law g ρ N) =
      (∑ i, c i ^ 2 * (1 - (observable (g i)).expectation ρ ^ 2)) / N := by
  let μ := fun ij : Fin m × Fin N => ((readout (setting (g ij.1))).bornPMF ρ).toMeasure
  let X := fun (ij : Fin m × Fin N) (x : Fin n → Fin 2) =>
    c ij.1 / N * score (setting (g ij.1)) (g ij.1) x
  refine (variance_sum_pi (μ := μ) (X := X) (fun _ => squareIntegrable _ _)).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [μ, X, variance_const_mul, variance_score, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

/-- State-independent variance bound for an equal number of shots per term. -/
theorem variance_estimate_le {N : ℕ} (hN : 0 < N) :
    variance (estimate g c N) (law g ρ N) ≤ (∑ i, c i ^ 2) / N := by
  rw [variance_estimate g c ρ hN]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _))

/-- Sufficient repetitions per term for absolute error ε and failure probability δ.
Use one shot even for zero coefficients so that sample means are defined. -/
def shots (ε δ : ℝ) : ℕ := max 1 ⌈(∑ i, c i ^ 2) / (δ * ε ^ 2)⌉₊

theorem shots_pos (ε δ : ℝ) : 0 < shots c ε δ :=
  Nat.zero_lt_one.trans_le (le_max_left ..)

/-- Chebyshev bound with an explicit sampling budget. -/
theorem failure_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let N := shots c ε δ
    law g ρ N {ω | ε ≤ |estimate g c N ω - (energy g c).expectation ρ|} ≤ ENNReal.ofReal δ := by
  intro N
  have hn : 0 < N := shots_pos c ε δ
  have hf := meas_ge_le_variance_div_sq (squareIntegrable (law g ρ N) (estimate g c N)) hε
  rw [mean_estimate g c ρ hn] at hf
  refine hf.trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (sq_pos_of_pos hε)).mpr
    ((variance_estimate_le g c ρ hn).trans ?_)))
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < δ * ε ^ 2)).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))

end Sampling

end QuantumProgram.PauliString
