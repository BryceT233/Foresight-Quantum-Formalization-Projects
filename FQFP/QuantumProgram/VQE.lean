/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

/-
the-matter-lab/fqchem @ a4e0da36f74e29b52dd3681a57dc1938bb3d0b36
FQChem/StatePrep/VariationalOptimization/VQE.lean: vqe and reachableVQEMinimum
motivate ground_le_expectation and reachable_minimum. We use mixed states,
a spectral minimum and the mean of a circuit's actual finite-shot estimate.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Circuit.PauliString.Sampling
public import FQFP.QuantumProgram.Circuit.PauliString.LocalExpansion

/-! # Finite-shot variational energy estimation

The variational lower bound concerns the mean. Individual noisy estimates may fall
below the ground energy. Confidence bounds are pointwise in the circuit parameters.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Qudit

namespace QuantumProgram.VQE

open PauliString PauliString.Sampling Parametric

variable {n m k : ℕ} {Θ : Type*}

/-- A spectral lower bound is valid for every density, including mixed inputs. -/
theorem ground_le_expectation {H : Qudit} (A : Observable H) {E : ℝ}
    (hE : IsLeast (A.spectralValues : Set ℝ) E) (ρ : Density H) :
    E ≤ A.expectation ρ := by
  rw [A.expectation_eq_sum]
  calc
    E = ∑ a : A.spectralValues, E * A.spectralMeasurement.probability ρ a := by
      rw [← Finset.mul_sum, POVM.sum_probability, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (hE.2 a.property) (POVM.probability_nonneg ..)

/-- State prepared afresh for each shot by the supplied instruction list. -/
def output (xs : List (Instruction n)) (ρ : Density (RegisterSpace n)) :=
  (StraightLine.program Instruction.program xs).toChannel.map ρ

variable (g : Fin m → Fin n → Fin 4) (c : Fin m → ℝ) (ρ : Density (RegisterSpace n))

/-- If a circuit prepares a state supported on the ground eigenspace, the minimum
over parameters of the mean finite-shot objective exists and equals the ground energy. -/
theorem reachable_minimum (ansatz : Θ → List (Instruction n)) {E : ℝ}
    (hE : IsLeast ((energy g c).spectralValues : Set ℝ) E)
    (hr : ∃ θ, (energy g c).val * (output (ansatz θ) ρ).op =
      (E : ℂ) • (output (ansatz θ) ρ).op) {N : ℕ} (hN : 0 < N) :
    IsLeast (Set.range fun θ =>
      ∫ ω, estimate g c N ω ∂law g (output (ansatz θ) ρ) N) E := by
  simp_rw [mean_estimate g c _ hN]
  obtain ⟨θ, he⟩ := hr
  refine ⟨⟨θ, ?_⟩, ?_⟩
  · change (energy g c).expectation (output (ansatz θ) ρ) = E
    rw [Observable.expectation, Density.expectation, Density.expectationComplex, he,
      Density.trace_smul_op, Complex.ofReal_re]
  · rintro _ ⟨u, rfl⟩
    exact ground_le_expectation _ hE _

variable {xs : List (Instruction n)} {U : unitary (Operator (RegisterSpace n))} {η : ℝ}

/-- The bias from using a compiled preparation is controlled by its readout budget. -/
theorem bias_le (ha : StraightLine.Accuracy Instruction.program xs U η) :
    |(energy g c).expectation (output xs ρ) -
      (energy g c).expectation ((QuantumChannel.ofUnitary U).map ρ)| ≤
        (∑ i, |c i|) * (2 * η) := by
  rw [expectation_energy, expectation_energy, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  obtain ⟨s, hs⟩ := exists_setting (g i)
  rw [expectation_eq_sum_readout hs, expectation_eq_sum_readout hs, ← Finset.sum_sub_distrib]
  have h := ha.readout ρ (readout s)
  have ht := (div_le_iff₀ zero_lt_two).mp (h.1.trans h.2)
  rw [mul_comm η] at ht
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ ht)
  refine Finset.sum_le_sum fun x _ => ?_
  have hsign : |score s (g i) x| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, score_sq hs, Real.sqrt_one]
  rw [← mul_sub, abs_mul, hsign, one_mul]
  exact le_rfl

/-- Sampling uncertainty and deterministic compilation bias add for the ideal target. -/
theorem failure_le_of_accuracy (ha : StraightLine.Accuracy Instruction.program xs U η)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let N := shots c ε δ
    let E := (energy g c).expectation ((QuantumChannel.ofUnitary U).map ρ)
    law g (output xs ρ) N {ω | ε + (∑ i, |c i|) * (2 * η) ≤ |estimate g c N ω - E|} ≤
      ENNReal.ofReal δ := by
  intro N E
  refine le_trans (measure_mono ?_) (failure_le g c (output xs ρ) hε hδ)
  intro ω hω
  have ht := abs_sub_le (estimate g c N ω) ((energy g c).expectation (output xs ρ)) E
  exact le_of_add_le_add_right ((le_trans hω ht).trans (add_le_add le_rfl (bias_le g c ρ ha)))

open LocalExpansion

/-- One complete evaluation of a local Hamiltonian. Each outcome is a full bit
string. Count preparation gates across fresh runs, excluding the readout device. -/
theorem local_guarantees (T : Fin m → LocalHamiltonianTerm (fun _ : Fin n => Qubit) k)
    (circuit : List (Instruction n)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let N := shots (coeff T) ε δ
    let ψ := output circuit ρ
    let μ := law (word T) ψ N
    let X := estimate (word T) (coeff T) N
    let E := (hamiltonian T).expectation ψ
    (∫ ω, X ω ∂μ) = E ∧
      μ {ω | ε ≤ |X ω - E|} ≤ ENNReal.ofReal δ ∧
      N ≤ max 1 ⌈(m : ℝ) / (δ * ε ^ 2)⌉₊ ∧
      Fintype.card (Fin (size T) × Fin N) ≤ m * 4 ^ k * N ∧
      (∑ _ : Fin (size T) × Fin N, GateResources.count selected circuit) =
        (size T * N) • GateResources.count selected circuit := by
  intro N ψ μ X E
  have he : energy (word T) (coeff T) = hamiltonian T := sum_terms T
  refine ⟨(mean_estimate _ _ _ (shots_pos _ _ _)).trans ?_, ?_, ?_, ?_, ?_⟩
  · rw [he]
  · have hf := failure_le (word T) (coeff T) ψ hε hδ
    rw [he] at hf
    exact hf
  · exact max_le_max le_rfl (Nat.ceil_mono
      (div_le_div_of_nonneg_right (sum_sq_le T) (by positivity)))
  · simpa using Nat.mul_le_mul_right N (size_le T)
  · simp

end QuantumProgram.VQE
