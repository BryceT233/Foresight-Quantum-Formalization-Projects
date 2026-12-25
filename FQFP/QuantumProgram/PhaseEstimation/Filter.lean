/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

/-
the-matter-lab/fqchem @ a4e0da36f74e29b52dd3681a57dc1938bb3d0b36
FQChem/StatePrep/ImaginaryTimeProjection/PhaseEstimationFilter.lean
heralding_probability, exact_grid_preparation and separated_preparation motivate
success_eq, exact_grid and separated. We use a normalized steered density and a
chord gap in turns, allowing mixed inputs and degenerate target sectors.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.PhaseEstimation.JointMeasurement
public import FQFP.CQM.Qudit.Measurement.Transport
public import FQFP.CQM.Qudit.Error.TraceDistance

/-! # Postselection on the zero word of a phase register -/

@[expose] public noncomputable section

open scoped TauCeti.DaggerCategory
open CategoryTheory MonoidalCategory DaggerCategory Qudit

namespace Qudit.POVM

variable {H K : Qudit} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Joint probability factors into heralding probability and conditional probability. -/
theorem probability_steered (P : POVM H ι) (M : POVM K κ) (ρ : Density (H ⊗ K))
    (i : ι) (j : κ) (hp : 0 < M.probability ρ.partialTraceLeft j) :
    (P.tensor M).probability ρ (i, j) =
      M.probability ρ.partialTraceLeft j * P.probability (M.steeredState ρ j hp) i := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, probability_eq_trace, P.probability_eq_trace]
  change (Operator.tensor (P.op i) (M.op j) * ρ.op).trace =
    _ * (P.op i * ((M.probability ρ.partialTraceLeft j : ℂ)⁻¹ • M.steeredOperator ρ j)).trace
  rw [mul_smul_comm, Operator.trace, Operator.trace, map_smul, smul_eq_mul,
    mul_inv_cancel_left₀ (by exact_mod_cast hp.ne' : (M.probability ρ.partialTraceLeft j : ℂ) ≠ 0)]
  change _ = LinearMap.trace ℂ H.state (P.op i *
    LinearMap.partialTraceRight (Operator.tensor 1 (M.op j) * ρ.op))
  rw [LinearMap.trace_mul_partialTraceRight]
  change _ = (Operator.tensor (P.op i) (1 : Operator K) *
    (Operator.tensor (1 : Operator H) (M.op j) * ρ.op)).trace
  rw [← mul_assoc, Operator.tensor_mul_tensor, mul_one, one_mul]

end Qudit.POVM

namespace QuantumProgram.PhaseEstimation.Filter

open FourierIteration

variable {H : Qudit} {ι : Type*} [Fintype ι] {m : ℕ}

/-- Measure the phase register after inverse Fourier decoding. -/
def decoder (m : ℕ) : POVM (Memory m) (Fin m → Fin 2) :=
  (POVM.ofBasis (registerBasis (ZBasis 2) m)).comap (qftGate m)†

/-- Zero frequency in the ordering used by the circuit. -/
def zeroWord (m : ℕ) := (wordEquiv m).symm 0

theorem zero_probability [NeZero m] (φ : ℝ) :
    (decoder m).probability (Density.pure (eigenRegister m φ)) (zeroWord m) =
      ‖kernel (2 ^ m) φ‖ ^ 2 := by
  rw [decoder, POVM.probability_comap, Density.map_pure, inverseGate_probability, readout]
  simp [← wordEquiv_val, zeroWord]

theorem chord_bound {N : ℕ} (hN : 0 < N) {γ φ : ℝ} (hγ : 0 < γ)
    (hs : γ ≤ ‖turn φ - 1‖) : ‖kernel N φ‖ ^ 2 ≤ (2 / (N * γ)) ^ 2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [kernel, norm_div, Complex.norm_natCast, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : ‖∑ j ∈ Finset.range N, turn φ ^ j‖ * γ ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans ?_
    rw [← norm_mul, geom_sum_mul]
    exact (norm_sub_le ..).trans_eq (by norm_num [norm_turn])
  rw [mul_left_comm, mul_comm 2]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem kernel_zero_of_grid {N : ℕ} {φ : ℝ} (h : turn φ ^ N = 1) (hne : turn φ ≠ 1) :
    kernel N φ = 0 := by
  have he := geom_sum_mul (turn φ) N
  rw [h, sub_self] at he
  rw [kernel, (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne), zero_div]

variable (ρ : Density (H ⊗ Memory m))

/-- Probability of the zero-word herald. -/
def success := (decoder m).probability ρ.partialTraceLeft (zeroWord m)

/-- State of the target conditioned on a successful filter. -/
def retained (hp : 0 < success ρ) := (decoder m).steeredState ρ (zeroWord m) hp

variable (P : POVM H ι) (G : Finset ι)

/-- Joint mass of success and a target sector. -/
def joint := ∑ i ∈ G, (P.tensor (decoder m)).probability ρ (i, zeroWord m)

theorem joint_eq (hp : 0 < success ρ) :
    joint ρ P G = success ρ * ∑ i ∈ G, P.probability (retained ρ hp) i := by
  rw [joint, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => P.probability_steered _ _ i _ hp

theorem joint_univ : joint ρ P Finset.univ = success ρ := by
  change ∑ i, ρ.expectation (Operator.tensor (P.op i) ((decoder m).op (zeroWord m))) =
    ρ.partialTraceLeft.expectation _
  rw [← Density.expectation_sum, ← Operator.tensor_sum_left, P.sum_op,
    Density.expectation_partialTraceLeft]

theorem joint_error (σ : Density (H ⊗ Memory m)) :
    |joint ρ P G - joint σ P G| ≤ ρ.traceDistance σ := by
  let e : ι ↪ ι × (Fin m → Fin 2) := ⟨fun i => (i, zeroWord m), fun _ _ h => congrArg Prod.fst h⟩
  have h := (P.tensor (decoder m)).abs_sum_probability_sub_le_traceDistance ρ σ (G.map e)
  rw [Finset.sum_map, Finset.sum_map] at h
  exact h

variable (σ : Density H) (φ : ι → ℝ)

/-- The target-label probabilities after a successful zero readout, before normalization.
The estimator below derives this equation from its action on the eigenbasis. -/
def ReadoutLaw (ρ : Density (H ⊗ Memory m)) (P : POVM H ι) (σ : Density H) (φ : ι → ℝ) :=
  ∀ i, (P.tensor (decoder m)).probability ρ (i, zeroWord m) =
    P.probability σ i * ‖kernel (2 ^ m) (φ i)‖ ^ 2

/-- Input probability in the selected eigenspace. -/
def mass (P : POVM H ι) (σ : Density H) (G : Finset ι) := ∑ i ∈ G, P.probability σ i

variable {ρ P σ φ}

theorem ReadoutLaw.target (h : ReadoutLaw ρ P σ φ)
    (ht : ∀ i ∈ G, turn (φ i) = 1) : joint ρ P G = mass P σ G := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i]
  have hk : kernel (2 ^ m) (φ i) = 1 := by
    simp [kernel, ht i hi]
  rw [hk, norm_one, one_pow, mul_one]

theorem ReadoutLaw.success_eq [DecidableEq ι] (h : ReadoutLaw ρ P σ φ)
    (ht : ∀ i ∈ G, turn (φ i) = 1) :
    success ρ = mass P σ G + ∑ i ∈ Gᶜ, P.probability σ i * ‖kernel (2 ^ m) (φ i)‖ ^ 2 := by
  rw [← h.target G ht, ← joint_univ ρ P, joint, joint, ← Finset.sum_add_sum_compl G]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => h i)

/-- End-to-end certificate, allowing a perturbation of the complete joint state. -/
def Certified (out : Density (H ⊗ Memory m)) (P : POVM H ι) (G : Finset ι) (a L η : ℝ) :=
  a - η ≤ success out ∧ success out ≤ a + (1 - a) * L + η ∧
    ∃ hp : 0 < success out, (a - η) / (a + (1 - a) * L + η) ≤ mass P (retained out hp) G

theorem ReadoutLaw.certified (h : ReadoutLaw ρ P σ φ)
    (ht : ∀ i ∈ G, turn (φ i) = 1) {L : ℝ}
    (hl : ∀ i ∉ G, ‖kernel (2 ^ m) (φ i)‖ ^ 2 ≤ L)
    (out : Density (H ⊗ Memory m)) {η : ℝ} (hd : out.traceDistance ρ ≤ η)
    (ha : η < mass P σ G) : Certified out P G (mass P σ G) L η := by
  classical
  have he := h.success_eq G ht
  have hn := Finset.sum_nonneg (s := Gᶜ) fun i _ =>
    mul_nonneg (P.probability_nonneg σ i) (sq_nonneg ‖kernel (2 ^ m) (φ i)‖)
  have hu := Finset.sum_le_sum (s := Gᶜ) fun i hi =>
    mul_le_mul_of_nonneg_left (hl i (Finset.mem_compl.mp hi)) (P.probability_nonneg σ i)
  have hc : ∑ i ∈ Gᶜ, P.probability σ i = 1 - mass P σ G :=
    eq_sub_of_add_eq' ((Finset.sum_add_sum_compl G _).trans (P.sum_probability σ))
  rw [← Finset.sum_mul, hc] at hu
  have hb := (joint_error out P Finset.univ ρ).trans hd
  rw [joint_univ, joint_univ, abs_le] at hb
  have lo : mass P σ G - η ≤ success out := by linarith only [he, hn, hb.1]
  have up : success out ≤ mass P σ G + (1 - mass P σ G) * L + η := by
    unfold mass at *
    linarith only [he, hu, hb.2]
  have hp := (sub_pos.mpr ha).trans_le lo
  refine ⟨lo, up, hp, ?_⟩
  have hj := (joint_error out P G ρ).trans hd
  rw [h.target G ht, joint_eq out P G hp, abs_le] at hj
  apply (div_le_iff₀' (hp.trans_le up)).mpr
  exact le_trans (by unfold mass at *; linarith only [hj.1] :
    mass P σ G - η ≤ success out * mass P (retained out hp) G)
    (mul_le_mul_of_nonneg_right up (Finset.sum_nonneg fun i _ => P.probability_nonneg _ i))

/-- The gap is a distance between phases on the unit circle, excluding aliases. -/
theorem ReadoutLaw.separated (h : ReadoutLaw ρ P σ φ)
    (ht : ∀ i ∈ G, turn (φ i) = 1) {γ : ℝ} (hg : 0 < γ)
    (hs : ∀ i ∉ G, γ ≤ ‖turn (φ i) - 1‖) (ha : 0 < mass P σ G) :
    Certified ρ P G (mass P σ G) ((2 / ((2 ^ m : ℕ) * γ)) ^ 2) 0 := by
  exact h.certified G ht (fun i hi => chord_bound (by positivity) hg (hs i hi))
    ρ (Density.traceDistance_self _).le ha

/-- Exact grid phases succeed with the input target mass and leave no leakage. -/
theorem ReadoutLaw.exact_grid (h : ReadoutLaw ρ P σ φ)
    (ht : ∀ i ∈ G, turn (φ i) = 1)
    (hs : ∀ i ∉ G, turn (φ i) ^ (2 ^ m : ℕ) = 1 ∧ turn (φ i) ≠ 1)
    (ha : 0 < mass P σ G) :
    success ρ = mass P σ G ∧ ∃ hp : 0 < success ρ, mass P (retained ρ hp) G = 1 := by
  have hl (i) (hi : i ∉ G) : ‖kernel (2 ^ m) (φ i)‖ ^ 2 ≤ 0 := by
    rw [kernel_zero_of_grid (hs i hi).1 (hs i hi).2]
    simp
  obtain ⟨lo, up, hp, hcond⟩ := h.certified G ht hl ρ (Density.traceDistance_self _).le ha
  simp only [sub_zero, mul_zero, add_zero, div_self ha.ne'] at lo up hcond
  exact ⟨le_antisymm up lo, hp, le_antisymm ((Finset.sum_le_univ_sum_of_nonneg
    (P.probability_nonneg _)).trans_eq (P.sum_probability _)) hcond⟩

end QuantumProgram.PhaseEstimation.Filter
