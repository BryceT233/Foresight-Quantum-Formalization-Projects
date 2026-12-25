/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

/-
the-matter-lab/fqchem @ a4e0da36f74e29b52dd3681a57dc1938bb3d0b36
FQChem/Complexity/LocalHamiltonianVerification.lean
termEffects, acceptance_eq and maximumAcceptance motivate test, acceptance_eq
and maximum_acceptance. We give joint POVMs for mixed inputs and also handle
signed local contractions.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.VQE
public import FQFP.CQM.Qudit.Measurement.Binary
public import FQFP.CQM.Qudit.Measurement.Randomized
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Verification by measuring one uniformly selected local term -/

@[expose] public noncomputable section

open Qudit Convexity
open scoped ComplexOrder

namespace QuantumProgram.LocalHamiltonianVerification

open PauliString PauliString.LocalExpansion

variable {n k m : ℕ} [NeZero m] {H : Qudit}

/-- Given rejection effects, record the term index and the decision. Zero means accept. -/
def test (R : Fin m → Set.Icc (0 : Operator H) 1) : POVM H (Fin m × Fin 2) :=
  POVM.randomized (StdSimplex.uniform _) (fun i =>
    POVM.binary ⟨1 - (R i).val, sub_nonneg.mpr (R i).property.2,
      sub_le_self _ (R i).property.1⟩)

/-- Forget the term index after observing the decision. -/
def acceptance (M : POVM H (Fin m × Fin 2)) (ρ : Density H) : ℝ :=
  ∑ i, M.probability ρ (i, 0)

theorem acceptance_test (R : Fin m → Set.Icc (0 : Operator H) 1) (ρ : Density H) :
    acceptance (test R) ρ = 1 - (∑ i, ρ.expectation (R i).val) / m := by
  unfold acceptance test
  simp only [POVM.probability_randomized, StdSimplex.weights_uniform, Fintype.card_fin,
    ← Finset.mul_sum]
  change (m : ℝ)⁻¹ * ∑ i, ρ.expectation (1 - (R i).val) = _
  simp_rw [Density.expectation_sub, Density.expectation_one]
  rw [Finset.sum_sub_distrib, mul_sub]
  simp [NeZero.ne m, div_eq_inv_mul]

private theorem contraction_le_one (B : Operator H) (hb : IsSelfAdjoint B) (hn : ‖B‖ ≤ 1) :
    B ≤ 1 := by
  by_cases! h : Nontrivial (Operator H)
  · have := le_algebraMap_of_spectrum_le (r := (1 : ℝ)) (a := B)
      (fun r hr => (Real.le_norm_self r).trans ((spectrum.norm_le_norm_of_mem hr).trans hn)) hb
    simpa using this
  · exact le_of_eq (Subsingleton.elim _ _)

theorem half_nonneg {B : Operator H} (hb : 0 ≤ B) : 0 ≤ (1 / 2 : ℝ) • B := by
  rw [← Complex.coe_smul, LinearMap.nonneg_iff_isPositive]
  exact (LinearMap.nonneg_iff_isPositive.mp hb).smul_of_nonneg
    (Complex.zero_le_real.mpr (by norm_num))

variable (T : Fin m → LocalHamiltonianTerm (fun _ : Fin n => Qubit) k)
  (ρ : Density (RegisterSpace n))

omit [NeZero m] in
theorem lifted_bounds (i : Fin m) : -(1 : Operator (RegisterSpace n)) ≤ (T i).lifted ∧
    (T i).lifted ≤ 1 := by
  have hn : ‖(T i).lifted‖ ≤ 1 :=
    (NonUnitalStarAlgHom.norm_apply_le (orderedLift _ (T i).sites) _).trans (T i).norm_le
  have hs : IsSelfAdjoint (T i).lifted := by
    simp only [IsSelfAdjoint, LocalHamiltonianTerm.lifted, ← map_star, (T i).op.prop.star_eq]
  exact ⟨neg_le.mp (contraction_le_one _ hs.neg (by rwa [norm_neg])),
    contraction_le_one _ hs hn⟩

/-- Rejection with probability equal to the selected positive term's expectation. -/
def positiveTest (hp : ∀ i, 0 ≤ (T i).op.val) : POVM (RegisterSpace n) (Fin m × Fin 2) :=
  test fun i => ⟨(T i).lifted, map_nonneg (orderedLift _ (T i).sites) (hp i),
    (lifted_bounds T i).2⟩

theorem acceptance_eq (hp : ∀ i, 0 ≤ (T i).op.val) :
    acceptance (positiveTest T hp) ρ = 1 - (hamiltonian T).expectation ρ / m := by
  rw [positiveTest, acceptance_test, Observable.expectation, hamiltonian, Density.expectation_sum]

/-- Signed terms reject on the effect (I + Hᵢ) / 2. -/
def signedTest : POVM (RegisterSpace n) (Fin m × Fin 2) :=
  test fun i => ⟨(1 / 2 : ℝ) • (1 + (T i).lifted),
    half_nonneg (neg_le_iff_add_nonneg.mp (neg_le.mp (lifted_bounds T i).1)), by
      have hb := half_nonneg (sub_nonneg.mpr (lifted_bounds T i).2)
      rw [← sub_nonneg]
      convert hb using 1
      module⟩

theorem acceptance_signed :
    acceptance (signedTest T) ρ = (1 - (hamiltonian T).expectation ρ / m) / 2 := by
  rw [signedTest, acceptance_test, Observable.expectation, hamiltonian, Density.expectation_sum]
  simp only [Density.expectation_smul, Density.expectation_add, Density.expectation_one,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  field_simp
  ring

/-- A signed energy threshold gives an equivalent acceptance threshold. -/
theorem signed_threshold (u : ℝ) :
    (1 - u / m) / 2 ≤ acceptance (signedTest T) ρ ↔ (hamiltonian T).expectation ρ ≤ u := by
  rw [acceptance_signed, div_le_div_iff_of_pos_right zero_lt_two, sub_le_sub_iff_left,
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (NeZero.pos m))]

/-- Positive local terms have twice the acceptance separation of the signed test. -/
theorem positive_threshold (hp : ∀ i, 0 ≤ (T i).op.val) (u : ℝ) :
    1 - u / m ≤ acceptance (positiveTest T hp) ρ ↔ (hamiltonian T).expectation ρ ≤ u := by
  rw [acceptance_eq, sub_le_sub_iff_left,
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (NeZero.pos m))]

/-- A pure ground state attains the best acceptance over all mixed inputs. -/
theorem maximum_acceptance (hp : ∀ i, 0 ≤ (T i).op.val) {E : ℝ}
    (hE : IsLeast ((hamiltonian T).spectralValues : Set ℝ) E) :
    IsGreatest (Set.range (acceptance (positiveTest T hp))) (1 - E / m) := by
  constructor
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hE.1
    let A := hamiltonian T
    let v : UnitState (RegisterSpace n) := ⟨A.eigenbasis i, A.eigenbasis.inner_eq_one i⟩
    refine ⟨Density.pure v, ?_⟩
    rw [acceptance_eq, Observable.expectation_pure]
    change 1 - (inner ℂ (A.eigenbasis i) (A.val (A.eigenbasis i))).re / m = _
    rw [A.apply_eigenbasis, inner_smul_right, A.eigenbasis.inner_eq_one, mul_one,
      Complex.ofReal_re, hi]
  · rintro _ ⟨σ, rfl⟩
    rw [acceptance_eq]
    exact sub_le_sub le_rfl (div_le_div_of_nonneg_right
      (VQE.ground_le_expectation _ hE σ) (Nat.cast_nonneg _))

end QuantumProgram.LocalHamiltonianVerification
