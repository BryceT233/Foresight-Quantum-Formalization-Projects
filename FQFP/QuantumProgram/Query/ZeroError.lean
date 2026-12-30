/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/BitOracleZeroError.lean and AxQM/NC/Ch6/Exercise6_20.lean:
queryState_amplitude_zeroError_lower_bound and orZeroError_bornProb_query_lower_bound
become zeroError_or. We use the complex amplitude of one certifying outcome.
Any positive probability of recognizing the zero input suffices.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Query.Polynomial
public import FQFP.RingTheory.MvPolynomial.BooleanCube

/-! # The zero-error query lower bound for OR (Nielsen and Chuang, Exercise 6.20) -/

public section

open Qudit

namespace QuantumProgram.Query

/-- An outcome certifying the all-zero input requires at least one query per input bit.
Other outcomes can include an inconclusive answer. -/
theorem zeroError_or {H : Qudit} {ι W : Type} [Fintype ι] [Fintype W]
    (b : OrthonormalBasis (ι × Bool × W) ℂ H.state)
    (ψ : UnitState H) (U : ℕ → H.state ≃ₗᵢ[ℂ] H.state) (k : ℕ)
    (A : Finset (ι × Bool × W))
    (never : ∀ x : ι → Bool, (∃ i, x i = true) →
      (∑ j ∈ A, (POVM.ofBasis b).probability (Density.pure (run ψ U (bitOracle b x) k)) j) = 0)
    (accept : 0 < ∑ j ∈ A, (POVM.ofBasis b).probability
      (Density.pure (run ψ U (bitOracle b (fun _ => false)) k)) j) :
    Fintype.card ι ≤ k := by
  obtain ⟨j, hj, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero accept.ne'
  obtain ⟨p, hp, he⟩ := complex_amplitude_polynomial b ψ U k j
  refine le_trans (MvPolynomial.card_le_totalDegree_of_vanish ?_ ?_) hp
  · intro x hx
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      (POVM.ofBasis b).probability_nonneg (Density.pure (run ψ U (bitOracle b x) k)) i)).mp
      (never x hx) j hj
    rw [POVM.probability_ofBasis_pure] at hzero
    rw [he]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  · have hz := he (fun _ => false)
    simp only [Bool.false_eq_true, ↓reduceIte] at hz
    rw [hz]
    intro hzero
    rw [POVM.probability_ofBasis_pure, hzero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
    exact h rfl

end QuantumProgram.Query
