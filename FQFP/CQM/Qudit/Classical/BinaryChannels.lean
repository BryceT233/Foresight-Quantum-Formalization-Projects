/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/InformationTheory/BinaryChannels.lean: erasureChannel and bscChannel become
erasure and binarySymmetric. The erasure formulas allow any finite alphabet.
The capacity formulas, erasureChannel_capacity_gt_bsc and its counterexample at one
are stated here for operational rates in bits.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Classical.ChannelCoding
import Mathlib.Tactic.FinCases

/-! # Erasures and binary symmetric noise

Nielsen and Chuang, Exercise 12.9. The erasure flag is distinct from every
transmitted symbol. The strict comparison requires a restriction on the noise.
-/

@[expose] public noncomputable section

open Convexity Real Finset

namespace Qudit.MemorylessChannel

variable {I : Type*} [Fintype I] (r : Set.Icc (0 : ℝ) 1)

/-- The symbol is erased with probability `r`, otherwise it is delivered intact. -/
def erasure (I : Type*) [Fintype I] : MemorylessChannel I (Option I) :=
  ⟨fun i => .duple none (some i) r.property.1 (sub_nonneg.mpr r.property.2)
    (add_sub_cancel ..)⟩

/-- An independent erasure preserves a fraction `1 - r` of the input entropy. -/
theorem mutualInfo_erasure (p : StdSimplex ℝ I) :
    (erasure r I).mutualInfo p = (1 - (r : ℝ)) * p.shannonEntropy := by
  classical
  have hn (i : I) : ((erasure r I).row i).weights none = r := by simp [erasure]
  have hs (i j : I) : ((erasure r I).row i).weights (some j) =
      if i = j then 1 - (r : ℝ) else 0 := by
    by_cases h : i = j <;> simp [erasure, h]
  have he (i : I) : ((erasure r I).row i).shannonEntropy = binEntropy r := by
    rw [StdSimplex.shannonEntropy, Fintype.sum_option, hn,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp [hs, apply_ite negMulLog]
  rw [mutualInfo_eq]
  simp only [he, ← sum_mul, StdSimplex.total_of_fintype, one_mul]
  rw [StdSimplex.shannonEntropy, Fintype.sum_option]
  simp only [weights_output, hn, hs, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
    negMulLog_mul, sum_add_distrib, ← mul_sum, ← sum_mul, StdSimplex.total_of_fintype,
    one_mul, StdSimplex.shannonEntropy, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- The uniform prior attains the capacity of an erasure channel. -/
theorem capacity_erasure (I : Type*) [Fintype I] [Nonempty I] :
    (erasure r I).capacity = (1 - (r : ℝ)) * log (Fintype.card I) := by
  apply le_antisymm
  · apply ciSup_le
    intro p
    rw [mutualInfo_erasure]
    exact mul_le_mul_of_nonneg_left p.shannonEntropy_le_log_card (sub_nonneg.mpr r.property.2)
  · have h := (erasure r I).mutualInfo_le_capacity (.uniform I)
    rwa [mutualInfo_erasure,
      StdSimplex.shannonEntropy_eq_log_card_of_uniform _ StdSimplex.weights_uniform] at h

/-- Capacity of the binary erasure channel in bits per use. -/
theorem operationalCapacity_binaryErasure :
    (erasure r (Fin 2)).operationalCapacity = 1 - (r : ℝ) := by
  rw [operationalCapacity_eq_capacity_div, capacity_erasure, Fintype.card_fin, Nat.cast_ofNat,
    mul_div_cancel_right₀ _ (log_pos one_lt_two).ne']

/-- Flip the input bit with probability `r`, including deterministic inversion at one. -/
def binarySymmetric : MemorylessChannel (Fin 2) (Fin 2) :=
  ⟨fun i => .ofWeights (fun j => if i = j then 1 - (r : ℝ) else r)
    (fun _ => ite_nonneg (sub_nonneg.mpr r.property.2) r.property.1)
    (by fin_cases i <;> simp [Fin.sum_univ_two])⟩

/-- Binary symmetric noise subtracts the binary entropy from the output entropy. -/
theorem mutualInfo_binarySymmetric (p : StdSimplex ℝ (Fin 2)) :
    (binarySymmetric r).mutualInfo p =
      ((binarySymmetric r).output p).shannonEntropy - binEntropy r := by
  have he (i) : ((binarySymmetric r).row i).shannonEntropy = binEntropy r := by
    rw [StdSimplex.shannonEntropy, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    fin_cases i <;> simp [binarySymmetric, Fin.sum_univ_two, add_comm]
  rw [mutualInfo_eq]
  simp only [he, ← sum_mul, StdSimplex.total_of_fintype, one_mul]

/-- Capacity of the binary symmetric channel in nats per use. -/
theorem capacity_binarySymmetric : (binarySymmetric r).capacity = log 2 - binEntropy r := by
  apply le_antisymm
  · apply ciSup_le
    intro p
    rw [mutualInfo_binarySymmetric]
    apply sub_le_sub _ le_rfl
    simpa using ((binarySymmetric r).output p).shannonEntropy_le_log_card
  · have h := (binarySymmetric r).mutualInfo_le_capacity (.uniform (Fin 2))
    have hu (i : Fin 2) : ((binarySymmetric r).output (.uniform (Fin 2))).weights i =
        (Fintype.card (Fin 2) : ℝ)⁻¹ := by
      fin_cases i <;> simp [weights_output, binarySymmetric, Fin.sum_univ_two] <;> ring
    rw [mutualInfo_binarySymmetric, StdSimplex.shannonEntropy_eq_log_card_of_uniform _ hu] at h
    simpa using h

/-- Capacity of the binary symmetric channel in bits per use. -/
theorem operationalCapacity_binarySymmetric :
    (binarySymmetric r).operationalCapacity = 1 - binEntropy r / log 2 := by
  rw [operationalCapacity_eq_capacity_div, capacity_binarySymmetric, sub_div,
    div_self (log_pos one_lt_two).ne']

/-- In the usual crossover range, flagged erasures permit strictly higher bit rates. -/
theorem operationalCapacity_binarySymmetric_lt_erasure (h₀ : 0 < (r : ℝ))
    (h : (r : ℝ) ≤ 1 / 2) :
    (binarySymmetric r).operationalCapacity < (erasure r (Fin 2)).operationalCapacity := by
  rw [operationalCapacity_binarySymmetric, operationalCapacity_binaryErasure, sub_lt_sub_iff_left,
    lt_div_iff₀ (log_pos one_lt_two), binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hr : (r : ℝ) < 1 := by linarith
  have ht := log_nonpos (show 0 ≤ 2 * (r : ℝ) by positivity) (by linarith)
  rw [log_mul (by norm_num) h₀.ne'] at ht
  have hl := log_neg (sub_pos.mpr hr) (sub_lt_self 1 h₀)
  unfold negMulLog
  nlinarith [mul_nonpos_of_nonneg_of_nonpos h₀.le ht,
    mul_neg_of_pos_of_neg (sub_pos.mpr hr) hl]

/-- Counterexample to the unrestricted comparison in Exercise 12.9.
At probability one the flip is invertible and erasure destroys every bit. -/
theorem operationalCapacity_erasure_lt_binarySymmetric_one :
    (erasure ⟨1, zero_le_one, le_rfl⟩ (Fin 2)).operationalCapacity <
      (binarySymmetric ⟨1, zero_le_one, le_rfl⟩).operationalCapacity := by
  simp [operationalCapacity_binaryErasure, operationalCapacity_binarySymmetric]

end Qudit.MemorylessChannel
