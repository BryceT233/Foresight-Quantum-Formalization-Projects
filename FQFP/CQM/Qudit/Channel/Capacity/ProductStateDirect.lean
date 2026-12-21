/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/ProductStateCodeExpurgation.lean: truncate a code without increasing maximum error.
AxQM/Core/ProductStateAvgAchievable.lean: pass from average error to achievable rates.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Capacity.ProductState

/-! # From finite-block average error to achievable product-state rates

Start with twice the requested number of messages at every positive block length.
Expurgation leaves enough messages to select exactly the requested number. The gap
between the target rate and the exponent in the coding bound absorbs the factor of two.
-/

@[expose] public noncomputable section

open Filter Topology

namespace Qudit

variable {H K : Qudit}

namespace ProductStateCode

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ProductStateCode H K n ι) (Φ : QuantumChannel H K)

/-- Conditional error probabilities have a nonnegative supremum, even for an empty code. -/
lemma maxError_nonneg : 0 ≤ c.maxError Φ := Real.iSup_nonneg (c.error_nonneg Φ)

/-- Retain and relabel messages along an embedding, counting excluded outputs as failures. -/
def subcode (e : κ ↪ ι) : ProductStateCode H K n κ := by
  classical
  exact ⟨fun i => c.encode (e i), c.decode.coarseGrain (fun x => x.bind (Function.partialInv e))⟩

/-- Each retained message has exactly the original conditional error. -/
theorem error_subcode (e : κ ↪ ι) (i : κ) : (c.subcode e).error Φ i = c.error Φ (e i) := by
  classical
  unfold error subcode
  congr 1
  apply POVM.probability_coarseGrain_singleton
  ext x
  cases x with
  | none => simp
  | some j => simpa [eq_comm] using e.injective.isPartialInv i j

/-- Selecting a subcode never increases the worst conditional error. -/
theorem maxError_subcode_le (e : κ ↪ ι) : (c.subcode e).maxError Φ ≤ c.maxError Φ := by
  apply Real.iSup_le _ (c.maxError_nonneg Φ)
  intro i
  rw [error_subcode]
  exact le_ciSup (Set.finite_range (c.error Φ)).bddAbove (e i)

/-- Keep exactly the requested number of messages after expurgation. -/
theorem exists_expurgated_fin {M : ℕ} [Nonempty ι] (hM : 2 * M ≤ Fintype.card ι) :
    ∃ d : ProductStateCode H K n (Fin M), d.maxError Φ ≤ 2 * c.averageError Φ := by
  obtain ⟨s, hs, herr⟩ := c.exists_expurgated Φ
  have hc : Fintype.card (Fin M) ≤ Fintype.card s := by
    rw [Fintype.card_fin, Fintype.card_coe]
    lia
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨_, ((c.restrict s).maxError_subcode_le Φ e).trans herr⟩

end ProductStateCode

namespace QuantumChannel

private lemma exp_message_bound {R : ℝ} (hR : 0 ≤ R) (S : ℝ) (n : ℕ) :
    4 * (↑(2 * ⌈Real.exp (n * R)⌉₊ : ℕ) : ℝ) * Real.exp (-(n : ℝ) * S) ≤
      16 * Real.exp (R - S) ^ n := by
  have ht := Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg n) hR)
  have hc : (⌈Real.exp (n * R)⌉₊ : ℝ) ≤ 2 * Real.exp (n * R) := by
    linarith [(Nat.ceil_lt_add_one (Real.exp_pos (n * R)).le).le]
  rw [← Real.exp_natCast_mul, mul_sub, sub_eq_add_neg, ← neg_mul, Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  push_cast
  linarith

variable (Φ : QuantumChannel H K)
    (h : ∀ S : ℝ, 0 ≤ S → S < Φ.holevoChi → ∃ C : ℝ, ∀ n M : ℕ, 0 < n → 0 < M →
      ∃ c : ProductStateCode H K n (Fin M),
        c.averageError Φ ≤ C / n + 4 * M * Real.exp (-(n : ℝ) * S))

include h in
/-- A finite-block coding bound at every subcritical exponent gives reliable communication
at each nonnegative rate strictly below the single-use Holevo information. -/
theorem achievesProductStateRate_of_averageError_bound
    (R : ℝ) (hR : 0 ≤ R) (hlt : R < Φ.holevoChi) : Φ.AchievesProductStateRate R := by
  obtain ⟨S, hRS, hS⟩ := exists_between hlt
  obtain ⟨C, hC⟩ := h S (hR.trans hRS.le) hS
  have codes (n : ℕ) : ∃ d : ProductStateCode H K n (Fin ⌈Real.exp (n * R)⌉₊), 0 < n →
      d.maxError Φ ≤ 2 * (C / n + 16 * Real.exp (R - S) ^ n) := by
    by_cases hn : 0 < n
    · let M := ⌈Real.exp (n * R)⌉₊
      have hM : 0 < M := Nat.ceil_pos.mpr (Real.exp_pos _)
      have hd : 0 < 2 * M := by positivity
      have : NeZero (2 * M) := ⟨hd.ne'⟩
      obtain ⟨c, hc⟩ := hC n (2 * M) hn hd
      obtain ⟨d, hd'⟩ := c.exists_expurgated_fin Φ (M := M) (by simp)
      refine ⟨d, fun _ => hd'.trans (mul_le_mul_of_nonneg_left (hc.trans ?_) (by norm_num))⟩
      exact add_le_add le_rfl (exp_message_bound hR S n)
    · obtain rfl : n = 0 := by lia
      exact ⟨⟨fun _ => Fin.elim0, (POVM.ofSubmodule ⊥).coarseGrain (fun _ => none)⟩,
        fun h0 => (hn h0).elim⟩
  choose d hd using codes
  refine ⟨d, squeeze_zero' (.of_forall fun n => (d n).maxError_nonneg Φ)
    ((eventually_gt_atTop 0).mono hd) ?_⟩
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (R - S)).le
    (Real.exp_lt_one_iff.mpr (sub_neg.mpr hRS))
  simpa using ((tendsto_const_div_atTop_nhds_zero_nat C).add (ht.const_mul 16)).const_mul 2

include h in
/-- The finite-block coding bound gives the direct inequality for product-state capacity. -/
theorem holevoChi_le_productStateCapacity_of_averageError_bound :
    Φ.holevoChi ≤ Φ.productStateCapacity := by
  by_contra! hlt
  obtain ⟨R, hR, hχ⟩ := exists_between hlt
  have h0 := Φ.zero_le_productStateCapacity.trans hR.le
  exact hR.not_ge (Φ.achievesProductStateRate_of_averageError_bound h R h0 hχ
    |>.le_productStateCapacity)

end QuantumChannel

end Qudit
