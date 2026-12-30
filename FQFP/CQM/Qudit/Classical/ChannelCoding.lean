/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/InformationTheory/ChannelAchievability.lean: isAchievableRate_of_lt_channelMutualInfo
becomes isAchievableRate_of_lt_mutualInfo, using doubled codebooks and expurgation.
ToMathlib/InformationTheory/ChannelCodingTheorem.lean: channelOpCapacity_eq_channelCapacity_div
becomes operationalCapacity_eq_capacity_div, with the same conversion from nats to bits.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Classical.RandomCoding

/-! # Shannon's noisy channel coding theorem

Nielsen and Chuang, Theorem 12.7. For every finite nonempty input alphabet,
the supremum of rates with vanishing maximum block error equals the maximum
single-use mutual information in bits. The channel determines a nonempty output
alphabet as soon as it has one input.
-/

@[expose] public noncomputable section

open Convexity Real Filter Topology

namespace Qudit.MemorylessChannel

variable {I O : Type*} [Fintype I] [Fintype O] (C : MemorylessChannel I O)

/-- Each input law achieves all bit rates strictly below its mutual information in bits. -/
theorem isAchievableRate_of_lt_mutualInfo (p : StdSimplex ℝ I) {R : ℝ}
    (h : R * log 2 < C.mutualInfo p) : C.IsAchievableRate R := by
  have := p.nonempty
  rcases le_or_gt R 0 with hR | hR
  · exact C.isAchievableRate_of_nonpos hR
  let r := R * log 2
  have hr : 0 ≤ r := mul_nonneg hR.le (log_pos (by norm_num)).le
  obtain ⟨S, hrS, hS⟩ := exists_between h
  have codes (n : ℕ) : ∃ c : ChannelCode I O n ⌈exp (n * r)⌉₊, 0 < n →
      c.maxError C ≤ 2 * (C.infoVariance p / (n * (C.mutualInfo p - S) ^ 2) +
        4 * exp (r - S) ^ n) := by
    have hm : 0 < ⌈exp (n * r)⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
    by_cases hn : 0 < n
    · obtain ⟨c, hc⟩ := C.exists_maxError_le p hS hn hm
      exact ⟨c, fun _ => hc.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (InformationTheory.exp_message_bound hr S n)) (by norm_num))⟩
    · exact ⟨⟨fun _ _ => Classical.arbitrary I, fun _ => ⟨0, hm⟩⟩, fun h₀ => (hn h₀).elim⟩
  choose c hc using codes
  refine ⟨c, squeeze_zero' (.of_forall fun n => (c n).maxError_nonneg C)
    ((eventually_gt_atTop 0).mono hc) ?_⟩
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (r - S)).le
    (exp_lt_one_iff.mpr (sub_neg.mpr hrS))
  have hv := ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (pow_pos (sub_pos.mpr hS) 2)).const_div_atTop (C.infoVariance p)
  simpa using (hv.add (ht.const_mul 4)).const_mul 2

variable [Nonempty I]

/-- Every rate strictly below information capacity in bits is achievable. -/
theorem isAchievableRate_of_lt_capacity_div {R : ℝ} (h : R < C.capacity / log 2) :
    C.IsAchievableRate R := by
  obtain ⟨p, hp⟩ := C.exists_mutualInfo_eq_capacity
  apply C.isAchievableRate_of_lt_mutualInfo p
  rw [hp]
  exact (lt_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mp h

/-- Shannon's channel coding theorem with maximum error and rates in bits per use. -/
theorem operationalCapacity_eq_capacity_div : C.operationalCapacity = C.capacity / log 2 := by
  have hb : ∀ R, C.IsAchievableRate R → R ≤ C.capacity / log 2 :=
    fun _ h => h.le_capacity_div
  refine le_antisymm (csSup_le ⟨0, C.isAchievableRate_of_nonpos le_rfl⟩ hb) ?_
  exact le_of_forall_lt_imp_le_of_dense fun R hR =>
    le_csSup ⟨_, fun _ h => hb _ h⟩ (show C.IsAchievableRate R from
      C.isAchievableRate_of_lt_capacity_div hR)

end Qudit.MemorylessChannel
