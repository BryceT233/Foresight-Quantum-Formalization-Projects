/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/InformationTheory/NoisyChannel.lean: ChannelCode, condErrorProb, maxErrorProb,
IsAchievableRate, channelOpCapacity and the Fano converse use the existing onWord and joint.
ToMathlib/InformationTheory/ChannelExpurgation.lean: exists_channelCode_maxErrorProb_le
becomes exists_expurgated, selecting exactly the requested number of messages.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Classical.MutualInformation
public import FQFP.InformationTheory.CodingBounds

/-! # Classical block codes and the noisy channel converse

Nielsen and Chuang, §12.3, equations (12.66)–(12.67). Decoding is total.
The operational criterion uses the worst message, including repeated codewords.
-/

@[expose] public noncomputable section

open Convexity Finset Real Filter Topology

namespace Qudit

/-- A code for `M` messages using a channel `n` times. -/
structure ChannelCode (I O : Type*) (n M : ℕ) where
  /-- Codeword assigned to a message. -/
  encode : Fin M → Fin n → I
  /-- Joint decoder of the received word. -/
  decode : (Fin n → O) → Fin M

variable {I O : Type*} [Fintype O] {n M : ℕ} (C : MemorylessChannel I O)

namespace ChannelCode

variable (c : ChannelCode I O n M)

/-- Conditional block error for a given message. -/
def error (i : Fin M) : ℝ :=
  ∑ y with c.decode y ≠ i, (C.onWord (c.encode i)).weights y

/-- Worst conditional block error. -/
def maxError : ℝ := ⨆ i, c.error C i

lemma error_nonneg (i : Fin M) : 0 ≤ c.error C i :=
  sum_nonneg fun y _ => (C.onWord (c.encode i)).weights_nonneg y

lemma maxError_nonneg : 0 ≤ c.maxError C := Real.iSup_nonneg (c.error_nonneg C)

/-- Expurgate all but `K` low-error messages. A discarded decoder outcome can
be reassigned arbitrarily without increasing the error of a retained message. -/
theorem exists_expurgated {K : ℕ} (hK : 0 < K) (hM : 2 * K ≤ M) {a : ℝ}
    (hs : ∑ i, c.error C i ≤ a * M) :
    ∃ d : ChannelCode I O n K, d.maxError C ≤ 2 * a := by
  classical
  have ha := nonneg_of_mul_nonneg_left
    ((sum_nonneg fun i _ => c.error_nonneg C i).trans hs)
    (show (0 : ℝ) < M by exact_mod_cast (show 0 < M by lia))
  let s := univ.filter fun i => c.error C i ≤ 2 * a
  have hc : M ≤ 2 * s.card := by
    simpa only [Fintype.card_fin] using InformationTheory.card_le_twice_card_filter
      _ (c.error_nonneg C) ha (by simpa [mul_comm] using hs)
  have hk : K ≤ s.card := by lia
  let e := s.orderEmbOfCardLe hk
  let d := Function.extend e id (fun _ => (⟨0, hK⟩ : Fin K))
  refine ⟨⟨c.encode ∘ e, d ∘ c.decode⟩, Real.iSup_le (fun i => ?_) (by positivity)⟩
  have hi : c.error C (e i) ≤ 2 * a := (mem_filter.mp (s.orderEmbOfCardLe_mem hk i)).2
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_
    (fun y _ _ => (C.onWord (c.encode (e i))).weights_nonneg y)) hi
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _, fun he =>
    (mem_filter.mp hy).2 (show d (c.decode y) = i by rw [he]; exact e.injective.extend_apply ..)⟩

/-- With uniform messages the probability of error is bounded by the largest
conditional error, irrespective of how ties are broken. -/
theorem fanoErrorProb_le_maxError [NeZero M] :
    ((StdSimplex.uniform (Fin M)).joint (fun i => C.onWord (c.encode i))).fanoErrorProb
      c.decode ≤ c.maxError C := by
  let p := StdSimplex.uniform (Fin M)
  let q := p.joint (fun i => C.onWord (c.encode i))
  have he : q.fanoErrorProb c.decode = ∑ i, p.weights i * c.error C i := by
    rw [StdSimplex.fanoErrorProb, ← q.total_of_fintype, Fintype.sum_prod_type, sum_comm,
      ← sum_sub_distrib]
    simp only [error, mul_sum, sum_filter, mul_ite, mul_zero]
    rw [sum_comm (s := (univ : Finset (Fin M)))]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_erase_eq_sub (mem_univ (c.decode y)), ← sum_filter]
    rw [show univ.erase (c.decode y) = univ.filter (fun i => c.decode y ≠ i) by
      ext i
      simp [ne_comm]]
    rfl
  change q.fanoErrorProb c.decode ≤ _
  rw [he]
  calc
    _ ≤ ∑ i, p.weights i * c.maxError C := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (le_ciSup (Set.finite_range (c.error C)).bddAbove i)
        (p.weights_nonneg i)
    _ = _ := by rw [← sum_mul, p.total_of_fintype, one_mul]

/-- Finite-block converse. The additive penalty is one bit. -/
theorem one_sub_maxError_mul_log_le [Fintype I] [NeZero M] :
    (1 - c.maxError C) * log M ≤ log 2 + n * C.capacity := by
  let p := StdSimplex.uniform (Fin M)
  have h := (p.joint (fun i => C.onWord (c.encode i))).one_sub_fanoErrorProb_mul_log_card_le
    c.decode (by simp [p])
  rw [Fintype.card_fin] at h
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (c.fanoErrorProb_le_maxError C) 1)
    (log_natCast_nonneg M)).trans (h.trans (add_le_add le_rfl (C.mutualInfo_onWord_le p c.encode)))

end ChannelCode

namespace MemorylessChannel

/-- A rate in bits per channel use with vanishing maximum block error. -/
def IsAchievableRate (R : ℝ) : Prop :=
  ∃ c : (n : ℕ) → ChannelCode I O n ⌈exp (n * (R * log 2))⌉₊,
    Tendsto (fun n => (c n).maxError C) atTop (𝓝 0)

/-- Supremum of achievable bit rates. -/
def operationalCapacity : ℝ := sSup {R | C.IsAchievableRate R}

/-- The one-message code achieves every nonpositive rate. -/
theorem isAchievableRate_of_nonpos [Nonempty I] {R : ℝ} (h : R ≤ 0) : C.IsAchievableRate R := by
  let c (n : ℕ) : ChannelCode I O n ⌈exp (n * (R * log 2))⌉₊ :=
    ⟨fun _ _ => Classical.arbitrary I, fun _ => ⟨0, Nat.ceil_pos.mpr (exp_pos _)⟩⟩
  refine ⟨c, tendsto_const_nhds.congr fun n => le_antisymm ((c n).maxError_nonneg C) ?_⟩
  have hk : ⌈exp (n * (R * log 2))⌉₊ ≤ 1 := by
    rw [Nat.ceil_le, Nat.cast_one, exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (mul_nonpos_of_nonpos_of_nonneg h (log_pos (by norm_num)).le)
  apply Real.iSup_le _ le_rfl
  intro i
  have he (y) : (c n).decode y = i := Fin.ext (by lia)
  simp [ChannelCode.error, he]

/-- Weak converse for every achievable rate. -/
theorem IsAchievableRate.le_capacity_div [Fintype I] {C : MemorylessChannel I O} {R : ℝ}
    (h : C.IsAchievableRate R) : R ≤ C.capacity / log 2 := by
  obtain ⟨c, hc⟩ := h
  rw [le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))]
  apply InformationTheory.rate_le_of_fano hc
  intro n
  have : NeZero ⌈exp (n * (R * log 2))⌉₊ := ⟨(Nat.ceil_pos.mpr (exp_pos _)).ne'⟩
  exact (c n).one_sub_maxError_mul_log_le C

end MemorylessChannel

end Qudit
