/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/InformationTheory/ChannelRandomCoding.lean: channelJointTypicalDecode and
channelRandomCode_expectedAvgError_le become a decoder and a bound for arbitrary tests.
ToMathlib/InformationTheory/ChannelTypicalSequence.lean: sum_fst_channelPairSeqProb
becomes sum_iid_mul_onWord. A single information-density threshold replaces the
three typicality tests in sum_indep_channelTypicalPairs_le.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Classical.ChannelCode
public import FQFP.CQM.Qudit.Classical.Typical

/-! # Random coding with a likelihood threshold

An output is accepted for an input if its conditional weight is at least
`exp (n * S)` times its marginal weight. Independent competitors then have
acceptance probability at most `exp (-n * S)`. For the true pair, the mean
log likelihood ratio is mutual information and Chebyshev bounds the miss rate.
-/

@[expose] public noncomputable section

open Convexity Finset Real

namespace Qudit.MemorylessChannel

variable {I O : Type*} [Fintype I] [Fintype O] {n M : ℕ} (C : MemorylessChannel I O)

open Classical in
private def testCode (T : (Fin n → I) → Finset (Fin n → O)) (m : Fin M)
    (w : Fin M → Fin n → I) : ChannelCode I O n M where
  encode := w
  decode y := if h : ∃ i, y ∈ T (w i) then h.choose else m

omit [Fintype I] in
open Classical in
private lemma testCode_error_le (T : (Fin n → I) → Finset (Fin n → O)) (m : Fin M)
    (w : Fin M → Fin n → I) (i : Fin M) :
    (testCode T m w).error C i ≤
      (∑ y with y ∉ T (w i), (C.onWord (w i)).weights y) +
      ∑ j ∈ univ.erase i, ∑ y ∈ T (w j), (C.onWord (w i)).weights y := by
  classical
  let q := C.onWord (w i)
  have he (j) : ∑ y ∈ T (w j), q.weights y =
      ∑ y, if y ∈ T (w j) then q.weights y else 0 := by
    rw [← sum_filter]
    simp
  change (∑ y with (testCode T m w).decode y ≠ i, q.weights y) ≤
    (∑ y with y ∉ T (w i), q.weights y) + ∑ j ∈ univ.erase i, ∑ y ∈ T (w j), q.weights y
  simp_rw [he]
  rw [sum_comm (s := univ.erase i), sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have hnn (j : Fin M) (_ : j ∈ univ.erase i) :
      0 ≤ if y ∈ T (w j) then q.weights y else 0 := ite_nonneg (q.weights_nonneg y) le_rfl
  by_cases h : (testCode T m w).decode y = i
  · rw [ite_eq_right (not_not.mpr h)]
    exact add_nonneg (ite_nonneg (q.weights_nonneg y) le_rfl) (sum_nonneg hnn)
  rw [ite_eq_left h]
  by_cases hmiss : y ∉ T (w i)
  · rw [ite_eq_left hmiss]
    exact le_add_of_nonneg_right (sum_nonneg hnn)
  rw [ite_eq_right hmiss, zero_add]
  have hy : ∃ j, y ∈ T (w j) := ⟨i, not_not.mp hmiss⟩
  have hj : hy.choose ≠ i := by simpa [testCode, hy] using h
  simpa only [hy.choose_spec, ↓reduceIte] using
    single_le_sum hnn (mem_erase.mpr ⟨hj, mem_univ _⟩)

open Classical in
/-- Random coding for arbitrary acceptance regions. The competing-message
bound is tested against the output of an independent draw. -/
theorem exists_channelCode_of_tests (p : StdSimplex ℝ (Fin n → I))
    (T : (Fin n → I) → Finset (Fin n → O)) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ a, ∑ x, p.weights x * ∑ y ∈ T a, (C.onWord x).weights y ≤ b)
    (hM : 0 < M) :
    ∃ c : ChannelCode I O n M, ∑ i, c.error C i ≤
      ((∑ x, p.weights x * ∑ y with y ∉ T x, (C.onWord x).weights y) + M * b) * M := by
  classical
  let m : Fin M := ⟨0, hM⟩
  let miss x := ∑ y with y ∉ T x, (C.onWord x).weights y
  let g a (x : Fin n → I) := ∑ y ∈ T a, (C.onWord (n := n) x).weights y
  suffices ∃ w, ∑ i, (testCode T m w).error C i ≤
      ((∑ x, p.weights x * miss x) + M * b) * M by
    obtain ⟨w, hw⟩ := this
    exact ⟨_, hw⟩
  apply (p.iid M).exists_sum_le_of_mean_le
  intro i
  refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
    (C.testCode_error_le T m w i) ((p.iid M).weights_nonneg w)).trans ?_
  simp only [mul_add, sum_add_distrib]
  exact add_le_add (p.sum_iid_eval i miss).le (p.mean_competing_le g hb hf i)

variable (p : StdSimplex ℝ I)

/-- Information density on the support of the input-output distribution. -/
def infoDensity (z : I × O) : ℝ :=
  log ((C.row z.1).weights z.2) - log ((C.output p).weights z.2)

/-- The expected information density is the mutual information in nats. -/
theorem sum_infoDensity :
    ∑ z, (p.joint C.row).weights z * C.infoDensity p z = C.mutualInfo p := by
  rw [mutualInfo_eq, StdSimplex.shannonEntropy_eq_sum_mul_neg_log, output,
    StdSimplex.sum_weights_map_mul]
  simp only [infoDensity, output, mul_sub, sum_sub_distrib, mul_neg, sum_neg_distrib,
    StdSimplex.shannonEntropy_eq_sum_mul_neg_log]
  rw [Fintype.sum_prod_type (f := fun z =>
    (p.joint C.row).weights z * log ((C.row z.1).weights z.2))]
  simp only [StdSimplex.weights_joint, mul_assoc, ← mul_sum]
  ring

/-- Independent inputs give independent outputs. -/
theorem sum_iid_mul_onWord (y : Fin n → O) :
    ∑ x, (p.iid n).weights x * (C.onWord x).weights y = ((C.output p).iid n).weights y := by
  simp only [StdSimplex.weights_iid, weights_onWord, weights_output, Fintype.prod_sum,
    prod_mul_distrib]

private def accept (n : ℕ) (S : ℝ) (x : Fin n → I) : Finset (Fin n → O) :=
  univ.filter fun y =>
    ((C.output p).iid n).weights y ≤ (C.onWord x).weights y * exp (-n * S)

private lemma falseAlarm_le (S : ℝ) (a : Fin n → I) :
    ∑ x, (p.iid n).weights x * ∑ y ∈ C.accept p n S a, (C.onWord x).weights y ≤
      exp (-n * S) := by
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [C.sum_iid_mul_onWord p]
  refine (sum_le_sum fun y hy => (mem_filter.mp hy).2).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left (exp_pos _).le
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun y _ _ => (C.onWord a).weights_nonneg y)).trans_eq (C.onWord a).total_of_fintype)

private lemma miss_deviation {S : ℝ} (z : Fin n → I × O)
    (hz : ((p.joint C.row).iid n).weights z ≠ 0)
    (hm : (fun i => (z i).2) ∉ C.accept p n S (fun i => (z i).1)) :
    n * (C.mutualInfo p - S) ≤ |(∑ i, C.infoDensity p (z i)) - n * C.mutualInfo p| := by
  let x i := (z i).1
  let y i := (z i).2
  have hlt : (C.onWord x).weights y * exp (-n * S) < ((C.output p).iid n).weights y := by
    simpa [accept, x, y] using hm
  rw [StdSimplex.weights_iid] at hz
  have hx (i) (_ : i ∈ univ) : (C.row (x i)).weights (y i) ≠ 0 :=
    right_ne_zero_of_mul (show p.weights (x i) * (C.row (x i)).weights (y i) ≠ 0 from
      prod_ne_zero_iff.mp hz i (mem_univ i))
  have hpos : 0 < (C.onWord x).weights y := by
    rw [weights_onWord]
    exact prod_pos fun i hi => lt_of_le_of_ne ((C.row (x i)).weights_nonneg _) (hx i hi).symm
  have hl := log_lt_log (mul_pos hpos (exp_pos _)) hlt
  have hy := (lt_trans (mul_pos hpos (exp_pos _)) hlt).ne'
  rw [StdSimplex.weights_iid] at hy
  rw [log_mul hpos.ne' (exp_pos _).ne', log_exp, weights_onWord, log_prod hx,
    StdSimplex.weights_iid, log_prod (prod_ne_zero_iff.mp hy)] at hl
  apply le_trans _ (neg_le_abs _)
  simp only [infoDensity, sum_sub_distrib]
  unfold x y at hl
  linarith

/-- Single-letter variance of information density, in squared nats. -/
def infoVariance : ℝ :=
  ∑ z, (p.joint C.row).weights z * (C.infoDensity p z - C.mutualInfo p) ^ 2

open Classical in
private lemma miss_le {S : ℝ} (hS : S < C.mutualInfo p) (hn : 0 < n) :
    (∑ x, (p.iid n).weights x *
      ∑ y with y ∉ C.accept p n S x, (C.onWord x).weights y) ≤
        C.infoVariance p / (n * (C.mutualInfo p - S) ^ 2) := by
  classical
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => I) (fun _ => O)
  let s := univ.filter fun z => (e z).2 ∉ C.accept p n S (e z).1
  have h := (p.joint C.row).sum_iid_le_of_deviation _ (C.sum_infoDensity p) hn
    (sub_pos.mpr hS) s (fun z hz hne => C.miss_deviation p z hne (mem_filter.mp hz).2)
  refine le_trans (le_of_eq ?_) h
  unfold s
  rw [sum_filter, ← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply, sum_filter, mul_sum,
    mul_ite, mul_zero, StdSimplex.weights_iid, StdSimplex.weights_joint,
    prod_mul_distrib, weights_onWord]
  rfl

/-- Finite-block random coding with expurgation. The first term bounds missed
detections, the second bounds confusion with a competing message. -/
theorem exists_maxError_le {S : ℝ} (hS : S < C.mutualInfo p) (hn : 0 < n) (hM : 0 < M) :
    ∃ c : ChannelCode I O n M, c.maxError C ≤
      2 * (C.infoVariance p / (n * (C.mutualInfo p - S) ^ 2) +
        (↑(2 * M : ℕ) : ℝ) * exp (-n * S)) := by
  obtain ⟨c, hc⟩ := C.exists_channelCode_of_tests (p.iid n) (C.accept p n S)
    (exp_pos _).le (C.falseAlarm_le p S) (show 0 < 2 * M by positivity)
  exact c.exists_expurgated C hM le_rfl (hc.trans (mul_le_mul_of_nonneg_right
    (add_le_add (C.miss_le p hS hn) le_rfl) (Nat.cast_nonneg _)))

end Qudit.MemorylessChannel
