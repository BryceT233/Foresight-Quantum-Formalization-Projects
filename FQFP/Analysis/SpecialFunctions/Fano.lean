/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/InformationTheory/Fano.lean: finite-alphabet decoding and entropy bounds.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.SpecialFunctions.Entropy
public import FQFP.Geometry.Convex.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # Fano's inequality for finite distributions

The first coordinate is the hidden symbol and the second is the observation. Entropies
are in nats. The joint law need not have full support.
-/

@[expose] public noncomputable section

open Real

namespace Convexity.StdSimplex

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
/-- Probability of an observation, summed over the hidden symbol. -/
theorem weights_map_snd [Finite κ] (p : StdSimplex ℝ (ι × κ)) (j : κ) :
    (p.map Prod.snd).weights j = ∑ i, p.weights (i, j) := by
  classical
  let := Fintype.ofFinite κ
  simp [weights_map, Finsupp.mapDomain_apply, Finsupp.sum_fintype, Finsupp.single_apply,
    Fintype.sum_prod_type]

/-- Entropy of the first symbol conditional on the second. -/
def conditionalEntropy (p : StdSimplex ℝ (ι × κ)) : ℝ :=
  p.shannonEntropy - (p.map Prod.snd).shannonEntropy

/-- Mutual information of the two coordinates of a finite joint distribution. -/
def mutualInfo (p : StdSimplex ℝ (ι × κ)) : ℝ :=
  (p.map Prod.fst).shannonEntropy - p.conditionalEntropy

/-- Joint distribution of an input and the output sampled conditionally on that input. -/
def joint (w : StdSimplex ℝ ι) (W : ι → StdSimplex ℝ κ) : StdSimplex ℝ (ι × κ) :=
  ofWeights (fun x => w.weights x.1 * (W x.1).weights x.2)
    (fun x => mul_nonneg (w.weights_nonneg x.1) ((W x.1).weights_nonneg x.2))
    (by simp [Fintype.sum_prod_type, ← Finset.mul_sum])

/-- The probability of a pair is the prior times the conditional probability. -/
@[simp] theorem weights_joint (w : StdSimplex ℝ ι) (W : ι → StdSimplex ℝ κ) (x : ι × κ) :
    (w.joint W).weights x = w.weights x.1 * (W x.1).weights x.2 := rfl

/-- The input marginal of the joint law is the prior. -/
@[simp] theorem map_fst_joint (w : StdSimplex ℝ ι) (W : ι → StdSimplex ℝ κ) :
    (w.joint W).map Prod.fst = w := by
  classical
  ext i
  simp [weights_map, Finsupp.mapDomain_apply, Finsupp.sum_fintype, Finsupp.single_apply,
    Fintype.sum_prod_type, ← Finset.mul_sum]

/-- Chain rule for a joint law given by a prior and conditional distributions. -/
theorem shannonEntropy_joint (w : StdSimplex ℝ ι) (W : ι → StdSimplex ℝ κ) :
    (w.joint W).shannonEntropy =
      w.shannonEntropy + ∑ i, w.weights i * (W i).shannonEntropy := by
  simp only [shannonEntropy, Fintype.sum_prod_type, weights_joint, negMulLog_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, total_of_fintype, one_mul]

/-- Mutual information as the reduction in output entropy given the input. -/
theorem mutualInfo_joint (w : StdSimplex ℝ ι) (W : ι → StdSimplex ℝ κ) :
    (w.joint W).mutualInfo = ((w.joint W).map Prod.snd).shannonEntropy -
      ∑ i, w.weights i * (W i).shannonEntropy := by
  rw [mutualInfo, conditionalEntropy, map_fst_joint, shannonEntropy_joint]
  ring

variable (p : StdSimplex ℝ (ι × κ)) (g : κ → ι)

/-- Probability that the estimate from the observed coordinate is incorrect. -/
def fanoErrorProb : ℝ := 1 - ∑ j, p.weights (g j, j)

omit [Fintype ι] [Fintype κ] in
private lemma correct_le_marginal [Finite ι] [Finite κ] (j : κ) :
    p.weights (g j, j) ≤ (p.map Prod.snd).weights j := by
  let := Fintype.ofFinite ι
  rw [weights_map_snd]
  exact Finset.single_le_sum (f := fun i => p.weights (i, j))
    (fun i _ => p.weights_nonneg _) (Finset.mem_univ (g j))

omit [Fintype ι] in
theorem fanoErrorProb_nonneg [Finite ι] : 0 ≤ p.fanoErrorProb g :=
  sub_nonneg.mpr ((Finset.sum_le_sum fun j _ => correct_le_marginal p g j).trans_eq
    (p.map Prod.snd).total_of_fintype)

omit [Fintype ι] in
theorem fanoErrorProb_le_one : p.fanoErrorProb g ≤ 1 :=
  sub_le_self _ (Finset.sum_nonneg fun _ _ => p.weights_nonneg _)

omit [Fintype ι] in
private lemma sum_negMulLog_le (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s, negMulLog (f i) ≤
      negMulLog (∑ i ∈ s, f i) + (∑ i ∈ s, f i) * log s.card := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hj := concaveOn_negMulLog.le_map_sum
    (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := f) (fun _ _ => (inv_pos.mpr hn).le)
    (by simp [hn.ne']) (fun i _ => hf i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr hn)).mp
  refine hj.trans_eq ?_
  rw [negMulLog_mul, negMulLog, log_inv]
  ring

private lemma mul_correct_ratio {u b : ℝ} (hb : 0 ≤ b) (h : b ≤ u) :
    u * (b / u) = b := by
  by_cases hu : u = 0
  · rw [hu, le_antisymm (h.trans_eq hu) hb, zero_mul]
  exact mul_div_cancel₀ _ hu

omit [Fintype κ] in
private lemma column_entropy_le [Finite κ] (j : κ) :
    let u := (p.map Prod.snd).weights j
    let b := p.weights (g j, j)
    ∑ i, negMulLog (p.weights (i, j)) ≤ negMulLog u + u * binEntropy (b / u) +
      (u - b) * log (Fintype.card ι - 1 : ℕ) := by
  classical
  intro u b
  have hm := Finset.mem_univ (g j)
  have he := sum_negMulLog_le (Finset.univ.erase (g j)) (fun i => p.weights (i, j))
    (fun _ => p.weights_nonneg _)
  rw [Finset.sum_erase_eq_sub (f := fun i => p.weights (i, j)) hm, ← weights_map_snd,
    Finset.card_erase_of_mem hm,
    Finset.card_univ] at he
  have hq : u * (b / u) = b := mul_correct_ratio (p.weights_nonneg _) (correct_le_marginal p g j)
  rw [← Finset.add_sum_erase _ _ hm]
  refine (add_le_add le_rfl he).trans_eq ?_
  rw [← add_assoc]
  congr 1
  change negMulLog b + negMulLog (u - b) = _
  calc
    _ = negMulLog (u * (b / u)) + negMulLog (u * (1 - b / u)) := by
      rw [mul_sub, mul_one, hq]
    _ = _ := by
      rw [negMulLog_mul, negMulLog_mul, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      ring

/-- Fano's inequality. For a singleton alphabet the probability of error is zero
and the term involving the logarithm vanishes. -/
theorem conditionalEntropy_le_binEntropy_add_mul_log :
    p.conditionalEntropy ≤ binEntropy (p.fanoErrorProb g) +
      p.fanoErrorProb g * log (Fintype.card ι - 1 : ℕ) := by
  let u := (p.map Prod.snd).weights
  let b (j : κ) := p.weights (g j, j)
  have hu : ∑ j, u j = 1 := (p.map Prod.snd).total_of_fintype
  have hq (j : κ) : b j / u j ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (p.weights_nonneg _) ((p.map Prod.snd).weights_nonneg j), ?_⟩
    by_cases h : u j = 0
    · simp [h]
    exact (div_le_one (lt_of_le_of_ne ((p.map Prod.snd).weights_nonneg j) (Ne.symm h))).mpr
      (correct_le_marginal p g j)
  have hj := strictConcave_binEntropy.concaveOn.le_map_sum
    (w := fun j => u j) (p := fun j => b j / u j)
    (fun j _ => (p.map Prod.snd).weights_nonneg j) hu (fun j _ => hq j)
  have hb (j : κ) : u j * (b j / u j) = b j :=
    mul_correct_ratio (p.weights_nonneg _) (correct_le_marginal p g j)
  simp only [smul_eq_mul, hb] at hj
  rw [conditionalEntropy, shannonEntropy, Fintype.sum_prod_type, Finset.sum_comm,
    fanoErrorProb, binEntropy_one_sub, sub_le_iff_le_add, add_comm _ (shannonEntropy _)]
  refine (Finset.sum_le_sum (fun j _ => column_entropy_le p g j)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    total_of_fintype, add_assoc]
  exact add_le_add le_rfl (add_le_add hj le_rfl)

/-- With a uniform prior, the probability of correct decoding times the log alphabet
size is at most the mutual information plus one bit (in nats). -/
theorem one_sub_fanoErrorProb_mul_log_card_le
    (h : ∀ i, (p.map Prod.fst).weights i = (Fintype.card ι : ℝ)⁻¹) :
    (1 - p.fanoErrorProb g) * log (Fintype.card ι) ≤ log 2 + p.mutualInfo := by
  have hl : log (Fintype.card ι - 1 : ℕ) ≤ log (Fintype.card ι) := by
    by_cases hz : Fintype.card ι - 1 = 0
    · simp [hz, log_natCast_nonneg]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.sub_le _ _)
  have he := (p.conditionalEntropy_le_binEntropy_add_mul_log g).trans
    (add_le_add binEntropy_le_log_two (mul_le_mul_of_nonneg_left hl (p.fanoErrorProb_nonneg g)))
  rw [mutualInfo, shannonEntropy_eq_log_card_of_uniform _ h]
  linarith

/-- Fano's success bound with a separate failure outcome. Assigning any fixed guess
to a failure can only increase the chance of success. -/
theorem sum_correct_mul_log_card_le (q : StdSimplex ℝ (ι × Option ι))
    (h : ∀ i, (q.map Prod.fst).weights i = (Fintype.card ι : ℝ)⁻¹) :
    (∑ i, q.weights (i, some i)) * log (Fintype.card ι) ≤ log 2 + q.mutualInfo := by
  obtain ⟨i₀⟩ := (q.map Prod.fst).nonempty
  let guess := fun o : Option ι => o.getD i₀
  refine le_trans ?_ (q.one_sub_fanoErrorProb_mul_log_card_le guess h)
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg _)
  rw [fanoErrorProb, sub_sub_cancel, Fintype.sum_option]
  exact le_add_of_nonneg_left (q.weights_nonneg _)

end Convexity.StdSimplex
