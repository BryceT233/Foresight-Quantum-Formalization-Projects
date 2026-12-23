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
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Data.Finsupp.Prod

/-! # Fano's inequality for finite distributions

The first coordinate is the hidden symbol and the second is the observation. Entropies
are in nats. The joint law need not have full support.
-/

@[expose] public noncomputable section

open Real

private lemma mul_correct_ratio {u b : ℝ} (hb : 0 ≤ b) (h : b ≤ u) :
    u * (b / u) = b :=
  mul_div_cancel_of_imp' fun hu => le_antisymm (h.trans_eq hu) hb

/-- Split off one symbol from a finite family of nonnegative weights. The remaining
mass contributes at most its mass times the log of the remaining alphabet size,
in addition to the entropy of the binary split. The total mass may be zero. -/
theorem Real.sum_negMulLog_le_binEntropy_add_mul_log {ι : Type*} [Fintype ι]
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ι) :
    let u := ∑ j, x j
    ∑ j, negMulLog (x j) ≤ negMulLog u + u * binEntropy (x i / u) +
      (u - x i) * log (Fintype.card ι - 1 : ℕ) := by
  classical
  intro u
  have hi := Finset.mem_univ i
  have he := Real.sum_negMulLog_le (s := Finset.univ.erase i) (x := x) (fun j _ => hx j)
  rw [Finset.sum_erase_eq_sub (f := x) hi, Finset.card_erase_of_mem hi, Finset.card_univ] at he
  have hq : u * (x i / u) = x i :=
    mul_correct_ratio (hx i) (Finset.single_le_sum (fun j _ => hx j) hi)
  rw [← Finset.add_sum_erase _ _ hi]
  refine (add_le_add le_rfl he).trans_eq ?_
  rw [← add_assoc]
  congr 1
  calc
    negMulLog (x i) + negMulLog (u - x i) =
        negMulLog (u * (x i / u)) + negMulLog (u * (1 - x i / u)) := by
      rw [mul_sub, mul_one, hq]
    _ = _ := by
      rw [negMulLog_mul, negMulLog_mul, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      ring

namespace Convexity.StdSimplex

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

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
  ext i
  simp [weights_map, Finsupp.mapDomain_fst_apply, ← Finset.mul_sum]

/-- Chain rule for a joint law given by a prior and conditional distributions. -/
theorem shannonEntropy_joint (w : StdSimplex ℝ ι) (W : ι → StdSimplex ℝ κ) :
    (w.joint W).shannonEntropy =
      w.shannonEntropy + ∑ i, w.weights i * (W i).shannonEntropy :=
  w.sum_negMulLog_joint W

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
private lemma correct_le_marginal [Finite ι] (j : κ) :
    p.weights (g j, j) ≤ (p.map Prod.snd).weights j := by
  let := Fintype.ofFinite ι
  rw [weights_map, Finsupp.mapDomain_snd_apply]
  exact Finset.single_le_sum (f := fun i => p.weights (i, j))
    (fun i _ => p.weights_nonneg _) (Finset.mem_univ (g j))

omit [Fintype ι] in
theorem fanoErrorProb_nonneg [Finite ι] : 0 ≤ p.fanoErrorProb g :=
  sub_nonneg.mpr ((Finset.sum_le_sum fun j _ => correct_le_marginal p g j).trans_eq
    (p.map Prod.snd).total_of_fintype)

omit [Fintype ι] in
theorem fanoErrorProb_le_one : p.fanoErrorProb g ≤ 1 :=
  sub_le_self _ (Finset.sum_nonneg fun _ _ => p.weights_nonneg _)

/-- Fano's inequality. For a singleton alphabet the probability of error is zero
and the term involving the logarithm vanishes. -/
theorem conditionalEntropy_le_binEntropy_add_mul_log :
    p.conditionalEntropy ≤ binEntropy (p.fanoErrorProb g) +
      p.fanoErrorProb g * log (Fintype.card ι - 1 : ℕ) := by
  let u := (p.map Prod.snd).weights
  let b (j : κ) := p.weights (g j, j)
  have hu : ∑ j, u j = 1 := (p.map Prod.snd).total_of_fintype
  have hq (j : κ) : b j / u j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (p.weights_nonneg _) ((p.map Prod.snd).weights_nonneg j),
      div_le_one_of_le₀ (correct_le_marginal p g j) ((p.map Prod.snd).weights_nonneg j)⟩
  have hj := strictConcave_binEntropy.concaveOn.le_map_sum
    (w := fun j => u j) (p := fun j => b j / u j)
    (fun j _ => (p.map Prod.snd).weights_nonneg j) hu (fun j _ => hq j)
  have hb (j : κ) : u j * (b j / u j) = b j :=
    mul_correct_ratio (p.weights_nonneg _) (correct_le_marginal p g j)
  simp only [smul_eq_mul, hb] at hj
  rw [conditionalEntropy, shannonEntropy, Fintype.sum_prod_type, Finset.sum_comm,
    fanoErrorProb, binEntropy_one_sub, sub_le_iff_le_add, add_comm _ (shannonEntropy _)]
  have hcol (j : κ) := Real.sum_negMulLog_le_binEntropy_add_mul_log
    (x := fun i => p.weights (i, j)) (fun _ => p.weights_nonneg _) (g j)
  simp only [← Finsupp.mapDomain_snd_apply, ← weights_map] at hcol
  refine (Finset.sum_le_sum (fun j _ => hcol j)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    total_of_fintype, add_assoc]
  exact add_le_add le_rfl (add_le_add hj le_rfl)

/-- With a uniform prior, the probability of correct decoding times the log alphabet
size is at most the mutual information plus one bit (in nats). -/
theorem one_sub_fanoErrorProb_mul_log_card_le
    (h : ∀ i, (p.map Prod.fst).weights i = (Fintype.card ι : ℝ)⁻¹) :
    (1 - p.fanoErrorProb g) * log (Fintype.card ι) ≤ log 2 + p.mutualInfo := by
  have hl := log_natCast_le_log_natCast (Nat.sub_le (Fintype.card ι) 1)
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
