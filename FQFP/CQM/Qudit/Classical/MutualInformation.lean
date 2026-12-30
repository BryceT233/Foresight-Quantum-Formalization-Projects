/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/SpecialFunctions/EntropySubadditive.lean: sum_law_mul and
entropy_le_sum_entropy_proj correspond to sum_weights_map_mul and shannonEntropy_le_sum_map.
ToMathlib/InformationTheory/NoisyChannel.lean: channelOutput, channelMutualInfo,
channelCapacity and channelMutualInfo_channelSeqProb_le are adapted to MemorylessChannel
and StdSimplex. The block bound works directly with a distribution over messages.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Classical.Channel
public import FQFP.Analysis.SpecialFunctions.Fano
import FQFP.Analysis.SpecialFunctions.RelativeEntropy
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Order.Compact
import TauCeti.Data.Finsupp.Prod

/-! # Mutual information and capacity of a discrete memoryless channel

Information is measured in nats. The input to a block may have arbitrary
correlations, even when different messages encode to the same word.
-/

@[expose] public noncomputable section

open Convexity Real Finset

variable {I O A : Type*} [Fintype O] {n : ℕ}

namespace Convexity.StdSimplex

/-- Evaluate a statistic of a pushforward on the original alphabet. -/
lemma sum_weights_map_mul [Fintype I] (p : StdSimplex ℝ I) (f : I → O) (g : O → ℝ) :
    ∑ y, (p.map f).weights y * g y = ∑ x, p.weights x * g (f x) := by
  rw [weights_map,
    ← Finsupp.sum_fintype (p.weights.mapDomain f) (fun y w => w * g y) (fun _ => zero_mul _),
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul ..),
    Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]

omit [Fintype O] in
/-- A point has at most the mass of its image. -/
lemma weights_le_map [Finite I] [Finite O] (p : StdSimplex ℝ I) (f : I → O) (x : I) :
    p.weights x ≤ (p.map f).weights (f x) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite O
  have h := p.sum_weights_map_mul f (fun y => if y = f x then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at h
  rw [h]
  simpa using single_le_sum (s := univ) (f := fun z => if f z = f x then p.weights z else 0)
    (fun z _ => ite_nonneg (p.weights_nonneg _) le_rfl) (mem_univ x)

end Convexity.StdSimplex

namespace Qudit.MemorylessChannel

variable (C : MemorylessChannel I O)

/-- Each symbol of an output word has the corresponding channel row as its law. -/
lemma sum_onWord_eval (x : Fin n → I) (i : Fin n) (f : O → ℝ) :
    ∑ y, (C.onWord x).weights y * f (y i) = ∑ a, (C.row (x i)).weights a * f a := by
  have h := Fintype.prod_sum (fun j a => (C.row (x j)).weights a * if j = i then f a else 1)
  rw [prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h
  simp only [prod_mul_distrib] at h
  simpa using h.symm

/-- Expected log weight of an independent product under a law supported on it. -/
lemma sum_log_onWord (x : Fin n → I) (p : StdSimplex ℝ (Fin n → O))
    (h : ∀ y, p.weights y ≠ 0 → (C.onWord x).weights y ≠ 0) :
    ∑ y, p.weights y * -log ((C.onWord x).weights y) =
      ∑ i, ∑ y, p.weights y * -log ((C.row (x i)).weights (y i)) := by
  rw [sum_comm (s := (univ : Finset (Fin n)))]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : p.weights y = 0
  · simp [hy]
  have hh := h y hy
  rw [weights_onWord] at hh
  rw [weights_onWord, log_prod (prod_ne_zero_iff.mp hh), ← sum_neg_distrib, mul_sum]

/-- Entropy adds over independent channel uses conditional on a fixed input word. -/
theorem shannonEntropy_onWord (x : Fin n → I) :
    (C.onWord x).shannonEntropy = ∑ i, (C.row (x i)).shannonEntropy := by
  rw [StdSimplex.shannonEntropy_eq_sum_mul_neg_log, C.sum_log_onWord x _ (fun _ => id)]
  exact sum_congr rfl fun i _ =>
    (C.sum_onWord_eval x i (fun a => -log ((C.row (x i)).weights a))).trans
      (C.row (x i)).shannonEntropy_eq_sum_mul_neg_log.symm

end Qudit.MemorylessChannel

/-- Entropy of a word is bounded by the sum of the entropies of its marginals.
Apply Gibbs' inequality to the product of those marginals. -/
theorem Convexity.StdSimplex.shannonEntropy_le_sum_map (p : StdSimplex ℝ (Fin n → O)) :
    p.shannonEntropy ≤ ∑ i, (p.map (fun y => y i)).shannonEntropy := by
  let C : Qudit.MemorylessChannel (Fin n) O := ⟨fun i => p.map (fun y => y i)⟩
  have hs (y) (hy : p.weights y ≠ 0) : (C.onWord id).weights y ≠ 0 := by
    rw [Qudit.MemorylessChannel.weights_onWord]
    exact prod_ne_zero_iff.mpr fun i _ => ne_of_gt
      (lt_of_lt_of_le (lt_of_le_of_ne (p.weights_nonneg y) (Ne.symm hy))
        (p.weights_le_map (fun z => z i) y))
  have h := p.relativeEntropyReal_nonneg (C.onWord id)
    (fun y hy => Classical.byContradiction fun hp => hs y hp hy)
  simp only [relativeEntropyReal, mul_sub, sum_sub_distrib] at h
  have he := C.sum_log_onWord id p hs
  change _ = ∑ i, ∑ y, p.weights y * -log ((p.map (fun z => z i)).weights (y i)) at he
  simp only [shannonEntropy_eq_sum_mul_neg_log, sum_weights_map_mul]
  rw [← he]
  simp only [mul_neg, sum_neg_distrib]
  linarith

namespace Qudit.MemorylessChannel

variable [Fintype I] (C : MemorylessChannel I O)

/-- Output law for a given input distribution. -/
def output (p : StdSimplex ℝ I) : StdSimplex ℝ O := (p.joint C.row).map Prod.snd

lemma weights_output (p : StdSimplex ℝ I) (y : O) :
    (C.output p).weights y = ∑ x, p.weights x * (C.row x).weights y := by
  simp [output, StdSimplex.weights_map, Finsupp.mapDomain_snd_apply]

/-- Mutual information in nats for one use of the channel. -/
def mutualInfo (p : StdSimplex ℝ I) : ℝ := (p.joint C.row).mutualInfo

theorem mutualInfo_eq (p : StdSimplex ℝ I) :
    C.mutualInfo p = (C.output p).shannonEntropy - ∑ x, p.weights x * (C.row x).shannonEntropy :=
  p.mutualInfo_joint C.row

/-- The information capacity in nats per use. -/
def capacity : ℝ := ⨆ p, C.mutualInfo p

theorem mutualInfo_le_capacity (p : StdSimplex ℝ I) : C.mutualInfo p ≤ C.capacity := by
  refine le_ciSup (f := C.mutualInfo) ⟨log (Fintype.card O), ?_⟩ p
  rintro _ ⟨q, rfl⟩
  rw [C.mutualInfo_eq]
  exact (sub_le_self _ (sum_nonneg fun i _ =>
    mul_nonneg (q.weights_nonneg i) (C.row i).shannonEntropy_nonneg)).trans
      (C.output q).shannonEntropy_le_log_card

/-- Some prior attains the information capacity. -/
theorem exists_mutualInfo_eq_capacity [Nonempty I] : ∃ p, C.mutualInfo p = C.capacity := by
  have hc : Continuous C.mutualInfo := by
    simp_rw [funext C.mutualInfo_eq, StdSimplex.shannonEntropy, C.weights_output]
    fun_prop
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set (StdSimplex ℝ I)).Nonempty) hc.continuousOn
  exact ⟨p, le_antisymm (C.mutualInfo_le_capacity p) (ciSup_le fun q => hp (Set.mem_univ q))⟩

/-- Single-letter bound for arbitrary encoders. Noise entropy adds exactly,
whereas the output entropy is subadditive. -/
theorem mutualInfo_onWord_le [Fintype A] (p : StdSimplex ℝ A) (e : A → Fin n → I) :
    (p.joint (fun a => C.onWord (e a))).mutualInfo ≤ n * C.capacity := by
  let q := (p.joint (fun a => C.onWord (e a))).map Prod.snd
  let r (i : Fin n) := p.map (fun a => e a i)
  have he (i : Fin n) : q.map (fun y => y i) = C.output (r i) := by
    classical
    ext z
    have h := q.sum_weights_map_mul (fun y => y i) (fun a => if a = z then 1 else 0)
    conv_lhs at h => simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [h, weights_output]
    unfold r
    rw [StdSimplex.sum_weights_map_mul]
    simp only [StdSimplex.sum_weights_map_mul, Fintype.sum_prod_type,
      StdSimplex.weights_joint, mul_assoc, ← mul_sum]
    refine sum_congr rfl fun a _ => congrArg (p.weights a * ·) ?_
    simpa [mul_ite] using C.sum_onWord_eval (e a) i (fun b => if b = z then 1 else 0)
  rw [StdSimplex.mutualInfo_joint]
  refine (sub_le_sub q.shannonEntropy_le_sum_map le_rfl).trans ?_
  simp only [he, shannonEntropy_onWord, mul_sum]
  rw [sum_comm (s := (univ : Finset A)), ← sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Fin n, C.capacity := by
      refine sum_le_sum fun i _ => ?_
      have h := C.mutualInfo_le_capacity (r i)
      rwa [mutualInfo_eq, StdSimplex.sum_weights_map_mul] at h
    _ = _ := by simp

end Qudit.MemorylessChannel
