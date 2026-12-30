/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/InformationTheory/ComposedChannel.lean: channelComp, both
channelMutualInfo_channelComp_le bounds and channelCapacity_channelComp_le_min.
Here the proof uses the log-sum inequality on each output and the entropy
chain rule, avoiding an auxiliary three-variable distribution.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Classical.ChannelCoding
public import FQFP.Analysis.SpecialFunctions.RelativeEntropy
import TauCeti.Analysis.MeanInequalities.LogSum

/-! # Classical data processing

Nielsen and Chuang, Exercise 12.10. On a cascade, both individual capacities
bound the overall capacity. The proof permits zero probabilities throughout.
-/

@[expose] public noncomputable section

open Finset Convexity Real

namespace Qudit.MemorylessChannel

variable {I O Z : Type*} [Fintype I] [Fintype O] [Fintype Z]
    (C : MemorylessChannel I O) (D : MemorylessChannel O Z) (p : StdSimplex ℝ I)

/-- An input in the support can only produce outputs in the support. -/
theorem row_absolutelyContinuous {i : I} (hi : p.weights i ≠ 0) :
    (C.row i).AbsolutelyContinuous (C.output p) := by
  intro y hy
  rw [weights_output] at hy
  have h := (sum_eq_zero_iff_of_nonneg fun x _ =>
    mul_nonneg (p.weights_nonneg x) ((C.row x).weights_nonneg y)).mp hy i (mem_univ i)
  exact (mul_eq_zero.mp h).resolve_left hi

/-- Mutual information is the mean divergence of the rows from the output law.
Only positive-weight rows need absolute continuity. -/
theorem mutualInfo_eq_sum_relativeEntropyReal :
    C.mutualInfo p = ∑ i, p.weights i * (C.row i).relativeEntropyReal (C.output p) := by
  rw [← C.sum_infoDensity p, Fintype.sum_prod_type]
  simp only [infoDensity, StdSimplex.relativeEntropyReal, StdSimplex.weights_joint,
    mul_sum, mul_assoc]

theorem mutualInfo_nonneg : 0 ≤ C.mutualInfo p := by
  rw [mutualInfo_eq_sum_relativeEntropyReal]
  refine sum_nonneg fun i _ => ?_
  by_cases hi : p.weights i = 0
  · simp [hi]
  exact mul_nonneg (p.weights_nonneg i)
    ((C.row i).relativeEntropyReal_nonneg _ (C.row_absolutelyContinuous p hi))

/-- Relative entropy contracts under a stochastic channel. -/
theorem relativeEntropyReal_output_le (q : StdSimplex ℝ I) (h : p.AbsolutelyContinuous q) :
    (C.output p).relativeEntropyReal (C.output q) ≤ p.relativeEntropyReal q := by
  have hs (y : O) : (C.output q).weights y = 0 → (C.output p).weights y = 0 := by
    intro hy
    rw [weights_output]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : q.weights i = 0
    · rw [h i hi, zero_mul]
    rw [C.row_absolutelyContinuous q hi y hy, mul_zero]
  have hl (y : O) :
      (C.output p).weights y * (log ((C.output p).weights y) - log ((C.output q).weights y)) ≤
        ∑ i, p.weights i * (log (p.weights i) - log (q.weights i)) * (C.row i).weights y := by
    by_cases hy : (C.output p).weights y = 0
    · have hzero := hy
      rw [weights_output] at hzero
      rw [hy, zero_mul]
      refine le_of_eq (sum_eq_zero fun i _ => ?_).symm
      have ht := (sum_eq_zero_iff_of_nonneg fun x _ =>
        mul_nonneg (p.weights_nonneg x) ((C.row x).weights_nonneg y)).mp hzero i (mem_univ i)
      rw [mul_right_comm, ht, zero_mul]
    rw [← log_div hy (mt (hs y) hy), weights_output, weights_output]
    refine (TauCeti.sum_mul_log_div_le_of_nonneg
      (fun i _ => mul_nonneg (p.weights_nonneg i) ((C.row i).weights_nonneg y))
      (fun i _ => mul_nonneg (q.weights_nonneg i) ((C.row i).weights_nonneg y)) ?_).trans_eq ?_
    · intro i _ hi
      exact mul_eq_zero.mpr ((mul_eq_zero.mp hi).imp (h i) id)
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : p.weights i = 0
    · simp [hi]
    by_cases hz : (C.row i).weights y = 0
    · simp [hz]
    rw [mul_div_mul_right _ _ hz, log_div hi (mt (h i) hi), mul_right_comm]
  refine (sum_le_sum (s := univ) (fun y _ => hl y)).trans_eq ?_
  rw [sum_comm]
  simp only [← mul_sum, StdSimplex.total_of_fintype, mul_one, StdSimplex.relativeEntropyReal]

/-- Transmit first through `C`, then through `D`. -/
def comp (D : MemorylessChannel O Z) (C : MemorylessChannel I O) : MemorylessChannel I Z :=
  ⟨fun i => D.output (C.row i)⟩

theorem output_comp : (D.comp C).output p = D.output (C.output p) := by
  ext z
  simp only [weights_output, comp, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

/-- Processing an observation cannot increase information about the input. -/
theorem mutualInfo_comp_le_input : (D.comp C).mutualInfo p ≤ C.mutualInfo p := by
  rw [mutualInfo_eq_sum_relativeEntropyReal, mutualInfo_eq_sum_relativeEntropyReal, output_comp]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : p.weights i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_left
    (D.relativeEntropyReal_output_le _ _ (C.row_absolutelyContinuous p hi)) (p.weights_nonneg i)

/-- Information about the input cannot exceed information about the intermediate symbol. -/
theorem mutualInfo_comp_le_output :
    (D.comp C).mutualInfo p ≤ D.mutualInfo (C.output p) := by
  rw [mutualInfo_eq, mutualInfo_eq, output_comp]
  apply sub_le_sub le_rfl
  simp only [weights_output, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp
    (D.mutualInfo_eq (C.row i) ▸ D.mutualInfo_nonneg (C.row i))) (p.weights_nonneg i)

/-- Either stage bounds the information capacity of a cascade. -/
theorem capacity_comp_le_min [Nonempty I] :
    (D.comp C).capacity ≤ min C.capacity D.capacity := by
  apply ciSup_le
  intro q
  exact le_min ((C.mutualInfo_comp_le_input D q).trans (C.mutualInfo_le_capacity q))
    ((C.mutualInfo_comp_le_output D q).trans (D.mutualInfo_le_capacity _))

end Qudit.MemorylessChannel
