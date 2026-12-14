/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/HolevoChi.lean: entropy gap, mean relative entropy and flagged mutual information.
AxQM/Postulates/API/ConditionalEntropyConcave.lean: concavity under finite mixtures.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Entropy.Relative.JointConvexity
public import FQFP.CQM.Qudit.Entropy.VonNeumann.Subadditivity
public import FQFP.CQM.Qudit.Channel.Ensemble

/-!
# Holevo information of a finite ensemble

The information carried by the quantum system about its classical label is the
entropy of the average state minus the average component entropy.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Qudit.Ensemble

variable {H K C : Qudit} {ι : Type*} [Fintype ι]

/-- Holevo information in nats. -/
def holevoChi (e : Ensemble H ι) : ℝ :=
  e.mix.vonNeumannEntropy - ∑ i, e.weight i * (e.state i).vonNeumannEntropy

/-- Holevo information is the mean relative entropy to the average state. -/
lemma holevoChi_eq_sum_relativeEntropyReal (e : Ensemble H ι) :
    e.holevoChi = ∑ i, e.weight i * (e.state i).relativeEntropyReal e.mix := by
  simp only [holevoChi, Density.relativeEntropyReal_eq_neg_entropy_sub, mul_sub, mul_neg,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← e.expectation_mix,
    Density.expectation_logOp_self]
  ring

private lemma weighted_relativeEntropyReal_nonneg (e : Ensemble H ι) (i : ι) :
    0 ≤ e.weight i * (e.state i).relativeEntropyReal e.mix := by
  rcases (e.weight_nonneg i).eq_or_lt with hi | hi
  · simp [← hi]
  · exact mul_nonneg hi.le
      ((e.state i).relativeEntropyReal_nonneg _ (e.absolutelyContinuous_mix i hi.ne'))

/-- Extended relative entropy handles impossible labels by the convention `0 * ⊤ = 0`. -/
lemma ofReal_holevoChi (e : Ensemble H ι) :
    ENNReal.ofReal e.holevoChi =
      ∑ i, ENNReal.ofReal (e.weight i) * (e.state i).relativeEntropy e.mix := by
  rw [holevoChi_eq_sum_relativeEntropyReal,
    ENNReal.ofReal_sum_of_nonneg fun i _ => e.weighted_relativeEntropyReal_nonneg i]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : e.weight i = 0
  · simp [hi]
  · rw [Density.relativeEntropy, ite_eq_left (e.absolutelyContinuous_mix i hi),
      ENNReal.ofReal_mul (e.weight_nonneg i)]

/-- Mixing increases entropy by a nonnegative amount. -/
lemma holevoChi_nonneg (e : Ensemble H ι) : 0 ≤ e.holevoChi := by
  rw [holevoChi_eq_sum_relativeEntropyReal]
  exact Finset.sum_nonneg fun i _ => e.weighted_relativeEntropyReal_nonneg i

/-- Processing the quantum system cannot increase the information about its label. -/
lemma holevoChi_map_le (e : Ensemble H ι) (Φ : QuantumChannel H K) :
    (e.map Φ).holevoChi ≤ e.holevoChi := by
  rw [← ENNReal.ofReal_le_ofReal_iff e.holevoChi_nonneg, ofReal_holevoChi, ofReal_holevoChi,
    mix_map]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_right (Φ.relativeEntropy_map_le _ _) _

/-- Reading the classical register as a quantum system gives the same mutual information. -/
theorem mutualInfo_flaggedMixture (e : Ensemble H ι) (b : OrthonormalBasis ι ℂ C.state) :
    (Density.flaggedMixture b e.weight e.weight_nonneg e.sum_weight e.state).mutualInfo =
      e.holevoChi := by
  let joint := Density.flaggedMixture b e.weight e.weight_nonneg e.sum_weight e.state
  have hprod : joint.partialTraceRight.tensor joint.partialTraceLeft =
      Density.flaggedMixture b e.weight e.weight_nonneg e.sum_weight (fun _ => e.mix) := by
    apply Density.ext
    rw [show joint.partialTraceRight = e.mix from Density.partialTraceRight_flaggedMixture ..]
    simp only [joint, Density.op_tensor, Density.op_partialTraceLeft, Density.flaggedMixture,
      Density.op_mixture, map_sum, map_smul, Operator.partialTraceLeft_tensor, Density.trace_one,
      one_smul, Operator.tensor_sum_right, Operator.tensor_smul_right]
  apply (ENNReal.ofReal_eq_ofReal_iff (Density.mutualInfo_nonneg joint) e.holevoChi_nonneg).mp
  rw [← Density.relativeEntropy_tensor_marginals joint, hprod, ofReal_holevoChi]
  exact Density.relativeEntropy_flaggedMixture ..

/-- Conditional entropy is concave under arbitrary finite mixtures, including singular states. -/
theorem sum_conditionalEntropy_le (e : Ensemble (H ⊗ K) ι) :
    ∑ i, e.weight i * (e.state i).conditionalEntropy ≤ e.mix.conditionalEntropy := by
  have h := e.holevoChi_map_le (QuantumChannel.partialTraceLeft H K)
  simp only [holevoChi, mix_map, QuantumChannel.map_partialTraceLeft] at h
  change e.mix.partialTraceLeft.vonNeumannEntropy -
    ∑ i, e.weight i * (e.state i).partialTraceLeft.vonNeumannEntropy ≤ _ at h
  simp only [Density.conditionalEntropy, mul_sub, Finset.sum_sub_distrib]
  linarith only [h]

end Qudit.Ensemble
