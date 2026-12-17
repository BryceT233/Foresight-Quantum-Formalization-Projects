/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/AdaptiveMeasurement.lean: adapt adaptiveCascade, its probability
and conditional state laws, and the first-outcome bound to CP instruments.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.CoarseGrain
public import FQFP.CQM.Qudit.Measurement.Deferred

/-!
# Adaptive composition of instruments

`I.bindSigma J` records a first outcome `i` and an outcome of the selected instrument
`J i`. Its second outcome type may depend on `i`. Forgetting the second label preserves
the first probability but still applies the selected channel to the quantum output.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Qudit.Instrument

variable {H K L : Qudit} {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
variable (I : Instrument H K ι) (J : (i : ι) → Instrument K L (κ i))

/-- Run the instrument selected by the first outcome, retaining both labels. -/
def bindSigma : Instrument H L (Σ i, κ i) :=
  ofCPMaps _ ((cpMapEquiv I).property.bindSigma (g := fun i => (J i).branchCPMap)
    (fun i => (cpMapEquiv (J i)).property))

/-- The selected CP processes compose in execution order. -/
lemma branchCPMap_bindSigma (i : ι) (j : κ i) :
    (I.bindSigma J).branchCPMap ⟨i, j⟩ = I.branchCPMap i ≫ (J i).branchCPMap j := rfl

/-- Unnormalized outputs compose even on impossible branches. -/
lemma branch_bindSigma (i : ι) (j : κ i) (A : Operator H) :
    (I.bindSigma J).branch ⟨i, j⟩ A = (J i).branch j (I.branch i A) := rfl

/-- Forgetting the second result runs its instrument as an unread channel. -/
lemma sum_branchCPMap_bindSigma (i : ι) :
    ∑ j, (I.bindSigma J).branchCPMap ⟨i, j⟩ = I.branchCPMap i ≫ (J i).toChannel.toCPMap := by
  simp only [branchCPMap_bindSigma, ← Semiadditive.comp_sum, sum_branchCPMap_eq]

/-- Keeping only the first label is exactly outcome-dependent channel postprocessing. -/
lemma coarseGrain_bindSigma_fst [DecidableEq ι] :
    (I.bindSigma J).coarseGrain Sigma.fst = I.postprocess (fun i => (J i).toChannel) := by
  apply Instrument.ext
  funext i
  apply CPQudit.hom_ext
  change ((I.bindSigma J).coarseGrain Sigma.fst).branch i =
    (I.postprocess (fun k => (J k).toChannel)).branch i
  rw [branch_coarseGrain, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [ite_true]
    exact (CPMap.toSuperoperator_sum _ _).symm.trans
      (congrArg CPMap.toSuperoperator (I.sum_branchCPMap_bindSigma J i))
  · intro k _ hki
    simp [hki]
  · simp

/-- Forgetting both labels runs the selected channels and then forgets the first outcome. -/
lemma toChannel_bindSigma :
    (I.bindSigma J).toChannel = (I.postprocess (fun i => (J i).toChannel)).toChannel := by
  classical
  rw [← I.coarseGrain_bindSigma_fst J, toChannel_coarseGrain]

/-- Summing over the second outcome recovers the first probability without conditioning. -/
lemma sum_probability_bindSigma (ρ : Density H) (i : ι) :
    ∑ j, (I.bindSigma J).probability ρ ⟨i, j⟩ = I.probability ρ i := by
  simp only [probability, branch_bindSigma, ← Complex.re_sum, sum_trace_branch]

/-- A joint outcome is no more likely than its first outcome. -/
lemma probability_bindSigma_le_fst (ρ : Density H) (i : ι) (j : κ i) :
    (I.bindSigma J).probability ρ ⟨i, j⟩ ≤ I.probability ρ i := by
  rw [← I.sum_probability_bindSigma J ρ i]
  exact Finset.single_le_sum (fun k _ => (I.bindSigma J).probability_nonneg ρ ⟨i, k⟩)
    (Finset.mem_univ j)

/-- The joint probability factors through the conditional state of the first measurement. -/
lemma probability_bindSigma (ρ : Density H) (i : ι) (j : κ i) (hi : 0 < I.probability ρ i) :
    (I.bindSigma J).probability ρ ⟨i, j⟩ =
      I.probability ρ i * (J i).probability (I.conditional ρ i hi) j := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, probability_eq_trace, probability_eq_trace (J i), branch_bindSigma,
    ← I.probability_smul_conditional ρ i hi, map_smul, Operator.trace, map_smul]
  rfl

/-- Given a possible first result, the joint outcome is possible exactly when the
second result is possible in the conditional state. -/
lemma probability_bindSigma_pos_iff (ρ : Density H) (i : ι) (j : κ i) (hi : 0 < I.probability ρ i) :
    0 < (I.bindSigma J).probability ρ ⟨i, j⟩ ↔
      0 < (J i).probability (I.conditional ρ i hi) j := by
  rw [I.probability_bindSigma J ρ i j hi, mul_pos_iff_of_pos_left hi]

/-- Conditioning on the full transcript agrees with conditioning at each step.
Joint positivity supplies both required positivity proofs. -/
lemma conditional_bindSigma (ρ : Density H) (i : ι) (j : κ i)
    (h : 0 < (I.bindSigma J).probability ρ ⟨i, j⟩) :
    let hi := h.trans_le (I.probability_bindSigma_le_fst J ρ i j)
    (I.bindSigma J).conditional ρ ⟨i, j⟩ h =
      (J i).conditional (I.conditional ρ i hi) j
        ((I.probability_bindSigma_pos_iff J ρ i j hi).mp h) := by
  intro hi
  apply conditional_eq_of_branch_eq_smul
    (a := (I.probability ρ i : ℂ) * ((J i).probability (I.conditional ρ i hi) j : ℂ))
  rw [branch_bindSigma, ← I.probability_smul_conditional ρ i hi, map_smul, mul_smul,
    probability_smul_conditional]

variable {β : Type*} [Fintype β] (F : ι → Instrument K L β)

/-- For a fixed outcome type, the two compositions differ only by the label equivalence. -/
lemma reindex_bindSigma :
    (I.bindSigma F).reindex (Equiv.sigmaEquivProd ι β).symm = I.bind F := rfl

/-- The first marginal of a pair of outcomes is the original measurement law. -/
lemma sum_probability_bind (ρ : Density H) (i : ι) :
    ∑ j, (I.bind F).probability ρ (i, j) = I.probability ρ i :=
  I.sum_probability_bindSigma F ρ i

/-- Probability chain rule for a fixed second outcome type. -/
lemma probability_bind (ρ : Density H) (i : ι) (j : β) (hi : 0 < I.probability ρ i) :
    (I.bind F).probability ρ (i, j) =
      I.probability ρ i * (F i).probability (I.conditional ρ i hi) j :=
  I.probability_bindSigma F ρ i j hi

/-- Conditioning on a pair with positive stage probabilities gives the sequential state. -/
lemma conditional_bind (ρ : Density H) (i : ι) (j : β) (hi : 0 < I.probability ρ i)
    (hj : 0 < (F i).probability (I.conditional ρ i hi) j) :
    (I.bind F).conditional ρ (i, j) (by rw [I.probability_bind F ρ i j hi]; exact mul_pos hi hj) =
      (F i).conditional (I.conditional ρ i hi) j hj :=
  I.conditional_bindSigma F ρ i j ((I.probability_bindSigma_pos_iff F ρ i j hi).mpr hj)

end Qudit.Instrument
