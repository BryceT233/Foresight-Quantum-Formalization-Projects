/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/MeasurementCoarseGrain.lean: group outcome probabilities along finite fibres.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.Process

/-! # Classical postprocessing of finite measurement outcomes -/

@[expose] public noncomputable section

namespace Qudit

variable {H K : Qudit} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Merge the effects with the same reported label. -/
def POVM.coarseGrain (M : POVM H ι) (g : ι → κ) : POVM H κ where
  op k := ∑ i ∈ Finset.univ.filter (fun i => g i = k), M.op i
  positive k := LinearMap.nonneg_iff_isPositive.mp (Finset.sum_nonneg fun i _ => M.op_nonneg i)
  sum_op := by simpa [Finset.sum_fiberwise_eq_sum_filter] using M.sum_op

/-- Reporting a label adds the probabilities in its fibre. -/
lemma POVM.probability_coarseGrain (M : POVM H ι) (g : ι → κ) (ρ : Density H) (k : κ) :
    (M.coarseGrain g).probability ρ k = ∑ i ∈ Finset.univ.filter (fun i => g i = k),
      M.probability ρ i := ρ.expectation_sum ..

/-- A reported label with a single possible preimage retains its original probability. -/
lemma POVM.probability_coarseGrain_singleton (M : POVM H ι) (g : ι → κ) (ρ : Density H)
    {k : κ} {j : ι} (h : Finset.univ.filter (fun i => g i = k) = {j}) :
    (M.coarseGrain g).probability ρ k = M.probability ρ j := by
  rw [probability_coarseGrain, h, Finset.sum_singleton]

/-- The probability of a Boolean event is the sum over its members. -/
lemma POVM.probability_mem (M : POVM H ι) [DecidableEq ι] (s : Finset ι) (ρ : Density H) :
    (M.coarseGrain (fun i => decide (i ∈ s))).probability ρ true = ∑ i ∈ s, M.probability ρ i := by
  simp [probability_coarseGrain]

/-- The complementary Boolean outcome collects precisely the labels outside the event. -/
lemma POVM.probability_notMem (M : POVM H ι) [DecidableEq ι] (s : Finset ι) (ρ : Density H) :
    (M.coarseGrain (fun i => decide (i ∈ s))).probability ρ false =
      ∑ i ∈ sᶜ, M.probability ρ i := by
  rw [probability_coarseGrain, show Finset.univ.filter (fun i => decide (i ∈ s) = false) = sᶜ by
    ext i
    simp]

/-- Forget fine outcome labels while retaining the actual postmeasurement operations. -/
def Instrument.coarseGrain (I : Instrument H K ι) (g : ι → κ) : Instrument H K κ where
  operation k := ⟨∑ i ∈ Finset.univ.filter (fun i => g i = k), I.branch i,
    Superoperator.IsCompletelyPositive.sum _ _ fun i _ => I.completelyPositive i⟩
  tracePreserving := by simpa [Finset.sum_fiberwise_eq_sum_filter] using I.tracePreserving

/-- The unnormalized state in a merged branch is the sum of its fine branches. -/
lemma Instrument.branch_coarseGrain (I : Instrument H K ι) (g : ι → κ) (k : κ) :
    (I.coarseGrain g).branch k = ∑ i ∈ Finset.univ.filter (fun i => g i = k), I.branch i := rfl

/-- Merging labels preserves the channel obtained by discarding the outcome. -/
lemma Instrument.toChannel_coarseGrain (I : Instrument H K ι) (g : ι → κ) :
    (I.coarseGrain g).toChannel = I.toChannel := by
  apply QuantumChannel.ext
  simp [Instrument.toChannel, branch_coarseGrain, Finset.sum_fiberwise_eq_sum_filter]

/-- Merging labels commutes with passing from an instrument to its POVM. -/
lemma Instrument.toPOVM_coarseGrain (I : Instrument H K ι) (g : ι → κ) :
    (I.coarseGrain g).toPOVM = I.toPOVM.coarseGrain g := by
  apply (toPOVM_eq_iff _ _).mpr
  intro k A
  simp only [branch_coarseGrain, LinearMap.sum_apply, POVM.coarseGrain, Finset.sum_mul, map_sum,
    trace_toPOVM_mul]

/-- Statistics of the merged instrument agree with those of the merged POVM. -/
lemma Instrument.probability_coarseGrain (I : Instrument H K ι) (g : ι → κ) (ρ : Density H)
    (k : κ) : (I.coarseGrain g).probability ρ k = (I.toPOVM.coarseGrain g).probability ρ k := by
  rw [← probability_toPOVM, toPOVM_coarseGrain]

end Qudit
