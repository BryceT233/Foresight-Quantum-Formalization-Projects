/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch12/Theorem12_1.lean: derive the classical Holevo bound by processing a label.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Entropy.Holevo
public import FQFP.CQM.Qudit.Channel.Process.Classical

/-! # Classical information obtained by measuring an ensemble -/

@[expose] public noncomputable section

open Convexity

namespace Qudit

variable {H C : Qudit} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Distribution of reported outcomes, including zero-probability labels. -/
def POVM.outcomeDistribution (M : POVM H κ) (ρ : Density H) : StdSimplex ℝ κ :=
  .ofWeights (M.probability ρ) (M.probability_nonneg ρ) (M.sum_probability ρ)

/-- The entropy of the classical register is independent of its encoding basis. -/
lemma POVM.vonNeumannEntropy_outcomeChannel (M : POVM H κ)
    (b : OrthonormalBasis κ ℂ C.state) (ρ : Density H) :
    ((M.outcomeChannel b).map ρ).vonNeumannEntropy = (M.outcomeDistribution ρ).shannonEntropy := by
  rw [← M.measurePrepare_basis b, map_measurePrepare]
  exact Density.vonNeumannEntropy_mix_ofBasis b (M.outcomeDistribution ρ)

/-- The entropy of a recorded outcome depends only on the instrument's POVM. -/
lemma Instrument.vonNeumannEntropy_outcomeState {K : Qudit} (I : Instrument H K κ)
    (b : OrthonormalBasis κ ℂ C.state) (ρ : Density H) :
    (I.outcomeState b ρ).vonNeumannEntropy = (I.toPOVM.outcomeDistribution ρ).shannonEntropy := by
  rw [← I.map_outcomeChannel_toPOVM, POVM.vonNeumannEntropy_outcomeChannel]

namespace Ensemble

/-- Mutual information in nats between the preparation label X and the outcome Y,
computed as H(Y) minus the weighted conditional entropies H(Y | X = i). -/
def measuredMutualInfo (e : Ensemble H ι) (M : POVM H κ) : ℝ :=
  (M.outcomeDistribution e.mix).shannonEntropy -
    ∑ i, e.weight i * (M.outcomeDistribution (e.state i)).shannonEntropy

lemma measuredMutualInfo_eq_holevoChi (e : Ensemble H ι) (M : POVM H κ)
    (b : OrthonormalBasis κ ℂ C.state) :
    e.measuredMutualInfo M = (e.map (M.outcomeChannel b)).holevoChi := by
  rw [holevoChi, mix_map]
  simp only [measuredMutualInfo, map, M.vonNeumannEntropy_outcomeChannel]
  rfl

/-- Measuring an ensemble yields between zero and its Holevo information, in nats. -/
theorem measuredMutualInfo_mem_Icc (e : Ensemble H ι) (M : POVM H κ) :
    e.measuredMutualInfo M ∈ Set.Icc 0 e.holevoChi := by
  let b := (ZBasis (Fintype.card κ)).reindex (Fintype.equivFin κ).symm
  rw [e.measuredMutualInfo_eq_holevoChi M b]
  exact ⟨holevoChi_nonneg _, e.holevoChi_map_le _⟩

/-- The Holevo bound for an arbitrary finite POVM, in nats. -/
theorem measuredMutualInfo_le_holevoChi (e : Ensemble H ι) (M : POVM H κ) :
    e.measuredMutualInfo M ≤ e.holevoChi :=
  (e.measuredMutualInfo_mem_Icc M).2

lemma measuredMutualInfo_nonneg (e : Ensemble H ι) (M : POVM H κ) :
    0 ≤ e.measuredMutualInfo M :=
  (e.measuredMutualInfo_mem_Icc M).1

end Ensemble

end Qudit
