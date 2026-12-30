/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.CoarseGrain
public import FQFP.CQM.Qudit.Measurement.Ensemble
public import FQFP.CQM.Qudit.Measurement.Sequential
import FQFP.CQM.Qudit.Channel.Choi

/-! # Resolving the Kraus alternatives of a finite instrument -/

public section

namespace Qudit.Instrument

variable {H K L R S : Qudit} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Every instrument is obtained by forgetting part of a single-operator outcome. -/
theorem exists_coarseGrain_ofOperators (I : Instrument H K κ) :
    ∃ (n : ℕ) (f : Fin n → H.state →ₗ[ℂ] K.state)
      (hf : ∑ i, (f i).adjoint ∘ₗ f i = 1) (g : Fin n → κ),
      I = (ofOperators f hf).coarseGrain g := by
  choose F hF using fun i => (I.completelyPositive i).exists_kraus_finrank
  let J := Fin (Module.finrank ℂ K.state * Module.finrank ℂ H.state)
  let e := (Fintype.equivFin (κ × J)).symm
  let f := fun k => F (e k).1 (e k).2
  let g := fun k => (e k).1
  have hb (i : κ) : I.branch i =
      ∑ k ∈ Finset.univ.filter (fun k => g k = i), Superoperator.conjugate (f k) := by
    rw [Finset.sum_filter, e.sum_comp (fun p : κ × J =>
      if p.1 = i then Superoperator.conjugate (F p.1 p.2) else 0), Fintype.sum_prod_type]
    simp [J, hF, Superoperator.kraus]
  have hf : (Superoperator.kraus f).IsTracePreserving := by
    have ht : (∑ i, I.branch i).IsTracePreserving := I.tracePreserving
    simp only [hb, Finset.sum_fiberwise_eq_sum_filter, Finset.mem_univ, Finset.filter_true] at ht
    exact ht
  refine ⟨_, f, (Superoperator.isTracePreserving_kraus_iff f).mp hf, g, ?_⟩
  exact Instrument.ext (funext fun i => CPMap.ext (hb i))

variable (I : Instrument H K ι) (g : ι → κ)

/-- A channel applied before the measurement is independent of label merging. -/
lemma preprocess_coarseGrain (Φ : QuantumChannel L H) :
    (I.coarseGrain g).preprocess Φ = (I.preprocess Φ).coarseGrain g := by
  refine Instrument.ext (funext fun i => CPMap.ext (LinearMap.ext fun X => ?_))
  exact (LinearMap.sum_apply _ _ _).trans
    (LinearMap.sum_apply (Finset.univ.filter fun j => g j = i) (I.preprocess Φ).branch X).symm

/-- Processing a merged outcome uses the same channel throughout its fibre. -/
lemma postprocess_coarseGrain (Φ : κ → QuantumChannel K L) :
    (I.coarseGrain g).postprocess Φ = (I.postprocess (Φ ∘ g)).coarseGrain g := by
  refine Instrument.ext (funext fun i => CPMap.ext (LinearMap.ext fun X => ?_))
  change ((I.coarseGrain g).postprocess Φ).branch i X =
    ((I.postprocess (Φ ∘ g)).coarseGrain g).branch i X
  rw [postprocess_branch_apply, branch_coarseGrain, branch_coarseGrain,
    LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j hj => by
    rw [postprocess_branch_apply, Function.comp_apply, (Finset.mem_filter.mp hj).2]

/-- An independent channel can be adjoined before or after label merging. -/
lemma tensorRight_coarseGrain (Φ : QuantumChannel R S) :
    (I.coarseGrain g).tensorRight Φ = (I.tensorRight Φ).coarseGrain g := by
  refine Instrument.ext (funext fun i => CPMap.ext ?_)
  exact Superoperator.tensor_sum_left (Finset.univ.filter fun j => g j = i)
    I.branch Φ.toSuperoperator

end Qudit.Instrument
