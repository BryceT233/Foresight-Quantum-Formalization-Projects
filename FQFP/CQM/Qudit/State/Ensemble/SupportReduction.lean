/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/ChannelHolevoChiPureCard.lean: compress trace-one operators with a linear cost.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Convex.SupportReduction
public import FQFP.Analysis.InnerProductSpace.SelfAdjointFinrank
public import FQFP.CQM.Qudit.State.ConvexRoof

/-! # Finite decompositions with at most d² labels -/

@[expose] public noncomputable section

open Convexity
open scoped NNReal

namespace Qudit

variable {H : Qudit} {ι : Type*} [Fintype ι]

/-- Retain a subset of the original labels and reweight them to preserve the same
average state without increasing a prescribed expected cost. -/
theorem Ensemble.exists_reduced (e : Ensemble H ι) (t : ι → ℝ) :
    ∃ (s : Finset ι) (w : StdSimplex ℝ s),
      s.card ≤ Module.finrank ℂ H.state ^ 2 ∧
      (Ensemble.mk w (fun i => e.state i)).mix = e.mix ∧
      ∑ i : s, w.weights i * t i ≤ ∑ i, e.weight i * t i := by
  classical
  let V := selfAdjoint.submodule ℝ (Operator H)
  let v (i : ι) : V := ⟨(e.state i).op, (e.state i).adjoint_op⟩
  let tr := Complex.reLm.comp (((LinearMap.trace ℂ H.state).restrictScalars ℝ).comp V.subtype)
  have ht (i : ι) : tr (v i) = 1 := congrArg Complex.re (e.state i).trace_one
  have hd : Module.finrank ℝ V = Module.finrank ℂ H.state ^ 2 := by
    rw [TauCeti.finrank_selfAdjoint_submodule_eq ℝ (Operator H)
      Complex.mem_range_algebraMap_of_isSelfAdjoint Complex.val_mk0_I_mem_skewAdjoint,
      Module.finrank_linearMap ℂ ℂ H.state H.state, sq]
  obtain ⟨p, hp, hm, hs, hc, s, hmem, hcard⟩ :=
    exists_reduced_weights_le_finrank tr ht t e.weight_nonneg
  have restrict {A : Type} [AddCommMonoid A] (f : ι → A) (hf : ∀ i, p i = 0 → f i = 0) :
      ∑ i : s, f i = ∑ i, f i := by
    rw [← Finset.sum_subtype s (fun _ => Iff.rfl) f]
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi =>
      hf i (not_ne_iff.mp (mt (hmem i).mp hi))
  have hsum : ∑ i : s, p i = 1 :=
    (restrict p fun _ h => h).trans (hs.trans e.sum_weight)
  refine ⟨s, .ofWeights (fun i => p i) (fun i => hp i) hsum, hcard.trans_eq hd, ?_, ?_⟩
  · apply Density.ext
    rw [Ensemble.op_mix_real, Ensemble.op_mix_real]
    change ∑ i : s, p i • (e.state i).op = _
    rw [restrict (fun i => p i • (e.state i).op) (fun i hi => by rw [hi, zero_smul])]
    simpa only [map_sum, map_smul, Submodule.subtype_apply, v] using congrArg V.subtype hm
  · exact (restrict (fun i => p i * t i) (fun i hi => by rw [hi, zero_mul])).trans_le hc

/-- It suffices to check lower bounds for the pure convex roof on d² labels or fewer. -/
lemma Density.le_convexRoof_of_card_le {ρ : Density H}
    {g : {σ : Density H // σ.IsPure} → ℝ≥0} {a : ℝ≥0}
    (h : ∀ (κ : Type) [Fintype κ] (w : StdSimplex ℝ κ) (v : κ → UnitState H),
      Fintype.card κ ≤ Module.finrank ℂ H.state ^ 2 → (Ensemble.ofPure w v).mix = ρ →
      a ≤ Ensemble.averageCost w (fun i => g ⟨pure (v i), isPure_pure _⟩)) :
    a ≤ ρ.convexRoof g := by
  apply le_convexRoof
  intro κ _ w v hm
  obtain ⟨s, p, hc, he, ht⟩ := (Ensemble.ofPure w v).exists_reduced
    (fun i => g ⟨pure (v i), isPure_pure _⟩)
  exact (h s p (fun i => v i) (by simpa using hc) (he.trans hm)).trans ht

end Qudit
