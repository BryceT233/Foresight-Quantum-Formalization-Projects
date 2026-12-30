/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/LOCCProtocol.lean and AxQM/NC/Ch12/Proposition12_14.lean
Adapt OneWayLOCC and OneWayLOCC.of_transforms_pureState as Density.OneWayLOCC
and LOCCProtocol.Transforms.exists_oneWay_of_resolved. Use marginal steering
and Kraus refinement for the reduction. FQFP also admits purity-destroying instruments.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.ResourceTheory.PureConversion
public import FQFP.CQM.Qudit.Measurement.KrausRefinement
import FQFP.CQM.Qudit.Channel.Composite
import FQFP.CQM.Qudit.Channel.RankOne
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Reduction to one-way local operations

Nielsen and Chuang, Proposition 12.14. For a pure input, Bob's marginal
characterizes the targets attainable by Alice measuring once and Bob correcting
unitarily. For pure targets every finite two-way tree satisfies this criterion,
even with arbitrary intermediate dimensions and coarse-grained instruments.
For a tree of single-operator measurements, `Transforms.exists_oneWay_of_resolved`
gives one normalized measurement operator per message without assuming target purity.
For mixed targets general instruments can erase Bob's state, so the marginal
criterion is essential. The reduction concerns conversion of a specified input.
-/

public section

open scoped TauCeti.DaggerCategory
open CategoryTheory MonoidalCategory DaggerCategory

namespace Qudit

variable {A B C : Qudit}

private lemma swap_op (ρ : Density (A ⊗ B)) :
    (ρ.map (β_ A B).hom).op =
      Superoperator.relabel (TensorProduct.commIsometry ℂ A.state B.state) ρ.op := by
  rw [Superoperator.relabel_eq_conjugate]
  rfl

/-- Alice can steer the joint state into any ensemble preserving Bob's average marginal. -/
theorem UnitState.exists_instrument_of_right_marginal {ι : Type*} [Fintype ι]
    (ψ : UnitState (A ⊗ B)) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (τ : ι → Density (C ⊗ B))
    (h : (Density.pure ψ).partialTraceLeft =
      Density.mixture p hp hs (fun i => (τ i).partialTraceLeft)) :
    ∃ I : Instrument A C ι, ∀ i,
      (I.tensorRight (QuantumChannel.id B)).branch i (Density.pure ψ).op =
        (p i : ℂ) • (τ i).op := by
  obtain ⟨I, hI⟩ := ψ.swap.exists_instrument_of_marginal p hp hs
    (fun i => (τ i).map (β_ C B).hom) (by
      simpa only [Density.partialTraceRight_pure_swap, Density.partialTraceRight_map_braiding]
        using h)
  refine ⟨I, fun i => ?_⟩
  have he := hI i
  rw [show Density.pure ψ.swap = (Density.pure ψ).map (β_ A B).hom from
    (Density.map_pure (β_ A B).hom ψ).symm, swap_op, swap_op, ← map_smul] at he
  apply (Superoperator.relabelEquiv (H := C ⊗ B) (K := B ⊗ C)
    (TensorProduct.commIsometry ℂ C.state B.state)).injective
  exact (DFunLike.congr_fun (Superoperator.relabel_comm_comp_tensor (I.branch i)
    (LinearMap.id : Superoperator B B)) (Density.pure ψ).op).trans he

namespace Density

/-- A single message followed by a unitary correction on Bob's unchanged register. -/
def OneWayLOCC (ρ : Density (A ⊗ B)) (σ : Density (C ⊗ B)) : Prop :=
  ∃ (n : ℕ) (I : Instrument A C (Fin n)) (V : Fin n → (B ⟶ B)) (_ : ∀ i, IsUnitary (V i)),
    (LOCCProtocol.oneWay I V).Transforms ρ σ

/-- A one-way protocol is a particular finite LOCC tree. -/
theorem OneWayLOCC.loccConvertible {ρ : Density (A ⊗ B)} {σ : Density (C ⊗ B)}
    (h : ρ.OneWayLOCC σ) : ρ.LOCCConvertible σ := by
  obtain ⟨_, I, V, hV, h⟩ := h
  exact ⟨LOCCProtocol.oneWay I V, h⟩

/-- Resolve Alice's measurement into individual Kraus outcomes. For a pure target
the unchanged unread channel guarantees success on every nonzero refined branch. -/
theorem OneWayLOCC.exists_ofOperators {ρ : Density (A ⊗ B)} {σ : Density (C ⊗ B)}
    (h : ρ.OneWayLOCC σ) (hp : σ.IsPure) :
    ∃ (n : ℕ) (f : Fin n → A.state →ₗ[ℂ] C.state)
      (hf : ∑ i, (f i).adjoint ∘ₗ f i = 1) (V : Fin n → (B ⟶ B)) (_ : ∀ i, IsUnitary (V i)),
      (LOCCProtocol.oneWay (.ofOperators f hf) V).Transforms ρ σ := by
  obtain ⟨φ, rfl⟩ := hp
  obtain ⟨_, I, V, hV, h⟩ := h
  obtain ⟨n, f, hf, g, rfl⟩ := I.exists_coarseGrain_ofOperators
  refine ⟨n, f, hf, V ∘ g, fun i => hV (g i), ?_⟩
  rw [LOCCProtocol.transforms_pure_iff_map_eq, LOCCProtocol.toChannel_oneWay,
    Instrument.tensorRight_coarseGrain, Instrument.postprocess_coarseGrain,
    Instrument.toChannel_coarseGrain] at h
  rw [LOCCProtocol.transforms_pure_iff_map_eq, LOCCProtocol.toChannel_oneWay]
  exact h

/-- Bob's initial marginal is a mixture of unitary images of his final marginal. -/
theorem OneWayLOCC.majorize {ρ : Density (A ⊗ B)} {σ : Density (C ⊗ B)}
    (h : ρ.OneWayLOCC σ) : ρ.partialTraceLeft.Majorize σ.partialTraceLeft := by
  obtain ⟨n, I, V, hV, h⟩ := h
  rw [LOCCProtocol.oneWay_transforms_iff] at h
  refine (majorize_iff_spectralExcess_le _ _).mpr fun t ht => ?_
  have hb := (I.tensorRight (QuantumChannel.id B)).spectralExcess_le_of_conditional ρ
    (QuantumChannel.partialTraceLeft C B) (t := t) (r := σ.partialTraceLeft.spectralExcess t)
    (fun i hi => by
      rw [QuantumChannel.map_partialTraceLeft, ← h i hi, QuantumChannel.partialTraceLeft_map_tensor,
        QuantumChannel.map_ofIsometry, spectralExcess_map _ _ ht])
  rwa [QuantumChannel.map_partialTraceLeft, Instrument.toChannel_tensorRight,
    QuantumChannel.partialTraceLeft_map_tensor, QuantumChannel.map_id] at hb

/-- For a pure input the marginal condition suffices, even for mixed targets. -/
theorem oneWayLOCC_iff_majorize (ψ : UnitState (A ⊗ B)) (σ : Density (C ⊗ B)) :
    (pure ψ).OneWayLOCC σ ↔ (pure ψ).partialTraceLeft.Majorize σ.partialTraceLeft := by
  refine ⟨OneWayLOCC.majorize, fun h => ?_⟩
  obtain ⟨ι, _, p, U, hU, hp, hs, he⟩ := h.exists_mixture_map
  let τ (i : ι) := ((QuantumChannel.id C).tensor (QuantumChannel.ofIsometry (U i))).map σ
  obtain ⟨I, hI⟩ := ψ.exists_instrument_of_right_marginal p hp hs τ (by
    simpa only [τ, QuantumChannel.partialTraceLeft_map_tensor, QuantumChannel.map_ofIsometry]
      using he)
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, I.reindex e, fun i => (U (e i))†, fun i => inferInstance, ?_⟩
  intro i hi
  let J := I.tensorRight (QuantumChannel.id B)
  have hc : J.conditional (pure ψ) (e i) hi = τ (e i) :=
    J.conditional_eq_of_branch_eq_smul _ _ _ (hI (e i))
  change ((QuantumChannel.id C).tensor (QuantumChannel.ofIsometry (U (e i))†)).map
    (J.conditional (pure ψ) (e i) hi) = σ
  rw [hc]
  unfold τ
  rw [← QuantumChannel.map_comp, ← QuantumChannel.tensor_comp, QuantumChannel.id_comp,
    ← QuantumChannel.ofIsometry_comp]
  simp only [IsIsometry.comp_dagger_eq_id, QuantumChannel.ofIsometry_id,
    QuantumChannel.tensor_id_id, QuantumChannel.map_id]

end Density

/-- Any deterministic finite LOCC conversion between pure states reduces to one message. -/
theorem LOCCProtocol.Transforms.oneWay {P : LOCCProtocol A B C B}
    {ψ : UnitState (A ⊗ B)} {φ : UnitState (C ⊗ B)}
    (h : P.Transforms (Density.pure ψ) (Density.pure φ)) :
    (Density.pure ψ).OneWayLOCC (Density.pure φ) := by
  rw [Density.oneWayLOCC_iff_majorize, Density.majorize_iff_spectralExcess_le]
  intro t ht
  rw [← Density.spectralExcess_partialTrace_eq (Density.isPure_pure φ) ht]
  exact (h.spectralExcess_le ht).2

/-- A fully resolved deterministic protocol preserves purity of its input. -/
theorem LOCCProtocol.Transforms.isPure_of_singleKraus {P : LOCCProtocol A B C B}
    {ψ : UnitState (A ⊗ B)} {σ : Density (C ⊗ B)}
    (h : P.Transforms (Density.pure ψ) σ)
    (hK : ∀ i, ∃ K : (A ⊗ B).state →ₗ[ℂ] (C ⊗ B).state,
      P.toInstrument.branch i = Superoperator.conjugate K) :
    σ.IsPure := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, P.toInstrument.probability (Density.pure ψ) i ≠ 0 by
      rw [Instrument.sum_probability]
      exact one_ne_zero)
  have hp := (P.toInstrument.probability_nonneg _ i).lt_of_ne (Ne.symm hi)
  obtain ⟨K, hK⟩ := hK i
  have he : P.toInstrument.branch i (Density.pure ψ).op =
      Operator.outer (K ψ.val) (K ψ.val) := by
    rw [hK, Density.op_pure, Superoperator.conjugate_outer]
  have hn : K ψ.val ≠ 0 := by
    intro hz
    apply hi
    rw [Instrument.probability_eq_zero_iff, he, hz]
    ext
    simp [Operator.outer_apply]
  let φ : UnitState (C ⊗ B) := ⟨NormedSpace.normalize (K ψ.val),
    inner_self_eq_one_of_norm_eq_one (NormedSpace.norm_normalize hn)⟩
  have hv : (‖K ψ.val‖ : ℂ) • φ.val = K ψ.val := by
    simpa only [Complex.coe_smul] using NormedSpace.norm_smul_normalize (K ψ.val)
  have hs : σ = Density.pure φ := by
    rw [← (P.transforms_iff_forall_transcript _ _).mp h i hp]
    apply P.toInstrument.conditional_eq_of_branch_eq_smul _ _ _ (a := (‖(‖K ψ.val‖ : ℂ)‖ ^ 2 : ℂ))
    rw [he, Density.op_pure, ← Operator.outer_smul_self, hv]
  exact ⟨φ, hs⟩

/-- Proposition 12.14 for a resolved protocol, with no purity premise on the target.
Use `Density.OneWayLOCC.exists_ofOperators` to resolve the output measurement. -/
theorem LOCCProtocol.Transforms.oneWay_of_singleKraus {P : LOCCProtocol A B C B}
    {ψ : UnitState (A ⊗ B)} {σ : Density (C ⊗ B)}
    (h : P.Transforms (Density.pure ψ) σ)
    (hK : ∀ i, ∃ K : (A ⊗ B).state →ₗ[ℂ] (C ⊗ B).state,
      P.toInstrument.branch i = Superoperator.conjugate K) :
    (Density.pure ψ).OneWayLOCC σ := by
  obtain ⟨φ, rfl⟩ := h.isPure_of_singleKraus hK
  exact h.oneWay

namespace LOCCProtocol

/-- Each local measurement records one outcome per Kraus operator, as in
Nielsen and Chuang, Proposition 12.14. The continuation may depend on the outcome. -/
def IsResolved {A B C D : Qudit} (P : LOCCProtocol A B C D) : Prop :=
  match P with
  | .terminal => True
  | .aliceMeasure _ I k =>
    (∃ f hf, I = Instrument.ofOperators f hf) ∧ ∀ i, (k i).IsResolved
  | .bobMeasure _ I k =>
    (∃ f hf, I = Instrument.ofOperators f hf) ∧ ∀ i, (k i).IsResolved
  | @aliceUnitary _ _ _ _ _ _ _ k => k.IsResolved
  | @bobUnitary _ _ _ _ _ _ _ k => k.IsResolved

private lemma conjugate_comp_left {H K L R : Qudit} (f : H.state →ₗ[ℂ] K.state)
    (g : (K ⊗ R).state →ₗ[ℂ] L.state) :
    ∃ T : (H ⊗ R).state →ₗ[ℂ] L.state, Superoperator.conjugate g ∘ₗ
      Superoperator.tensor (Superoperator.conjugate f) (LinearMap.id : Superoperator R R) =
        Superoperator.conjugate T := by
  rw [← Superoperator.conjugate_id R, ← Superoperator.conjugate_tensor,
    ← Superoperator.conjugate_comp]
  exact ⟨_, rfl⟩

private lemma conjugate_comp_right {H K L R : Qudit} (f : H.state →ₗ[ℂ] K.state)
    (g : (R ⊗ K).state →ₗ[ℂ] L.state) :
    ∃ T : (R ⊗ H).state →ₗ[ℂ] L.state, Superoperator.conjugate g ∘ₗ
      Superoperator.tensor (LinearMap.id : Superoperator R R) (Superoperator.conjugate f) =
        Superoperator.conjugate T := by
  rw [← Superoperator.conjugate_id R, ← Superoperator.conjugate_tensor,
    ← Superoperator.conjugate_comp]
  exact ⟨_, rfl⟩

/-- A complete transcript of resolved local measurements is a single Kraus map. -/
theorem IsResolved.singleKraus {D : Qudit} {P : LOCCProtocol A B C D} (h : P.IsResolved)
    (i : P.Transcript) : ∃ K : (A ⊗ B).state →ₗ[ℂ] (C ⊗ D).state,
      P.toInstrument.branch i = Superoperator.conjugate K := by
  induction P with
  | terminal => exact ⟨_, (Superoperator.conjugate_id _).symm⟩
  | aliceMeasure n I k ih | bobMeasure n I k ih =>
    rw [IsResolved] at h
    obtain ⟨⟨f, hf, rfl⟩, hk⟩ := h
    obtain ⟨j, t⟩ := i
    obtain ⟨g, hg⟩ := ih j (hk j) t
    rw [toInstrument]
    change ∃ _, (k j).toInstrument.branch t ∘ₗ _ = _
    rw [hg]
    first | exact conjugate_comp_left (f j) g | exact conjugate_comp_right (f j) g
  | aliceUnitary U k ih | bobUnitary U k ih =>
    rw [IsResolved] at h
    obtain ⟨g, hg⟩ := ih h i
    rw [toInstrument]
    change ∃ _, k.toInstrument.branch i ∘ₗ _ = _
    rw [hg]
    first | exact conjugate_comp_left U.hom g | exact conjugate_comp_right U.hom g

/-- Reduce a resolved two-way tree on a pure input to one resolved measurement
and one unitary per message, with no restriction on the stated target. -/
theorem Transforms.exists_oneWay_of_resolved {P : LOCCProtocol A B C B}
    {ψ : UnitState (A ⊗ B)} {σ : Density (C ⊗ B)}
    (h : P.Transforms (Density.pure ψ) σ) (hr : P.IsResolved) :
    ∃ (n : ℕ) (f : Fin n → A.state →ₗ[ℂ] C.state)
      (hf : ∑ i, (f i).adjoint ∘ₗ f i = 1) (V : Fin n → (B ⟶ B)) (_ : ∀ i, IsUnitary (V i)),
      (LOCCProtocol.oneWay (.ofOperators f hf) V).Transforms (Density.pure ψ) σ :=
  (h.oneWay_of_singleKraus hr.singleKraus).exists_ofOperators
    (h.isPure_of_singleKraus hr.singleKraus)

end LOCCProtocol

end Qudit
