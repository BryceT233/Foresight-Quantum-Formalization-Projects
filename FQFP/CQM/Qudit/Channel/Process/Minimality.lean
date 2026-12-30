/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/AffineBlochSpecification.lean and AxQM/NC/Ch8/Exercise8_33.lean:
SpecifiesAffineBloch, exists_affine_ne_zero_vanishing, four_le_card_of_specifiesAffineBloch
and exists_specifiesAffineBloch_card_four_onSphere are adapted in DeterminesChannels,
DeterminesChannels.iff_span, exists_ne_map_eq_of_card_lt, DeterminesChannels.finrank_sq_le_card
and exists_pure_determinesChannels. We use the annihilator of the input span in any dimension
and realize indistinguishable processes by binary measurements on actual states.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Process.Preparation
import FQFP.CQM.Qudit.Channel.Process.Classical
import FQFP.CQM.Qudit.Channel.Degradation.IsometryRecovery
import FQFP.CQM.Qudit.Measurement.Binary
import FQFP.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Minimum number of preparations for process tomography

Nielsen and Chuang, Exercise 8.33. An experiment records the complete output for each
input, with no reference system. A proper input span leaves a nonzero trace functional
undetected. Taking a self-adjoint component and scaling its positive and negative parts
gives two effects with identical statistics. Recording a binary outcome only requires
a two-dimensional subspace of the output. The dimension assumption matters because a
one-dimensional output admits just the trace channel.
-/

public section

open scoped ComplexOrder ComplexStarModule

namespace Qudit.Density

variable {H K : Qudit} {ι : Type*} {ρ : ι → Density H}

/-- Exact outputs on these inputs determine every channel to the given output space. -/
@[expose] def DeterminesChannels (ρ : ι → Density H) (K : Qudit) : Prop :=
  ∀ Φ Ψ : QuantumChannel H K, (∀ i, Φ.map (ρ i) = Ψ.map (ρ i)) → Φ = Ψ

namespace DeterminesChannels

/-- Spanning suffices for arbitrary outputs, including trivial ones. -/
theorem of_span (h : Submodule.span ℂ (Set.range fun i => (ρ i).op) = ⊤) :
    DeterminesChannels ρ K := fun _ _ he =>
  QuantumChannel.ext (LinearMap.ext_on_range h fun i => congrArg Density.op (he i))

private lemma qubit_output (h : DeterminesChannels ρ K) (hk : 2 ≤ Module.finrank ℂ K.state) :
    DeterminesChannels ρ Qubit := by
  let V : Qubit.state →ₗᵢ[ℂ] K.state :=
    LinearIsometry.ofFinrankLE (by rwa [finrank_std])
  let J := QuantumChannel.ofIsometry (ofLinearIsometry V)
  obtain ⟨D, hd⟩ := QuantumChannel.exists_leftInverse_ofIsometry (ofLinearIsometry V)
    (QuantumChannel.replacement K (pure (UnitState.ofBasis (ZBasis 2) 0)))
  intro Φ Ψ he
  have e := h (J.comp Φ) (J.comp Ψ) fun i => by
    rw [QuantumChannel.map_comp, QuantumChannel.map_comp, he i]
  simpa only [← QuantumChannel.comp_assoc, J, hd, QuantumChannel.id_comp] using
    congrArg D.comp e

private lemma effect_ext (h : DeterminesChannels ρ Qubit)
    {E F : Set.Icc (0 : Operator H) 1}
    (he : ∀ i, (ρ i).expectationComplex E.val = (ρ i).expectationComplex F.val) :
    E.val = F.val := by
  suffices POVM.binary E = POVM.binary F from
    congrArg (fun M : POVM H (Fin 2) => M.op 0) this
  apply POVM.outcomeChannel_injective (ZBasis 2)
  apply h
  intro i
  apply Density.ext
  have hi : (E.val * (ρ i).op).trace = (F.val * (ρ i).op).trace := he i
  simp only [QuantumChannel.op_map, POVM.outcomeChannel_apply, Fin.sum_univ_two, POVM.binary,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_mul, map_sub, hi]

private lemma selfAdjoint_eq_zero (h : DeterminesChannels ρ Qubit) {A : Operator H}
    (ha : IsSelfAdjoint A) (hz : ∀ i, (ρ i).expectationComplex A = 0) : A = 0 := by
  let t := max ‖A⁺‖ ‖A⁻‖ + 1
  have ht : 0 < t := by unfold t; positivity
  have bound (B : Operator H) (hb : 0 ≤ B) (hn : ‖B‖ ≤ max ‖A⁺‖ ‖A⁻‖) :
      t⁻¹ • B ∈ Set.Icc (0 : Operator H) 1 := by
    have hp := smul_nonneg (inv_nonneg.mpr ht.le) hb
    refine ⟨hp, (CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mp ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_le_iff₀ ht, mul_one]
    exact hn.trans (le_add_of_nonneg_right zero_le_one)
  have he := h.effect_ext
    (E := ⟨_, bound _ (CFC.posPart_nonneg A) (le_max_left ..)⟩)
    (F := ⟨_, bound _ (CFC.negPart_nonneg A) (le_max_right ..)⟩) (fun i => by
      apply sub_eq_zero.mp
      rw [expectationComplex, expectationComplex, ← map_sub, ← sub_mul, ← smul_sub,
        CFC.posPart_sub_negPart A ha, smul_mul_assoc, ← Complex.coe_smul, map_smul,
        Complex.coe_smul]
      exact (congrArg (t⁻¹ • ·) (hz i)).trans (smul_zero _))
  exact (CFC.posPart_sub_negPart A ha).symm.trans
    (sub_eq_zero.mpr (smul_right_injective _ (inv_ne_zero ht.ne') he))

private lemma eq_zero (h : DeterminesChannels ρ Qubit) {A : Operator H}
    (hz : ∀ i, (ρ i).expectationComplex A = 0) : A = 0 := by
  have split (i : ι) : (ρ i).expectationComplex (ℜ A) = 0 ∧
      (ρ i).expectationComplex (ℑ A) = 0 := by
    have e := hz i
    rw [← realPart_add_I_smul_imaginaryPart A, expectationComplex, add_mul, smul_mul_assoc,
      Operator.trace, map_add, map_smul, smul_eq_mul] at e
    change (ρ i).expectationComplex (ℜ A) + Complex.I * (ρ i).expectationComplex (ℑ A) = 0 at e
    have hr := (ρ i).expectationComplex_im_eq_zero (ℜ A).property
    have hi := (ρ i).expectationComplex_im_eq_zero (ℑ A).property
    exact ⟨Complex.ext (by simpa [hi] using congrArg Complex.re e) hr,
      Complex.ext (by simpa [hr] using congrArg Complex.im e) hi⟩
  rw [← realPart_add_I_smul_imaginaryPart A,
    h.selfAdjoint_eq_zero (ℜ A).property (fun i => (split i).1),
    h.selfAdjoint_eq_zero (ℑ A).property (fun i => (split i).2), smul_zero, add_zero]

/-- With room for a binary outcome, physical channel tomography is equivalent to
spanning the full complex operator space, even with mixed or repeated inputs. -/
theorem iff_span (hk : 2 ≤ Module.finrank ℂ K.state) :
    DeterminesChannels ρ K ↔ Submodule.span ℂ (Set.range fun i => (ρ i).op) = ⊤ := by
  refine ⟨fun h => Submodule.dualAnnihilator_eq_bot_iff.mp ?_, of_span⟩
  let T := (LinearMap.mul ℂ (Operator H)).compr₂ (LinearMap.trace ℂ H.state)
  have hinj : Function.Injective T := fun _ _ he =>
    Operator.ext_trace fun B => LinearMap.congr_fun he B
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_linearMap_self])).mp hinj
  apply eq_bot_iff.mpr
  intro f hf
  obtain ⟨A, rfl⟩ := hsurj f
  have ha : A = 0 := (h.qubit_output hk).eq_zero fun i =>
    (Submodule.mem_dualAnnihilator _).mp hf _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [ha, map_zero]
  exact Submodule.zero_mem _

/-- At least d² inputs are necessary to identify channels with d-dimensional input
and at least two output dimensions. -/
theorem finrank_sq_le_card [Fintype ι] (h : DeterminesChannels ρ K)
    (hk : 2 ≤ Module.finrank ℂ K.state) :
    Module.finrank ℂ H.state ^ 2 ≤ Fintype.card ι := by
  have hd := finrank_range_le_card (R := ℂ) fun i => (ρ i).op
  rw [Set.finrank, (iff_span hk).mp h, finrank_top] at hd
  change Module.finrank ℂ (H.state →ₗ[ℂ] H.state) ≤ _ at hd
  rw [Module.finrank_linearMap] at hd
  exact (sq _).trans_le hd

/-- No preparations are needed for a trivial output. This also covers a
zero-dimensional output, where the set of channels may be empty. -/
theorem of_finrank_le_one (hk : Module.finrank ℂ K.state ≤ 1) :
    DeterminesChannels ρ K := by
  have hd : Module.finrank ℂ (K.state →ₗ[ℂ] K.state) ≤ 1 := by
    rw [Module.finrank_linearMap]
    exact (Nat.mul_le_mul hk hk).trans (by decide)
  obtain ⟨B, hb⟩ := finrank_le_one_iff.mp hd
  intro Φ Ψ _
  apply QuantumChannel.ext_map_pure
  intro v
  have unique (σ : Density K) : σ.op = (LinearMap.trace ℂ K.state B)⁻¹ • B := by
    obtain ⟨c, hc⟩ := hb σ.op
    have e := σ.trace_one
    rw [← hc, Operator.trace, map_smul, smul_eq_mul] at e
    rw [← hc, ← eq_inv_of_mul_eq_one_left e]
  exact Density.ext ((unique _).trans (unique _).symm)

end DeterminesChannels

/-- Fewer than d² probes always miss some pair of distinct physical channels. -/
theorem exists_ne_map_eq_of_card_lt [Fintype ι] (ρ : ι → Density H)
    (hk : 2 ≤ Module.finrank ℂ K.state) (hc : Fintype.card ι < Module.finrank ℂ H.state ^ 2) :
    ∃ Φ Ψ : QuantumChannel H K, Φ ≠ Ψ ∧ ∀ i, Φ.map (ρ i) = Ψ.map (ρ i) := by
  by_contra! h
  exact hc.not_ge (DeterminesChannels.finrank_sq_le_card
    (ρ := ρ) (K := K) (fun Φ Ψ he => by
      by_contra hn
      obtain ⟨i, hi⟩ := h Φ Ψ hn
      exact hi (he i)) hk)

/-- A fixed family of d² pure inputs suffices for every output space. -/
theorem exists_pure_determinesChannels (H : Qudit) :
    ∃ v : Fin (Module.finrank ℂ H.state ^ 2) → UnitState H,
      ∀ K, DeterminesChannels (fun i => pure (v i)) K := by
  let b := stdOrthonormalBasis ℂ H.state
  let e := (finProdFinEquiv (m := Module.finrank ℂ H.state) (n := Module.finrank ℂ H.state)).trans
    (finCongr (sq _).symm)
  exact ⟨UnitState.tomographyPreparation b ∘ e.symm, fun K Φ Ψ =>
    QuantumChannel.ext_map_preparations
      ((UnitState.tomographyPreparation_complete b).comp_surjective e.symm.surjective)⟩

end Qudit.Density
