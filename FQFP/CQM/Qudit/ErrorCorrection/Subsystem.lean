/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.ErrorCorrection.Channel

/-!
# Error correction for a logical subsystem

An isometry encodes a logical system and a gauge system together. The decoder
must recover the logical state on arbitrary joint inputs, including correlations
with outside references. No output is required for the gauge system.

The scalar in the ordinary Knill–Laflamme condition becomes an operator on the
gauge system. To build the decoder, fix a logical unit vector and use its error
images as the output of a channel from the gauge system to the environment.
-/

@[expose] public section

open CategoryTheory MonoidalCategory DaggerCategory
open scoped TensorProduct

namespace Qudit

variable {L G H : Qudit} {ι : Type*}

/-- On the encoded space the compressed error products act only on the gauge. -/
def SubsystemKnillLaflamme (V : L ⊗ G ⟶ H) (E : ι → Operator H) : Prop :=
  ∀ i j, ∃ B : Operator G, (E i ∘ₗ V.hom).adjoint ∘ₗ (E j ∘ₗ V.hom) = Operator.tensor 1 B

/-- Decode only the logical subsystem, with no promise on the incoming gauge state. -/
def QuantumChannel.RecoversSubsystem (D : QuantumChannel H L) (V : L ⊗ G ⟶ H)
    [IsIsometry V] (N : QuantumChannel H H) : Prop :=
  D.comp (N.comp (.ofIsometry V)) = QuantumChannel.partialTraceRight L G

/-- Logical recovery preserves correlations with every external reference even
when the gauge, logical system and reference start in a joint state. -/
theorem QuantumChannel.RecoversSubsystem.map_tensor_id {D : QuantumChannel H L}
    {V : L ⊗ G ⟶ H} [IsIsometry V] {N : QuantumChannel H H}
    (h : D.RecoversSubsystem V N) (T : Qudit) (ρ : Density ((L ⊗ G) ⊗ T)) :
    let ref := QuantumChannel.id T
    let encoded := ((QuantumChannel.ofIsometry V).tensor ref).map ρ
    (D.tensor ref).map ((N.tensor ref).map encoded) =
      ((QuantumChannel.partialTraceRight L G).tensor ref).map ρ := by
  intro ref encoded
  unfold encoded ref
  rw [← map_comp, ← map_comp, ← tensor_comp, ← tensor_comp, comp_assoc, h, id_comp, id_comp]

/-! ## Necessary inner product identities -/

section Necessity

open scoped ComplexConjugate

variable [Fintype ι]

/-- Every Kraus representation of partial trace acts branchwise by a scalar
on the logical factor for each fixed input vector on the discarded factor. -/
theorem Superoperator.exists_smul_of_kraus_eq_partialTraceRight
    {f : ι → (L ⊗ G).state →ₗ[ℂ] L.state}
    (h : kraus f = Operator.partialTraceRight) (i : ι) (u : G.state) :
    ∃ c : ℂ, ∀ x : L.state, f i (x ⊗ₜ[ℂ] u) = c • x := by
  let W : L.state →ₗ[ℂ] (L ⊗ G).state := (TensorProduct.mk ℂ L.state G.state).flip u
  have he : kraus (fun j => f j ∘ₗ W) =
      conjugate ((‖u‖ : ℂ) • (LinearMap.id : Operator L)) := by
    rw [← kraus_comp_conjugate, h, conjugate_smul, conjugate_id]
    apply LinearMap.ext
    intro A
    rw [LinearMap.comp_apply, show conjugate W A = _ from conjugate_tensorInsertion u A,
      Operator.partialTraceRight_tensor, Operator.trace_outer, inner_self_eq_norm_sq_to_K,
      Complex.conj_ofReal, LinearMap.smul_apply, LinearMap.id_apply, pow_two]
    rfl
  obtain ⟨c, hc⟩ := exists_smul_of_kraus_eq_conjugate he i
  rw [smul_smul] at hc
  exact ⟨c * ‖u‖, fun x => LinearMap.congr_fun hc x⟩

/-- If a decoder always restores the logical subsystem, the inner products
of corrupted codewords factor through the logical inner product. The scalar
can depend on both error labels and both gauge vectors. -/
theorem subsystem_inner_of_corrects (V : L ⊗ G ⟶ H) [IsIsometry V]
    (E : ι → Operator H) (hE : ∑ i, (E i).adjoint ∘ₗ E i = 1) (D : QuantumChannel H L)
    (h : D.comp ((QuantumChannel.ofKraus E hE).comp (.ofIsometry V)) =
      QuantumChannel.partialTraceRight L G) :
    ∀ (i j : ι) (u v : G.state), ∃ c : ℂ, ∀ x y : L.state,
      inner ℂ (E i (V.hom (x ⊗ₜ[ℂ] u))) (E j (V.hom (y ⊗ₜ[ℂ] v))) = c * inner ℂ x y := by
  obtain ⟨n, R, hr, hR⟩ := D.exists_kraus
  have he : D.toSuperoperator ∘ₗ Superoperator.kraus E ∘ₗ Superoperator.conjugate V.hom =
      Operator.partialTraceRight :=
    congrArg (fun Φ : QuantumChannel (L ⊗ G) L => Φ.toSuperoperator) h
  rw [hr, Superoperator.kraus_comp_conjugate, Superoperator.kraus_comp_kraus] at he
  intro i j u v
  choose a ha using fun k : Fin n =>
    Superoperator.exists_smul_of_kraus_eq_partialTraceRight he (k, i) u
  choose b hb using fun k : Fin n =>
    Superoperator.exists_smul_of_kraus_eq_partialTraceRight he (k, j) v
  refine ⟨∑ k, conj (a k) * b k, fun x y => ?_⟩
  rw [(LinearMap.sum_adjoint_comp_eq_one_iff_inner R).mp hR, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [LinearMap.comp_apply] at ha hb
  rw [ha k x, hb k y, inner_smul_left, inner_smul_right, mul_assoc]

end Necessity

/-! ## Constructing a decoder and proving the criterion -/

variable {V : L ⊗ G ⟶ H} {E : ι → Operator H}

/-- Matrix elements on elementary tensors determine each compressed error product. -/
private theorem compressed_eq_iff (V : L ⊗ G ⟶ H) (E : ι → Operator H) (i j : ι)
    (B : Operator G) :
    (E i ∘ₗ V.hom).adjoint ∘ₗ (E j ∘ₗ V.hom) = Operator.tensor 1 B ↔
      ∀ (x y : L.state) (u v : G.state),
      inner ℂ (E i (V.hom (x ⊗ₜ[ℂ] u))) (E j (V.hom (y ⊗ₜ[ℂ] v))) =
        inner ℂ x y * inner ℂ u (B v) := by
  let A := (E i ∘ₗ V.hom).adjoint ∘ₗ (E j ∘ₗ V.hom)
  have he (x y : L.state) (u v : G.state) :
      inner ℂ (x ⊗ₜ[ℂ] u) (A (y ⊗ₜ[ℂ] v)) =
        inner ℂ (E i (V.hom (x ⊗ₜ[ℂ] u))) (E j (V.hom (y ⊗ₜ[ℂ] v))) := by
    unfold A
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    rfl
  constructor
  · intro h x y u v
    rw [← he, show A = Operator.tensor 1 B from h, Operator.tensor_apply, TensorProduct.inner_tmul]
    rfl
  · intro h
    apply TensorProduct.ext'
    intro y v
    apply InnerProductSpace.ext_inner_left_basis
      ((stdOrthonormalBasis ℂ L.state).tensorProduct (stdOrthonormalBasis ℂ G.state)).toBasis
    rintro ⟨a, b⟩
    rw [OrthonormalBasis.coe_toBasis, OrthonormalBasis.tensorProduct_apply,
      Operator.tensor_apply, TensorProduct.inner_tmul]
    exact (he _ y _ v).trans (h _ _ _ _)

variable [Nontrivial L.state]

private noncomputable def testInput (L : Qudit) [Nontrivial L.state] : UnitState L :=
  UnitState.ofBasis (stdOrthonormalBasis ℂ L.state) ⟨0, Module.finrank_pos⟩

private noncomputable def gaugeMap (V : L ⊗ G ⟶ H) (E : ι → Operator H) (i : ι) :
    G.state →ₗ[ℂ] H.state :=
  E i ∘ₗ V.hom ∘ₗ TensorProduct.mk ℂ L.state G.state (testInput L)

private theorem gaugeMap_apply (i : ι) (u : G.state) :
    gaugeMap V E i u = E i (V.hom ((testInput L).val ⊗ₜ[ℂ] u)) := rfl

/-- A fixed logical input determines all the gauge inner products. -/
private theorem subsystem_iff_gram :
    SubsystemKnillLaflamme V E ↔ ∀ (i j : ι) (x y : L.state) (u v : G.state),
      inner ℂ (E i (V.hom (x ⊗ₜ[ℂ] u))) (E j (V.hom (y ⊗ₜ[ℂ] v))) =
        inner ℂ x y * inner ℂ (gaugeMap V E i u) (gaugeMap V E j v) := by
  constructor
  · intro h i j x y u v
    obtain ⟨B, hb⟩ := h i j
    have hc := (compressed_eq_iff V E i j B).mp hb
    rw [gaugeMap_apply, gaugeMap_apply, hc, hc, UnitState.inner_self, one_mul]
  · intro h i j
    refine ⟨(gaugeMap V E i).adjoint ∘ₗ gaugeMap V E j,
      (compressed_eq_iff V E i j _).mpr fun x y u v => ?_⟩
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, h]

/-- Separate the logical state from the corrupted gauge by an isometry that
works simultaneously on every error image. -/
private theorem exists_gauge_isometry (h : SubsystemKnillLaflamme V E) :
    ∃ (W : H ⟶ L ⊗ H) (_ : IsIsometry W), ∀ i,
      W.hom ∘ₗ E i ∘ₗ V.hom = TensorProduct.map LinearMap.id (gaugeMap V E i) := by
  let f (p : ι × L.state × G.state) := E p.1 (V.hom (p.2.1 ⊗ₜ[ℂ] p.2.2))
  let g (p : ι × L.state × G.state) := p.2.1 ⊗ₜ[ℂ] gaugeMap V E p.1 p.2.2
  have he (p q) : inner ℂ (f p) (f q) = inner ℂ (g p) (g q) := by
    unfold g
    rw [TensorProduct.inner_tmul]
    exact subsystem_iff_gram.mp h _ _ _ _ _ _
  obtain ⟨W, hw⟩ := exists_linearIsometry_of_inner_eq f g he (by
    rw [Module.finrank_tensorProduct]
    exact Nat.le_mul_of_pos_left _ Module.finrank_pos)
  exact ⟨ofLinearIsometry W, inferInstance, fun i => TensorProduct.ext' fun x u => hw (i, x, u)⟩

variable [Fintype ι] [IsIsometry V]

private theorem gaugeMap_normalized (V : L ⊗ G ⟶ H) [IsIsometry V] (E : ι → Operator H)
    (hE : ∑ i, (E i).adjoint ∘ₗ E i = 1) :
    ∑ i, (gaugeMap V E i).adjoint ∘ₗ gaugeMap V E i = 1 := by
  rw [LinearMap.sum_adjoint_comp_eq_one_iff_inner]
  intro u v
  simp only [gaugeMap_apply]
  rw [← (LinearMap.sum_adjoint_comp_eq_one_iff_inner E).mp hE, inner_map_map_of_isIsometry,
    TensorProduct.inner_tmul (𝕜 := ℂ) (E := L.state) (F := G.state), UnitState.inner_self, one_mul]

/-- A coherent decoder leaves the logical channel untouched and sends the gauge
through a separate channel, before the latter is discarded. -/
theorem SubsystemKnillLaflamme.exists_decoder (h : SubsystemKnillLaflamme V E)
    (hE : ∑ i, (E i).adjoint ∘ₗ E i = 1) :
    ∃ D : QuantumChannel H L, D.RecoversSubsystem V (.ofKraus E hE) := by
  obtain ⟨W, hW, hw⟩ := exists_gauge_isometry h
  let S := QuantumChannel.ofKraus (gaugeMap V E) (gaugeMap_normalized V E hE)
  have he : (QuantumChannel.ofIsometry W).comp
      ((QuantumChannel.ofKraus E hE).comp (.ofIsometry V)) = (QuantumChannel.id L).tensor S := by
    apply QuantumChannel.ext
    change Superoperator.conjugate W.hom ∘ₗ Superoperator.kraus E ∘ₗ
      Superoperator.conjugate V.hom =
      Superoperator.tensor LinearMap.id (Superoperator.kraus (gaugeMap V E))
    rw [Superoperator.kraus_comp_conjugate]
    apply LinearMap.ext
    intro A
    simp only [Superoperator.kraus, Superoperator.tensor_sum_right, LinearMap.comp_apply,
      LinearMap.sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi := congrArg (Superoperator.conjugate (H := L ⊗ G) (K := L ⊗ H)) (hw i)
    rw [Superoperator.conjugate_comp, Superoperator.conjugate_tensor,
      Superoperator.conjugate_id] at hi
    exact LinearMap.congr_fun hi A
  refine ⟨(QuantumChannel.partialTraceRight L H).comp (.ofIsometry W), ?_⟩
  rw [QuantumChannel.RecoversSubsystem, QuantumChannel.comp_assoc, he,
    QuantumChannel.partialTraceRight_comp_tensor, QuantumChannel.id_comp]

/-- Subsystem Knill–Laflamme criterion for a nonzero logical system. The gauge
can be discarded and need never be initialized in a known state. -/
theorem subsystemKnillLaflamme_iff_exists_decoder (V : L ⊗ G ⟶ H) [IsIsometry V]
    (E : ι → Operator H) (hE : ∑ i, (E i).adjoint ∘ₗ E i = 1) :
    SubsystemKnillLaflamme V E ↔
      ∃ D : QuantumChannel H L, D.RecoversSubsystem V (.ofKraus E hE) := by
  refine ⟨fun h => h.exists_decoder hE, ?_⟩
  rintro ⟨D, hD⟩
  apply subsystem_iff_gram.mpr
  intro i j x y u v
  obtain ⟨c, hc⟩ := subsystem_inner_of_corrects V E hE D hD i j u v
  rw [gaugeMap_apply, gaugeMap_apply, hc, hc, UnitState.inner_self, mul_one, mul_comm]

end Qudit
