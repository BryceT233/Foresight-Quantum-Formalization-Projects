/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/InnerProductSpace/EntanglementFidelity.lean and AxQM/NC/Ch9/Problem9_2.lean
  entanglementFidelity and entanglementFidelity_eq_of_krausSumₗ_eq correspond to
  Density.entanglementFidelity and entanglementFidelity_eq_sum, defined via purification.
  exists_krausSumₗ_eq_entanglementFidelity_eq_normSq_trace becomes
  exists_kraus_entanglementFidelity_eq. We rotate the trace vector by Gram extension
  to any chosen label, including when the vector is zero.
ToMathlib/Analysis/InnerProductSpace/EntanglementFidelityBound.lean
  re_inner_krausSumₗ_rankOne_self becomes fidelity_sq_map_pure_eq_sum with independent
  input and target vectors, including channels between different systems.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.FidelityChannel
public import FQFP.CQM.Qudit.Channel.Composite
public import FQFP.CQM.Qudit.State.OperatorVariance
import FQFP.Analysis.InnerProductSpace.GramFamily
import FQFP.CQM.Qudit.Channel.KrausMixing

/-!
# Entanglement fidelity and Kraus expectations

Nielsen and Chuang, §9.3, equations (9.128)–(9.135) and Problem 9.2.
The squared fidelity with a purification is independent of the reference.
A single Kraus expectation gives a lower bound that is sharp after a unitary
change of the Kraus family. The change can depend on the input density.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Qudit.Density

variable {H K R : Qudit} {ι : Type*} [Fintype ι]

/-- Entanglement fidelity of a round trip, in the squared convention. -/
def entanglementFidelity (ρ : Density H) (Φ : QuantumChannel H H) : ℝ :=
  let τ := pure ρ.purify
  (((Φ.tensor (.id H)).map τ).fidelity τ) ^ 2

/-- Squared fidelity of a pure channel input with any pure target, in Kraus form. -/
theorem fidelity_sq_map_pure_eq_sum (Φ : QuantumChannel H K) (u : UnitState H) (v : UnitState K)
    (f : ι → H.state →ₗ[ℂ] K.state) (hf : Φ.toSuperoperator = Superoperator.kraus f) :
    ((Φ.map (pure u)).fidelity (pure v)) ^ 2 = ∑ i, ‖inner ℂ v.val (f i u.val)‖ ^ 2 := by
  rw [fidelity_pure_sq, expectation, expectationComplex, Operator.trace, LinearMap.trace_mul_comm]
  change (Φ.toSuperoperator (Operator.outer u.val u.val) *
    Operator.outer v.val v.val).trace.re = _
  rw [Operator.trace_mul_outer, hf, Superoperator.kraus, LinearMap.sum_apply]
  simp only [Superoperator.conjugate_apply, Operator.comp_outer_comp_adjoint,
    LinearMap.sum_apply, inner_sum, Complex.re_sum, Operator.inner_outer_self,
    Complex.ofReal_re, norm_inner_symm (f _ _)]

private lemma kraus_tensor_id (Φ : QuantumChannel H H) (R : Qudit)
    (f : ι → Operator H) (hf : Φ.toSuperoperator = Superoperator.kraus f) :
    (Φ.tensor (.id R)).toSuperoperator =
      Superoperator.kraus (fun i => Operator.tensor (f i) (1 : Operator R)) := by
  change Superoperator.tensor Φ.toSuperoperator (LinearMap.id : Superoperator R R) = _
  rw [hf, Superoperator.kraus, Superoperator.tensor_sum_left, Superoperator.kraus]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Superoperator.conjugate_id R, ← Superoperator.conjugate_tensor]
  rfl

private lemma fidelity_sq_map_purification_eq_sum (ρ : Density H) (Φ : QuantumChannel H H)
    (ψ : UnitState (H ⊗ K)) (hψ : (pure ψ).partialTraceRight = ρ)
    (f : ι → Operator H) (hf : Φ.toSuperoperator = Superoperator.kraus f) :
    (((Φ.tensor (.id K)).map (pure ψ)).fidelity (pure ψ)) ^ 2 =
      ∑ i, ‖ρ.expectationComplex (f i)‖ ^ 2 := by
  rw [fidelity_sq_map_pure_eq_sum _ _ _ _ (kraus_tensor_id Φ K f hf), ← hψ]
  simp only [expectationComplex_partialTraceRight, expectationComplex_pure]

/-- The squared root fidelity on the reference equals the Kraus trace formula.
In particular the sum is independent of the chosen Kraus representation. -/
theorem entanglementFidelity_eq_sum (ρ : Density H) (Φ : QuantumChannel H H)
    (f : ι → Operator H) (hf : Φ.toSuperoperator = Superoperator.kraus f) :
    ρ.entanglementFidelity Φ = ∑ i, ‖ρ.expectationComplex (f i)‖ ^ 2 :=
  fidelity_sq_map_purification_eq_sum ρ Φ ρ.purify ρ.partialTraceRight_pure_purify f hf

/-- On a pure input the entanglement fidelity is the ordinary squared fidelity. -/
theorem entanglementFidelity_pure (u : UnitState H) (Φ : QuantumChannel H H) :
    (pure u).entanglementFidelity Φ = (Φ.map (pure u)).fidelity (pure u) ^ 2 := by
  obtain ⟨_, f, hf, _⟩ := Φ.exists_kraus
  rw [entanglementFidelity_eq_sum _ Φ f hf, fidelity_sq_map_pure_eq_sum Φ _ _ f hf]
  simp only [expectationComplex_pure]

/-- Any purification computes entanglement fidelity, even on a smaller reference. -/
theorem entanglementFidelity_eq_of_purification (ρ : Density H) (Φ : QuantumChannel H H)
    (ψ : UnitState (H ⊗ K)) (hψ : (pure ψ).partialTraceRight = ρ) :
    ρ.entanglementFidelity Φ = (((Φ.tensor (.id K)).map (pure ψ)).fidelity (pure ψ)) ^ 2 := by
  obtain ⟨_, f, hf, _⟩ := Φ.exists_kraus
  rw [entanglementFidelity_eq_sum ρ Φ f hf, fidelity_sq_map_purification_eq_sum ρ Φ ψ hψ f hf]

/-- Discarding the purifying system bounds entanglement fidelity by squared state fidelity. -/
theorem entanglementFidelity_le_fidelity_sq (ρ : Density H) (Φ : QuantumChannel H H) :
    ρ.entanglementFidelity Φ ≤ ((Φ.map ρ).fidelity ρ) ^ 2 := by
  let τ := pure ρ.purify
  have h := (QuantumChannel.partialTraceRight H H).fidelity_sq_le_map
    ((Φ.tensor (.id H)).map τ) τ
  rwa [QuantumChannel.map_partialTraceRight, QuantumChannel.map_partialTraceRight,
    QuantumChannel.partialTraceRight_map_tensor, show τ.partialTraceRight = ρ from
      ρ.partialTraceRight_pure_purify] at h

/-- Leaving a reference untouched makes entanglement fidelity depend only on the input
marginal of the system that went through the channel. -/
theorem entanglementFidelity_tensor_id (ρ : Density (H ⊗ R)) (Φ : QuantumChannel H H) :
    ρ.entanglementFidelity (Φ.tensor (.id R)) = ρ.partialTraceRight.entanglementFidelity Φ := by
  obtain ⟨n, f, hf, _⟩ := Φ.exists_kraus
  rw [entanglementFidelity_eq_sum _ _ _ (kraus_tensor_id Φ R f hf),
    entanglementFidelity_eq_sum _ _ _ hf]
  simp only [expectationComplex_partialTraceRight]

/-- Each squared Kraus expectation is a lower bound on entanglement fidelity. -/
theorem norm_expectationComplex_sq_le_entanglementFidelity (ρ : Density H)
    (Φ : QuantumChannel H H) (f : ι → Operator H)
    (hf : Φ.toSuperoperator = Superoperator.kraus f) (i : ι) :
    ‖ρ.expectationComplex (f i)‖ ^ 2 ≤ ρ.entanglementFidelity Φ := by
  rw [entanglementFidelity_eq_sum ρ Φ f hf]
  exact Finset.single_le_sum (f := fun j => ‖ρ.expectationComplex (f j)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- Rotate a Kraus family so only the selected branch contributes to the fidelity.
The labels, hence also the size of a minimal representation, are preserved. -/
theorem exists_kraus_entanglementFidelity_eq (ρ : Density H) (Φ : QuantumChannel H H)
    (f : ι → Operator H) (hf : Φ.toSuperoperator = Superoperator.kraus f) (i : ι) :
    ∃ g : ι → Operator H, Φ.toSuperoperator = Superoperator.kraus g ∧
      (∀ j, j ≠ i → ρ.expectationComplex (g j) = 0) ∧
      ρ.entanglementFidelity Φ = ‖ρ.expectationComplex (g i)‖ ^ 2 := by
  classical
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 fun j => ρ.expectationComplex (f j)
  let w : EuclideanSpace ℂ ι := EuclideanSpace.single i (‖v‖ : ℂ)
  have hw : ‖w‖ = ‖v‖ := by simp [w]
  obtain ⟨V, hV⟩ := exists_linearIsometry_of_inner_eq (𝕜 := ℂ)
    (fun _ : Unit => v) (fun _ => w) (by simp [inner_self_eq_norm_sq_to_K, hw]) le_rfl
  let L := LinearIsometryEquiv.ofSurjective V (LinearMap.surjective_of_injective V.injective)
  let b := EuclideanSpace.basisFun ι ℂ
  let U := L.toMatrix b.toBasis b.toBasis
  let g := fun j => ∑ k, U j k • f k
  have hg : Φ.toSuperoperator = Superoperator.kraus g := hf.trans
    (Superoperator.kraus_eq_of_isometry U
      (Matrix.mem_unitaryGroup_iff'.mp (L.toMatrix_mem_unitaryGroup b b)) (fun _ => rfl)).symm
  have ht (j : ι) : ρ.expectationComplex (g j) = w j := by
    have hu := congrFun (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis L.toLinearMap v) j
    rw [show L.toLinearMap v = w from hV ()] at hu
    simpa only [g, expectationComplex, Finset.sum_mul, smul_mul_assoc, Operator.trace,
      map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, b, U,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, v] using hu
  refine ⟨g, hg, fun j hj => ?_, ?_⟩
  · rw [ht]
    simp [w, hj]
  rw [ht, entanglementFidelity_eq_sum ρ Φ f hf]
  simp [w, EuclideanSpace.norm_sq_eq, v]

end Qudit.Density
