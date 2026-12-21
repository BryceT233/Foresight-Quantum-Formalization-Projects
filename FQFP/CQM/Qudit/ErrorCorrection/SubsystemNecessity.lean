/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.ErrorCorrection.Channel
import FQFP.CQM.Qudit.Measurement.ClassicalRegister

/-!
# Inner products required by subsystem recovery

Fix a vector in the gauge subsystem. Appending it and then discarding the
gauge acts by the squared norm of that vector. Every Kraus branch therefore
acts as a scalar on the logical system, including for a zero gauge vector.
-/

public section

open CategoryTheory MonoidalCategory DaggerCategory
open scoped TensorProduct ComplexConjugate

namespace Qudit

variable {L G H : Qudit} {ι : Type*} [Fintype ι]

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

end Qudit
