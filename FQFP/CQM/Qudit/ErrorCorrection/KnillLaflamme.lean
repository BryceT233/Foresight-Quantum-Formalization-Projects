/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.ErrorCorrection.Basic
public import FQFP.CQM.Qudit.Channel.Dilation.Basic
public import FQFP.CQM.Qudit.Channel.KrausComposition

/-!
# Coherent recovery from the Knill–Laflamme conditions

Fix one logical unit vector and use its error images as syndrome vectors. The
Knill–Laflamme conditions say that replacing every corrupted codeword by the
original codeword tensored with its syndrome preserves all pairwise inner products.
An isometry therefore implements this replacement on the entire error span.
Discarding the syndrome gives a trace-preserving recovery on the physical system.
-/

public section

open CategoryTheory MonoidalCategory DaggerCategory
open scoped TensorProduct

namespace Qudit

variable {L H : Qudit} {ι τ : Type*} {V : L ⟶ H} {E : ι → Operator H}

/-- Separate the logical data from the error label by one isometry. The syndrome
vectors may vanish or be linearly dependent, and the index type can be infinite. -/
theorem KnillLaflamme.exists_syndrome_isometry [IsIsometry V] (h : KnillLaflamme V E) :
    ∃ (s : ι → H.state) (W : H ⟶ H ⊗ H) (_ : IsIsometry W),
      ∀ i x, W.hom (E i (V.hom x)) = V.hom x ⊗ₜ[ℂ] s i := by
  obtain ⟨s, hs⟩ : ∃ s : ι → H.state, ∀ i j x y,
      inner ℂ (E i (V.hom x)) (E j (V.hom y)) = inner ℂ x y * inner ℂ (s i) (s j) := by
    rcases subsingleton_or_nontrivial L.state with hL | hL
    · exact ⟨fun _ => 0, fun i j x y => by simp [Subsingleton.elim x 0]⟩
    let u : UnitState L := UnitState.ofBasis (stdOrthonormalBasis ℂ L.state)
      ⟨0, Module.finrank_pos⟩
    refine ⟨fun i => E i (V.hom u), fun i j x y => ?_⟩
    obtain ⟨c, hc⟩ := (knillLaflamme_iff_inner V E).mp h i j
    rw [hc, hc, u.inner_self, mul_one, mul_comm]
  let f (p : ι × L.state) := E p.1 (V.hom p.2)
  let g (p : ι × L.state) : (H ⊗ H).state := V.hom p.2 ⊗ₜ[ℂ] s p.1
  have hg (p q : ι × L.state) : inner ℂ (f p) (f q) = inner ℂ (g p) (g q) := by
    change _ = inner ℂ (V.hom p.2 ⊗ₜ[ℂ] s p.1) (V.hom q.2 ⊗ₜ[ℂ] s q.1)
    rw [TensorProduct.inner_tmul, inner_map_map_of_isIsometry]
    exact hs _ _ _ _
  have hd : Module.finrank ℂ H.state ≤ Module.finrank ℂ (H ⊗ H).state := by
    change _ ≤ Module.finrank ℂ (H.state ⊗[ℂ] H.state)
    rw [Module.finrank_tensorProduct]
    rcases Nat.eq_zero_or_pos (Module.finrank ℂ H.state) with he | he
    · simp [he]
    exact Nat.le_mul_of_pos_right _ he
  obtain ⟨W, hW⟩ := exists_linearIsometry_of_inner_eq f g hg hd
  exact ⟨s, ofLinearIsometry W, inferInstance, fun i x => hW (i, x)⟩

/-- Measuring the syndrome in an orthonormal basis supplies a normalized family of
recovery operators. One branch per physical basis vector suffices. -/
theorem KnillLaflamme.exists_recovery [IsIsometry V] (h : KnillLaflamme V E) :
    ∃ R : Fin (Module.finrank ℂ H.state) → Operator H,
      (∑ k, (R k).adjoint ∘ₗ R k = 1) ∧ CorrectsErrors V E R := by
  obtain ⟨s, W, hW, hw⟩ := h.exists_syndrome_isometry
  let b := stdOrthonormalBasis ℂ H.state
  let B i := ((TensorProduct.mk ℂ H.state H.state).flip (b i)).adjoint
  let R i := B i ∘ₗ W.hom
  refine ⟨R, (Superoperator.isTracePreserving_kraus_iff R).mp ?_, fun k i => ?_⟩
  · have he : Superoperator.kraus R =
        (Operator.partialTraceRight : Superoperator (H ⊗ H) H) ∘ₗ
          Superoperator.conjugate W.hom := by
      rw [Superoperator.partialTraceRight_eq_kraus b]
      exact (Superoperator.kraus_comp_conjugate W.hom (K := H ⊗ H) (L := H) B).symm
    rw [he]
    exact ((QuantumChannel.partialTraceRight H H).comp
      (QuantumChannel.ofIsometry W)).tracePreserving
  · refine ⟨inner ℂ (b k) (s i), LinearMap.ext fun x => ?_⟩
    simp only [R, B, LinearMap.comp_apply, hw, Superoperator.adjoint_tensorInsertion_apply,
      LinearMap.smul_apply]

/-- An error family admits a common complete recovery if and only if the
pairwise compressed products are scalar. -/
theorem knillLaflamme_iff_exists_recovery (V : L ⟶ H) [IsIsometry V] (E : ι → Operator H) :
    KnillLaflamme V E ↔ ∃ (n : ℕ) (R : Fin n → Operator H),
      (∑ k, (R k).adjoint ∘ₗ R k = 1) ∧ CorrectsErrors V E R := by
  refine ⟨fun h => ⟨_, h.exists_recovery⟩, ?_⟩
  rintro ⟨n, R, hn, h⟩
  exact h.knillLaflamme hn

/-- The Knill–Laflamme criterion is stable under taking arbitrary errors from the span. -/
theorem KnillLaflamme.of_mem_span [IsIsometry V] (h : KnillLaflamme V E)
    {F : τ → Operator H} (hF : ∀ j, F j ∈ Submodule.span ℂ (Set.range E)) :
    KnillLaflamme V F := by
  obtain ⟨R, hn, hc⟩ := h.exists_recovery
  exact (hc.of_mem_span hF).knillLaflamme hn

end Qudit
