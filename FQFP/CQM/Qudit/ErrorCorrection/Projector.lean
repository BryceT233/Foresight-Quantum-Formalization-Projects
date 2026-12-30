/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/QuantumErrorCorrection.lean: projector form of the
Knill–Laflamme criterion. The physical coefficient matrix here is the
positive semidefinite Gram matrix of the coherently extracted syndromes.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.ErrorCorrection.KnillLaflamme
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Knill–Laflamme conditions in the physical space

Compression by the encoding isometry is equivalent to sandwiching by the code
projector. The coefficients can be taken positive semidefinite even for a
degenerate code or a redundant family of errors.
-/

public section

open CategoryTheory DaggerCategory
open scoped TensorProduct ComplexOrder

namespace Qudit

variable {L H : Qudit} {ι : Type*}

/-- An operator compresses to a scalar on the logical system exactly when its
compression by the physical code projector is the same scalar times that projector. -/
theorem compression_eq_iff (V : L ⟶ H) [IsIsometry V] (A : Operator H) (c : ℂ) :
    V.hom.adjoint ∘ₗ A ∘ₗ V.hom = c • LinearMap.id ↔
      let P := V.hom ∘ₗ V.hom.adjoint
      P ∘ₗ A ∘ₗ P = c • P := by
  constructor
  · intro h P
    simpa only [P, LinearMap.comp_assoc, LinearMap.smul_comp, LinearMap.comp_smul,
      LinearMap.id_comp] using congrArg (fun T => V.hom ∘ₗ T ∘ₗ V.hom.adjoint) h
  · intro h
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
      hom_adjoint_apply_of_isIsometry, LinearMap.id_apply] using
      congrArg V.hom.adjoint (LinearMap.congr_fun h (V.hom x))

/-- On the physical space all pairwise error products compress to multiples
of the code projector. The multipliers form a positive semidefinite matrix. -/
theorem knillLaflamme_iff_projector (V : L ⟶ H) [IsIsometry V] (E : ι → Operator H) :
    KnillLaflamme V E ↔
      let P := V.hom ∘ₗ V.hom.adjoint
      ∃ α : Matrix ι ι ℂ, α.PosSemidef ∧
        ∀ i j, P ∘ₗ (E i).adjoint ∘ₗ E j ∘ₗ P = α i j • P := by
  constructor
  · intro h P
    obtain ⟨s, W, hW, hw⟩ := h.exists_syndrome_isometry
    refine ⟨Matrix.gram ℂ s, Matrix.posSemidef_gram ℂ s, fun i j => ?_⟩
    apply (compression_eq_iff V ((E i).adjoint ∘ₗ E j) (inner ℂ (s i) (s j))).mp
    apply LinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.smul_apply,
      LinearMap.id_apply, inner_smul_right]
    rw [← inner_map_map_of_isIsometry W, hw, hw,
      TensorProduct.inner_tmul (𝕜 := ℂ) (E := H.state) (F := H.state),
      inner_map_map_of_isIsometry, mul_comm]
  · rintro ⟨α, _, hα⟩ i j
    refine ⟨α i j, ?_⟩
    rw [LinearMap.adjoint_comp, LinearMap.comp_assoc]
    exact (compression_eq_iff V ((E i).adjoint ∘ₗ E j) (α i j)).mpr (hα i j)

end Qudit
