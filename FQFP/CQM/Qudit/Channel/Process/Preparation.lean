/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Process.Tomography

/-!
# Finite preparations for process tomography

For a basis of size d, use its d vectors and two superpositions for each unordered
pair. The real and imaginary cross terms recover both matrix units. This gives
physical preparations for the input blocks in Nielsen and Chuang, §8.4.2, Box 8.5,
in any dimension, including zero.
-/

@[expose] public noncomputable section

open Complex

namespace Qudit

variable {H K : Qudit} {ι : Type*}

/-- A family of pure preparations whose density operators span the operator space. -/
def UnitState.IsTomographicallyComplete (v : ι → UnitState H) : Prop :=
  Submodule.span ℂ (Set.range fun i => (Density.pure (v i)).op) = ⊤

/-- Reindexing or repeating preparations preserves completeness as long
as every original preparation occurs. -/
theorem UnitState.IsTomographicallyComplete.comp_surjective {κ : Type*}
    {v : ι → UnitState H} (hv : UnitState.IsTomographicallyComplete v)
    {f : κ → ι} (hf : Function.Surjective f) :
    UnitState.IsTomographicallyComplete (v ∘ f) := by
  change Submodule.span ℂ (Set.range ((fun i => (Density.pure (v i)).op) ∘ f)) = ⊤
  rw [hf.range_comp]
  exact hv

/-- Agreement on a complete family of preparations determines the whole channel. -/
theorem QuantumChannel.ext_map_preparations {v : ι → UnitState H}
    (hv : UnitState.IsTomographicallyComplete v) {Φ Ψ : QuantumChannel H K}
    (h : ∀ i, Φ.map (Density.pure (v i)) = Ψ.map (Density.pure (v i))) : Φ = Ψ := by
  apply QuantumChannel.ext
  exact LinearMap.ext_on_range hv fun i => congrArg Density.op (h i)

namespace UnitState

variable [Fintype ι] [LinearOrder ι] (b : OrthonormalBasis ι ℂ H.state)

/-- Unnormalized vector for a basis pair, before preparing a pure state. -/
def tomographyVector (p : ι × ι) : H.state :=
  if p.1 = p.2 then b p.1 else
    if p.1 < p.2 then b p.1 + b p.2 else b p.2 + I • b p.1

/-- Each vector has a nonzero component at the smaller basis index. -/
theorem tomographyVector_ne_zero (p : ι × ι) : tomographyVector b p ≠ 0 := by
  have h : inner ℂ (b (min p.1 p.2)) (tomographyVector b p) = 1 := by
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [tomographyVector, h.ne, h, min_eq_left h.le, inner_add_right, b.inner_eq_ite]
    · simp [tomographyVector, h]
    · simp [tomographyVector, h.ne, h.ne', h.not_gt, min_eq_right h.le, inner_add_right,
        inner_smul_right, b.inner_eq_ite]
  intro e
  simp [e] at h

/-- The diagonal prepares a basis vector. Above the diagonal use relative phase 1,
below it use phase i, always taking the smaller index first. -/
def tomographyPreparation (p : ι × ι) : UnitState H :=
  ⟨NormedSpace.normalize (tomographyVector b p),
    inner_self_eq_one_of_norm_eq_one (NormedSpace.norm_normalize (tomographyVector_ne_zero b p))⟩

private theorem cross_terms {S : Submodule ℂ (Operator H)} {x y : H.state}
    (hx : Operator.outer x x ∈ S) (hy : Operator.outer y y ∈ S)
    (hr : Operator.outer (x + y) (x + y) ∈ S)
    (hi : Operator.outer (x + I • y) (x + I • y) ∈ S) :
    Operator.outer x y ∈ S ∧ Operator.outer y x ∈ S := by
  have h₁ : Operator.outer x y + Operator.outer y x ∈ S := by
    convert S.sub_mem (S.sub_mem hr hx) hy using 1
    ext z
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Operator.outer_apply, inner_add_left]
    module
  have h₂ : Operator.outer x y - Operator.outer y x ∈ S := by
    convert S.smul_mem I (S.sub_mem (S.sub_mem hi hx) hy) using 1
    ext z
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Operator.outer_apply,
      inner_add_left, inner_smul_left, conj_I]
    match_scalars <;> ring_nf <;> simp [I_sq]
  have h : Operator.outer x y ∈ S := by
    convert S.smul_mem (2 : ℂ)⁻¹ (S.add_mem h₁ h₂) using 1
    rw [add_add_sub_cancel, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  exact ⟨h, by simpa using S.sub_mem h₁ h⟩

/-- The d² preparations determine every complex-linear process in dimension d. -/
theorem tomographyPreparation_complete :
    IsTomographicallyComplete (tomographyPreparation b) := by
  let S := Submodule.span ℂ (Set.range fun p => (Density.pure (tomographyPreparation b p)).op)
  have hp (p : ι × ι) : Operator.outer (tomographyVector b p) (tomographyVector b p) ∈ S := by
    have h : (Density.pure (tomographyPreparation b p)).op ∈ S :=
      Submodule.subset_span ⟨p, rfl⟩
    have e : (‖tomographyVector b p‖ : ℂ) • (tomographyPreparation b p).val =
        tomographyVector b p := by
      simpa only [tomographyPreparation, Complex.coe_smul] using
        NormedSpace.norm_smul_normalize (tomographyVector b p)
    rw [← e, Operator.outer_smul_self]
    exact S.smul_mem _ h
  have hd (i : ι) : Operator.outer (b i) (b i) ∈ S := by simpa [tomographyVector] using hp (i, i)
  have hc (i j : ι) (h : i < j) :
      Operator.outer (b i) (b j) ∈ S ∧ Operator.outer (b j) (b i) ∈ S :=
    cross_terms (hd i) (hd j) (by simpa [tomographyVector, h.ne, h] using hp (i, j))
      (by simpa [tomographyVector, h.ne', h.not_gt] using hp (j, i))
  have hz : S.mkQ = 0 := by
    apply Operator.basis_outer_ext b
    intro i j
    rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rcases lt_trichotomy i j with h | rfl | h
    · exact (hc i j h).1
    · exact hd i
    · exact (hc j i h).2
  exact (Submodule.ker_mkQ S).symm.trans (by rw [hz, LinearMap.ker_zero])

end UnitState

end Qudit
