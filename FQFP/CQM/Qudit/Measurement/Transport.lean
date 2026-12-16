/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/SystemIso.lean: simultaneous transport of states and observables.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.Observable
public import FQFP.CQM.Qudit.Measurement.Steering

/-! # Transport of measurements along isometries and unitary isomorphisms -/

@[expose] public noncomputable section

open CategoryTheory DaggerCategory

namespace Qudit

variable {H K L : Qudit} {ι : Type*} [Fintype ι]

/-- Applying the adjoint of a unitary and then the original map recovers the vector. -/
lemma hom_apply_adjoint_of_isUnitary (f : H ⟶ K) [IsUnitary f] (x : K.state) :
    f.hom (f.hom.adjoint x) = x :=
  LinearMap.congr_fun (show f.hom ∘ₗ f.hom.adjoint = LinearMap.id from
    congrArg Hom.hom (IsUnitary.dagger_comp_eq_id f)) x

/-- Pulling an operator back along an isometry is dual to transporting the state. -/
theorem Density.expectation_map (ρ : Density H) (f : H ⟶ K) [IsIsometry f] (B : Operator K) :
    (ρ.map f).expectation B = ρ.expectation (f.hom.adjoint ∘ₗ B ∘ₗ f.hom) := by
  have h := Superoperator.trace_conjugate_adjoint f.hom ρ.op B
  rw [Superoperator.conjugate_apply, LinearMap.adjoint_adjoint] at h
  exact congrArg Complex.re h.symm

namespace POVM

variable (M : POVM K ι)

theorem comap_id : M.comap (𝟙 K) = M := by
  apply POVM.ext
  simp [comap]

theorem comap_comp (N : POVM L ι) (f : H ⟶ K) (g : K ⟶ L) [IsIsometry f] [IsIsometry g] :
    N.comap (f ≫ g) = (N.comap g).comap f := by
  apply POVM.ext
  simp only [comap, hom_comp, LinearMap.adjoint_comp, LinearMap.comp_assoc]

/-- Compression of effects agrees with channel pullback, including on non-square isometries. -/
theorem comap_eq_pullback (f : H ⟶ K) [IsIsometry f] :
    M.comap f = M.pullback (.ofIsometry f) := by
  apply POVM.ext
  funext i
  apply Operator.ext_trace
  intro X
  rw [op_pullback, CPMap.trace_dual]
  have h := Superoperator.trace_conjugate_adjoint f.hom X (M.op i)
  rw [Superoperator.conjugate_apply, LinearMap.adjoint_adjoint] at h
  exact h

theorem probability_comap (f : H ⟶ K) [IsIsometry f] (ρ : Density H) (i : ι) :
    (M.comap f).probability ρ i = M.probability (ρ.map f) i :=
  (ρ.expectation_map f (M.op i)).symm

/-- Transporting a measurement to the other system and back recovers every effect. -/
theorem comap_inv_hom (e : K ≅ L) [IsUnitary e.hom] :
    (M.comap e.inv).comap e.hom = M := by
  rw [← comap_comp]
  apply POVM.ext
  simp only [comap, Iso.hom_inv_id, hom_id, LinearMap.adjoint_id, LinearMap.comp_id,
    LinearMap.id_comp]

/-- Simultaneous change of system leaves the full outcome law unchanged. -/
theorem probability_comap_inv_map_hom (e : K ≅ L) [IsUnitary e.hom] (ρ : Density K) (i : ι) :
    (M.comap e.inv).probability (ρ.map e.hom) i = M.probability ρ i := by
  rw [probability_comap, Density.map_hom_inv]

end POVM

namespace Observable

/-- Pull an observable back along a linear map by conjugation. -/
def comap (B : Observable K) (f : H ⟶ K) : Observable H :=
  ⟨f.hom.adjoint ∘ₗ B.val ∘ₗ f.hom, by
    change (f.hom.adjoint ∘ₗ B.val ∘ₗ f.hom).adjoint = _
    rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint,
      show B.val.adjoint = B.val from B.prop, LinearMap.comp_assoc]⟩

theorem expectation_comap (B : Observable K) (f : H ⟶ K) [IsIsometry f] (ρ : Density H) :
    (B.comap f).expectation ρ = B.expectation (ρ.map f) := (ρ.expectation_map f B.val).symm

theorem expectation_comap_inv_map_hom (A : Observable H) (e : H ≅ K) [IsUnitary e.hom]
    (ρ : Density H) : (A.comap e.inv).expectation (ρ.map e.hom) = A.expectation ρ := by
  rw [expectation_comap, Density.map_hom_inv]

/-- A unitary change of system preserves the second moment and hence variance. -/
theorem variance_comap (B : Observable K) (f : H ⟶ K) [IsUnitary f] (ρ : Density H) :
    (B.comap f).variance ρ = B.variance (ρ.map f) := by
  rw [variance, variance, expectation_comap, Density.expectation_map]
  congr 2
  apply LinearMap.ext
  intro x
  simp only [comap, sq, mul_apply_eq_comp, LinearMap.comp_apply]
  rw [hom_apply_adjoint_of_isUnitary]

theorem variance_comap_inv_map_hom (A : Observable H) (e : H ≅ K) [IsUnitary e.hom]
    (ρ : Density H) : (A.comap e.inv).variance (ρ.map e.hom) = A.variance ρ := by
  rw [variance_comap, Density.map_hom_inv]

lemma apply_comap_of_isUnitary (B : Observable K) (f : H ⟶ K) [IsUnitary f] (x : H.state) :
    f.hom ((B.comap f).val x) = B.val (f.hom x) :=
  hom_apply_adjoint_of_isUnitary f (B.val (f.hom x))

/-- Unitary transport preserves the set of possible values, including zero. -/
theorem spectralValues_comap (B : Observable K) (f : H ⟶ K) [IsUnitary f] :
    (B.comap f).spectralValues = B.spectralValues := by
  ext a
  rw [mem_spectralValues_iff, mem_spectralValues_iff]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := f.hom x)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · rw [← apply_comap_of_isUnitary, hx.apply_eq_smul, map_smul]
    · exact (map_ne_zero_iff _ (hom_injective_of_isIsometry f)).mpr hx.2
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have hu := hom_apply_adjoint_of_isUnitary f x
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := f.hom.adjoint x)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · apply hom_injective_of_isIsometry f
      rw [apply_comap_of_isUnitary, map_smul, hu, hx.apply_eq_smul]
    · intro he
      exact hx.2 (by rw [← hu, he, map_zero])

/-- Spectral measurement commutes with unitary transport, even at repeated eigenvalues. -/
theorem spectralMeasurement_comap (B : Observable K) (f : H ⟶ K) [IsUnitary f]
    (a : (B.comap f).spectralValues) :
    (B.comap f).spectralMeasurement.op a =
      (B.spectralMeasurement.comap f).op ⟨a.val, B.spectralValues_comap f ▸ a.property⟩ := by
  apply (B.comap f).eigenbasis.toBasis.ext
  intro i
  let x := (B.comap f).eigenbasis i
  have he : B.val (f.hom x) = ((B.comap f).eigenvalue i : ℂ) • f.hom x := by
    rw [← apply_comap_of_isUnitary,
      show (B.comap f).val x = _ from (B.comap f).apply_eigenbasis i, map_smul]
  change (B.comap f).spectralMeasurement.op a x = f.hom.adjoint (B.spectralMeasurement.op
    ⟨a.val, B.spectralValues_comap f ▸ a.property⟩ (f.hom x))
  rw [(B.comap f).spectralMeasurement_apply_of_eigenvector a ((B.comap f).apply_eigenbasis i),
    B.spectralMeasurement_apply_of_eigenvector _ he, apply_ite f.hom.adjoint,
    hom_adjoint_apply_of_isIsometry, map_zero]

theorem probability_spectralMeasurement_comap (B : Observable K) (f : H ⟶ K) [IsUnitary f]
    (ρ : Density H) (a : (B.comap f).spectralValues) :
    (B.comap f).spectralMeasurement.probability ρ a =
      B.spectralMeasurement.probability (ρ.map f)
        ⟨a.val, B.spectralValues_comap f ▸ a.property⟩ := by
  rw [← POVM.probability_comap, POVM.probability, spectralMeasurement_comap]
  rfl

end Observable

end Qudit
