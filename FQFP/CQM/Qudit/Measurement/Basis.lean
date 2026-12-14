/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bingyu Xia
-/
module

public import FQFP.CQM.Qudit.Scalar

/-!
# Born probabilities for qudit states and orthonormal bases

The bra effects of an orthonormal basis resolve the identity. Evaluating the
categorical Born scalar gives the squared modulus of an inner product. The
outcome type can live in any universe.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.DaggerCategory
open scoped BigOperators

namespace Qudit

noncomputable section

/-- The bra effects of an orthonormal basis resolve the identity. -/
theorem sum_braArrow_comp_ketArrow {H : Qudit} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H.state) :
    ∑ i, braArrow (b i) ≫ ketArrow (b i) = 𝟙 H := by
  apply hom_ext
  ext x
  simp only [hom_sum, LinearMap.sum_apply, hom_comp, LinearMap.comp_apply,
    hom_id, LinearMap.id_apply]
  simpa [braArrow, ketArrow, bra, ket] using (b.sum_repr' x)

/-- The bra effects of an orthonormal basis detect every nonzero process. -/
theorem complete_braArrow_orthonormalBasis {H : Qudit} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H.state) : Effect.Complete (fun i ↦ braArrow (b i)) := by
  apply Effect.complete_of_sum_comp_dagger_eq_id
  simpa only [braArrow_dagger] using sum_braArrow_comp_ketArrow b

/-- The bra effects of an orthonormal basis are normalized and pairwise orthogonal. -/
theorem disjoint_braArrow_orthonormalBasis {H : Qudit} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H.state) : Effect.Disjoint (fun i ↦ braArrow (b i)) := by
  constructor
  · intro i
    rw [braArrow_dagger, ketArrow_comp_braArrow, b.inner_eq_one]
    exact ofHom_lsmul_one
  · intro i j hij
    rw [braArrow_dagger, ketArrow_comp_braArrow, b.inner_eq_zero hij]
    apply hom_ext
    simp

/-- The categorical Born rule for the bra effects of an orthonormal basis. -/
theorem sum_probability_orthonormalBasis {H : Qudit} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H.state) (v : H.state) (hv : ‖v‖ = 1) :
    ∑ i, probability (ketArrow v) (braArrow (b i)) = 1 := by
  let : IsIsometry (ketArrow v) := (isIsometry_ketArrow_iff v).2 hv
  exact Effect.sum_probability_eq_one_of_sum_comp_dagger_eq_id
    (fun i ↦ braArrow (b i)) (by simpa using sum_braArrow_comp_ketArrow b)
    (ketArrow v)

/-- Evaluating a categorical Born scalar gives the squared modulus of the amplitude. -/
theorem scalarRingEquiv_probability_ketArrow_braArrow {H : Qudit} (v w : H.state) :
    scalarRingEquiv (probability (ketArrow v) (braArrow w)) =
      (‖inner ℂ w v‖ ^ 2 : ℂ) := by
  rw [← ketArrow_dagger w, CQM.probability_dagger, map_mul, scalarRingEquiv_overlap,
    scalarRingEquiv_overlap, ← inner_conj_symm v w]
  exact RCLike.conj_mul (inner ℂ w v)

/-- Every probability in the qudit model is a nonnegative real scalar. -/
theorem probability_re_nonneg {H : Qudit} (v w : H.state) :
    0 ≤ (scalarRingEquiv (probability (ketArrow v) (braArrow w))).re := by
  rw [scalarRingEquiv_probability_ketArrow_braArrow]
  norm_cast
  positivity

/-- A qudit Born scalar has zero imaginary part. -/
@[simp]
theorem probability_im_eq_zero {H : Qudit} (v w : H.state) :
    (scalarRingEquiv (probability (ketArrow v) (braArrow w))).im = 0 := by
  rw [scalarRingEquiv_probability_ketArrow_braArrow]
  norm_cast

/-- Real probabilities for an orthonormal-basis measurement sum to one. -/
theorem sum_probability_re_orthonormalBasis {H : Qudit} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H.state) (v : H.state) (hv : ‖v‖ = 1) :
    ∑ i, (scalarRingEquiv (probability (ketArrow v) (braArrow (b i)))).re = 1 := by
  have h := congrArg (fun s : Scalar Qudit ↦ (scalarRingEquiv s).re)
    (sum_probability_orthonormalBasis b v hv)
  simpa only [map_sum, Complex.re_sum, map_one, Complex.one_re] using h

/-- A probability from a complete orthonormal-basis measurement is at most one. -/
theorem probability_re_le_one_orthonormalBasis {H : Qudit} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H.state) (v : H.state) (hv : ‖v‖ = 1) (i : ι) :
    (scalarRingEquiv (probability (ketArrow v) (braArrow (b i)))).re ≤ 1 := by
  rw [← sum_probability_re_orthonormalBasis b v hv]
  exact Finset.single_le_sum (fun j _ ↦ probability_re_nonneg v (b j))
    (Finset.mem_univ i)

/-- Measuring a basis vector in its own basis gives a Kronecker distribution. -/
theorem probability_basis_vector {H : Qudit} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℂ H.state) (i j : ι) :
    scalarRingEquiv (probability (ketArrow (b i)) (braArrow (b j))) =
      if i = j then 1 else 0 := by
  rw [scalarRingEquiv_probability_ketArrow_braArrow]
  by_cases hij : i = j
  · subst j
    simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, b.inner_eq_zero hji]

end

end Qudit
