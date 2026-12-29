/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/Observable.lean: observables, eigenbases and state expectations.
AxQM/Postulates/API/Variance.lean: second moments, variance and standard deviation.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.CoarseGrain
public import FQFP.CQM.Qudit.Measurement.Luders
public import FQFP.CQM.Qudit.State.Composite.Basic
public import FQFP.CQM.Qudit.State.OperatorVariance

/-! # Observables and spectral measurements

The outcome type contains each distinct eigenvalue once. Grouping effects before
forming the Lüders instrument preserves coherence within degenerate eigenspaces.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Qudit

/-- A real-valued quantum observable on a finite system. -/
abbrev Observable (H : Qudit) : Type := ↥(selfAdjoint (Operator H))

namespace Observable

variable {H K : Qudit} (A : Observable H)

/-- Mean in a possibly mixed state. -/
def expectation (ρ : Density H) : ℝ := ρ.expectation A.val

lemma expectation_pure (v : UnitState H) :
    A.expectation (.pure v) = (inner ℂ v.val (A.val v.val)).re :=
  Density.expectation_pure v A.val

/-- Second moment minus the square of the mean. -/
def variance (ρ : Density H) : ℝ := ρ.expectation (A.val ^ 2) - A.expectation ρ ^ 2

/-- Standard deviation in a possibly mixed state. -/
def stdDev (ρ : Density H) : ℝ := Real.sqrt (A.variance ρ)

/-- Joint observable on separate systems. -/
def tensor (B : Observable K) : Observable (H ⊗ K) :=
  ⟨Operator.tensor A.val B.val, by
    change (Operator.tensor A.val B.val).adjoint = _
    rw [Operator.adjoint_tensor, show A.val.adjoint = A.val from A.prop,
      show B.val.adjoint = B.val from B.prop]⟩

theorem expectation_tensor (B : Observable K) (ρ : Density H) (σ : Density K) :
    (A.tensor B).expectation (ρ.tensor σ) = A.expectation ρ * B.expectation σ := by
  change (Operator.tensor A.val B.val * Operator.tensor ρ.op σ.op).trace.re = _
  rw [Operator.tensor_mul_tensor, Operator.trace_tensor, Complex.mul_re]
  change _ - (ρ.expectationComplex A.val).im * _ = _
  rw [ρ.expectationComplex_im_eq_zero A.prop, zero_mul, sub_zero]
  rfl

lemma isSymmetric : A.val.IsSymmetric :=
  (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr A.prop

/-- Eigenvalues indexed with multiplicities. -/
def eigenvalue : Fin (Module.finrank ℂ H.state) → ℝ := A.isSymmetric.eigenvalues rfl

/-- An orthonormal basis diagonalizing the observable. -/
def eigenbasis : OrthonormalBasis (Fin (Module.finrank ℂ H.state)) ℂ H.state :=
  A.isSymmetric.eigenvectorBasis rfl

lemma apply_eigenbasis (i : Fin (Module.finrank ℂ H.state)) :
    A.val (A.eigenbasis i) = (A.eigenvalue i : ℂ) • A.eigenbasis i :=
  A.isSymmetric.apply_eigenvectorBasis rfl i

/-- Distinct measurable values, without multiplicities. -/
def spectralValues : Finset ℝ := Finset.univ.image A.eigenvalue

theorem mem_spectralValues_iff (a : ℝ) :
    a ∈ A.spectralValues ↔ A.val.HasEigenvalue (a : ℂ) := by
  constructor
  · intro ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact A.isSymmetric.hasEigenvalue_eigenvalues rfl i
  · intro ha
    obtain ⟨i, hi⟩ := A.isSymmetric.exists_eigenvalues_eq rfl ha
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Complex.ofReal_injective hi⟩

/-- Label of the eigenspace containing a basis vector. -/
def spectralLabel (i : Fin (Module.finrank ℂ H.state)) : A.spectralValues :=
  ⟨A.eigenvalue i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

/-- The projective measurement reporting the eigenvalue alone. -/
def spectralMeasurement : POVM H A.spectralValues :=
  (POVM.ofBasis A.eigenbasis).coarseGrain A.spectralLabel

lemma spectralMeasurement_apply_basis (a : A.spectralValues)
    (i : Fin (Module.finrank ℂ H.state)) :
    A.spectralMeasurement.op a (A.eigenbasis i) =
      if A.spectralLabel i = a then A.eigenbasis i else 0 := by
  simp [spectralMeasurement, POVM.coarseGrain, POVM.ofBasis, Operator.outer_apply,
    A.eigenbasis.inner_eq_ite]

/-- Every vector in the eigenspace survives the corresponding projection intact. -/
theorem spectralMeasurement_apply_of_eigenvector (a : A.spectralValues) {x : H.state}
    {b : ℝ} (hx : A.val x = (b : ℂ) • x) :
    A.spectralMeasurement.op a x = if b = a.val then x else 0 := by
  simpa [ite_smul] using Operator.apply_of_eigenvector_of_eigenbasis A.eigenbasis
    (B := A.spectralMeasurement.op a) A.isSymmetric (fun t => if t = a.val then 1 else 0)
    A.apply_eigenbasis (fun i => by
      simp [spectralMeasurement_apply_basis, ← Subtype.val_inj, spectralLabel, ite_smul]) hx

/-- Orthogonality and idempotence of the spectral effects. -/
theorem spectralMeasurement_mul (a b : A.spectralValues) :
    A.spectralMeasurement.op a * A.spectralMeasurement.op b =
      if a = b then A.spectralMeasurement.op a else 0 := by
  apply A.eigenbasis.toBasis.ext
  intro i
  change A.spectralMeasurement.op a (A.spectralMeasurement.op b (A.eigenbasis i)) =
    (if a = b then A.spectralMeasurement.op a else 0) (A.eigenbasis i)
  by_cases hab : a = b <;> by_cases hb : A.spectralLabel i = b <;>
    simp_all [spectralMeasurement_apply_basis, eq_comm]

/-- Orthogonal resolution for use with projective measurement and repeatability laws. -/
def spectralResolution : OrthogonalResolution H A.spectralValues where
  op a := .of (ofHom (A.spectralMeasurement.op a))
  isStarProjection a := by
    apply (isStarProjection_iff_hom _).mpr
    change IsStarProjection (A.spectralMeasurement.op a)
    exact ⟨by rw [IsIdempotentElem, spectralMeasurement_mul, ite_eq_left rfl],
      (A.spectralMeasurement.positive a).adjoint_eq⟩
  orthogonal := by
    intro a b hab
    apply hom_ext
    change A.spectralMeasurement.op b * A.spectralMeasurement.op a = 0
    rw [spectralMeasurement_mul, ite_eq_right (Ne.symm hab)]
  sum_proj := by
    apply hom_ext
    rw [hom_sum]
    exact A.spectralMeasurement.sum_op

theorem ofOrthogonalResolution_spectralResolution :
    POVM.ofOrthogonalResolution A.spectralResolution = A.spectralMeasurement := by
  apply POVM.ext
  rfl

/-- Weighting the spectral effects by powers of the outcomes gives the corresponding
power of the observable. -/
theorem sum_pow_smul_spectralMeasurement (n : ℕ) :
    ∑ a : A.spectralValues, a.val ^ n • A.spectralMeasurement.op a = A.val ^ n := by
  apply A.eigenbasis.toBasis.ext
  intro i
  change (∑ a : A.spectralValues, a.val ^ n • A.spectralMeasurement.op a) (A.eigenbasis i) =
    (A.val ^ n) (A.eigenbasis i)
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem _ (Finset.mem_univ (A.spectralLabel i))]
  · rw [LinearMap.smul_apply, spectralMeasurement_apply_basis, ite_eq_left rfl,
      Operator.pow_apply_of_eigenvector (A.apply_eigenbasis i), ← Complex.ofReal_pow,
      Complex.coe_smul]
    rfl
  · intro a _ ha
    rw [LinearMap.smul_apply, spectralMeasurement_apply_basis, ite_eq_right (Ne.symm ha), smul_zero]

/-- Spectral decomposition by distinct values. -/
theorem sum_smul_spectralMeasurement :
    ∑ a : A.spectralValues, a.val • A.spectralMeasurement.op a = A.val := by
  simpa only [pow_one] using A.sum_pow_smul_spectralMeasurement 1

/-- The spectral measurement recovers every natural moment of the observable. -/
theorem expectation_pow_eq_sum (ρ : Density H) (n : ℕ) :
    ρ.expectation (A.val ^ n) =
      ∑ a : A.spectralValues, a.val ^ n * A.spectralMeasurement.probability ρ a := by
  rw [← A.sum_pow_smul_spectralMeasurement, Density.expectation_sum]
  exact Finset.sum_congr rfl fun _ _ => ρ.expectation_smul ..

/-- The measured first moment equals the operator expectation. -/
theorem expectation_eq_sum (ρ : Density H) :
    A.expectation ρ = ∑ a : A.spectralValues, a.val * A.spectralMeasurement.probability ρ a := by
  simpa only [pow_one, expectation] using A.expectation_pow_eq_sum ρ 1

/-- The same spectral measurement recovers the second moment. -/
theorem secondMoment_eq_sum (ρ : Density H) :
    ρ.expectation (A.val ^ 2) =
      ∑ a : A.spectralValues, a.val ^ 2 * A.spectralMeasurement.probability ρ a :=
  A.expectation_pow_eq_sum ρ 2

/-- Variance is the mean squared deviation of the spectral outcomes. -/
theorem variance_eq_sum (ρ : Density H) :
    A.variance ρ = ∑ a : A.spectralValues,
      (a.val - A.expectation ρ) ^ 2 * A.spectralMeasurement.probability ρ a := by
  rw [variance, secondMoment_eq_sum]
  have h (x p : ℝ) : (x - A.expectation ρ) ^ 2 * p =
      x ^ 2 * p - 2 * A.expectation ρ * (x * p) + A.expectation ρ ^ 2 * p := by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← A.expectation_eq_sum, POVM.sum_probability]
  ring

/-- For a self-adjoint operator the complex variance reduces to the outcome variance. -/
theorem variance_eq_opVariance (ρ : Density H) : A.variance ρ = ρ.opVariance A.val := by
  rw [variance, Density.opVariance, A.prop.star_eq, sq A.val, Complex.sq_norm,
    Complex.normSq_apply, ρ.expectationComplex_im_eq_zero A.prop, zero_mul, add_zero,
    sq (A.expectation ρ)]
  rfl

/-- Even a mixed state has zero variance exactly when its support is contained
in a single eigenspace. The eigenvalue is the mean of the observable. -/
theorem variance_eq_zero_iff (ρ : Density H) :
    A.variance ρ = 0 ↔ ∀ x ∈ ρ.support, A.val x = (A.expectation ρ : ℂ) • x := by
  rw [variance_eq_opVariance, Density.opVariance_eq_zero_iff]
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨z, hz⟩
  have he : A.val * ρ.op = z • ρ.op := LinearMap.ext fun x => hz _ ⟨x, rfl⟩
  have hm : ρ.expectationComplex A.val = z := by
    rw [Density.expectationComplex, he, ρ.trace_smul_op]
  have hreal : (A.expectation ρ : ℂ) = z := by
    rw [← hm]
    exact Complex.ext rfl (ρ.expectationComplex_im_eq_zero A.prop).symm
  rw [hreal]
  exact hz

theorem variance_nonneg (ρ : Density H) : 0 ≤ A.variance ρ := by
  rw [variance_eq_opVariance]
  exact ρ.opVariance_nonneg A.val

theorem stdDev_sq (ρ : Density H) : A.stdDev ρ ^ 2 = A.variance ρ :=
  Real.sq_sqrt (A.variance_nonneg ρ)

/-- A pure eigenstate yields its eigenvalue with certainty. -/
theorem probability_eq_one_of_eigenstate (v : UnitState H) (a : A.spectralValues)
    (hv : A.val v.val = (a.val : ℂ) • v.val) :
    A.spectralMeasurement.probability (.pure v) a = 1 := by
  rw [POVM.probability_pure, A.spectralMeasurement_apply_of_eigenvector a hv, ite_eq_left rfl,
    v.inner_self, Complex.one_re]

theorem variance_eq_zero_of_eigenstate (v : UnitState H) {a : ℝ}
    (hv : A.val v.val = (a : ℂ) • v.val) : A.variance (.pure v) = 0 := by
  rw [variance, expectation_pure, Density.expectation_pure, sq, mul_apply_eq_comp,
    hv, map_smul, hv]
  simp only [inner_smul_right, v.inner_self, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re,
    sq, sub_self]

end Observable

end Qudit
