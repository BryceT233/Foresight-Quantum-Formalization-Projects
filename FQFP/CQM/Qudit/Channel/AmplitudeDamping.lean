/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/AmplitudeDampingChannel.lean: ampDampKrausZero, ampDampKrausOne and
ampDampKraus_completeness become amplitudeDampingKraus and amplitudeDampingKraus_normalized.
AxQM/Postulates/API/AmplitudeDampingChannel.lean: amplitudeDampingChannel and
amplitudeDampingChannel_isChannel become a bundled amplitudeDamping via ofKraus.
Its ampDampBlochVec_sq_le and amplitudeDampingChannel_apply_blochState, with
AxQM/Concrete/AmplitudeDampingKrausMatrix.lean's ampDampBlochVec, give
BlochBall.amplitudeDamping and map_amplitudeDamping_bloch.
AxQM/Concrete/AmplitudeDampingDensityMatrix.lean: ampDampChannel_toMatrixOrthonormal
becomes toMatrix_amplitudeDamping for arbitrary operators in the chosen energy basis.
AxQM/Concrete/ChannelUnitality.lean: ampDampChannel_not_unital becomes
isUnital_amplitudeDamping_iff. The composition and degradation results use FQFP's
channel order and an explicit two-dimensional environment.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Degradation.DilationIndependence
public import FQFP.CQM.Qudit.Channel.Degradation.Distinguishability
public import FQFP.CQM.Qudit.Channel.MixedUnitary
public import FQFP.CQM.Qudit.State.BlochBall

/-!
# Amplitude damping in a two-level system

Nielsen and Chuang, §8.3.5, Eqs. (8.107)–(8.108) and Exercises 8.22 and 8.29.
In the energy basis `b`, state `b 1` decays to `b 0` with probability `γ`.
The environment of the two-branch dilation sees damping with probability `1 - γ`.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Qudit.QuantumChannel

variable {H : Qudit} (b : OrthonormalBasis (Fin 2) ℂ H.state)
    (γ : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)

/-- The no-emission and emission branches in the energy basis. -/
def amplitudeDampingKraus : Fin 2 → Operator H :=
  ![Operator.outer (b 0) (b 0) + (Real.sqrt (1 - γ) : ℂ) • Operator.outer (b 1) (b 1),
    (Real.sqrt γ : ℂ) • Operator.outer (b 0) (b 1)]

include h₀ h₁ in
/-- The two branches preserve total probability. -/
theorem amplitudeDampingKraus_normalized :
    ∑ i, (amplitudeDampingKraus b γ i).adjoint ∘ₗ amplitudeDampingKraus b γ i = 1 := by
  apply b.toBasis.ext
  intro i
  fin_cases i <;>
    simp [Fin.sum_univ_two, amplitudeDampingKraus, map_smulₛₗ, -Complex.coe_smul,
      b.inner_eq_ite, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt h₀,
      Real.mul_self_sqrt (sub_nonneg.mpr h₁), ← add_smul]

/-- Amplitude damping with decay probability `γ` from the excited to the ground level. -/
def amplitudeDamping (γ : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) : QuantumChannel H H :=
  ofKraus (amplitudeDampingKraus b γ) (amplitudeDampingKraus_normalized b γ h₀ h₁)

/-- The lost population goes to the ground level. Both coherences scale by the
square root of the survival probability. The formula holds without a trace assumption. -/
theorem toMatrix_amplitudeDamping (A : Operator H) :
    let M := LinearMap.toMatrixOrthonormal b A
    LinearMap.toMatrixOrthonormal b ((amplitudeDamping b γ h₀ h₁).toSuperoperator A) =
      !![M 0 0 + γ * M 1 1, Real.sqrt (1 - γ) * M 0 1;
         Real.sqrt (1 - γ) * M 1 0, (1 - (γ : ℂ)) * M 1 1] := by
  change LinearMap.toMatrixOrthonormal b (Superoperator.kraus (amplitudeDampingKraus b γ) A) = _
  rw [Superoperator.kraus_apply, Fin.sum_univ_two]
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrixOrthonormal_apply_apply, inner_add_right, inner_smul_right,
      amplitudeDampingKraus, map_smulₛₗ, -Complex.coe_smul, b.inner_eq_ite, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt h₀, Real.mul_self_sqrt (sub_nonneg.mpr h₁)]

/-- With no decay the entire channel is the identity. -/
theorem amplitudeDamping_zero : amplitudeDamping b 0 le_rfl zero_le_one = id H := by
  apply QuantumChannel.ext
  apply LinearMap.ext
  intro A
  apply (LinearMap.toMatrixOrthonormal b).injective
  change LinearMap.toMatrixOrthonormal b _ = LinearMap.toMatrixOrthonormal b A
  rw [toMatrix_amplitudeDamping]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp

/-- Complete damping discards the input and prepares the ground state. -/
theorem amplitudeDamping_one :
    amplitudeDamping b 1 zero_le_one le_rfl =
      replacement H (Density.pure (UnitState.ofBasis b 0)) := by
  apply QuantumChannel.ext
  apply LinearMap.ext
  intro A
  apply (LinearMap.toMatrixOrthonormal b).injective
  change LinearMap.toMatrixOrthonormal b _ = LinearMap.toMatrixOrthonormal b _
  rw [toMatrix_amplitudeDamping, replacement_apply, Operator.trace,
    LinearMap.trace_eq_sum_inner _ b]
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, LinearMap.toMatrixOrthonormal_apply_apply,
      Density.op_pure, UnitState.coe_ofBasis, inner_smul_right, b.inner_eq_ite]

/-- A nonzero decay probability moves population even on the identity operator. -/
theorem isUnital_amplitudeDamping_iff :
    (amplitudeDamping b γ h₀ h₁).IsUnital ↔ γ = 0 := by
  constructor
  · intro h
    have he := toMatrix_amplitudeDamping b γ h₀ h₁ 1
    rw [show (amplitudeDamping b γ h₀ h₁).toSuperoperator 1 = 1 from h] at he
    simpa using congrArg (fun M => M 0 0) he.symm
  · rintro rfl
    rw [amplitudeDamping_zero]
    rfl

/-- The ground state is stationary. -/
theorem map_amplitudeDamping_ground :
    (amplitudeDamping b γ h₀ h₁).map (Density.pure (UnitState.ofBasis b 0)) =
      Density.pure (UnitState.ofBasis b 0) := by
  apply Density.ext
  change Superoperator.kraus (amplitudeDampingKraus b γ) (Operator.outer (b 0) (b 0)) = _
  rw [Superoperator.kraus_apply, Fin.sum_univ_two, Operator.comp_outer_comp_adjoint,
    Operator.comp_outer_comp_adjoint]
  simp [amplitudeDampingKraus, b.inner_eq_ite, Density.op_pure, UnitState.coe_ofBasis,
    show Operator.outer (0 : H.state) 0 = 0 by ext x; simp]

/-- An excited input yields a classical mixture of the ground and excited levels. -/
theorem map_amplitudeDamping_excited :
    (amplitudeDamping b γ h₀ h₁).map (Density.pure (UnitState.ofBasis b 1)) =
      Density.mix γ h₀ h₁ (Density.pure (UnitState.ofBasis b 0))
        (Density.pure (UnitState.ofBasis b 1)) := by
  apply Density.ext
  change Superoperator.kraus (amplitudeDampingKraus b γ) (Operator.outer (b 1) (b 1)) = _
  rw [Superoperator.kraus_apply, Fin.sum_univ_two, Operator.comp_outer_comp_adjoint,
    Operator.comp_outer_comp_adjoint, add_comm]
  simp [amplitudeDampingKraus, b.inner_eq_ite, Density.op_pure, UnitState.coe_ofBasis,
    -Complex.coe_smul, Operator.outer_smul_self, abs_of_nonneg (Real.sqrt_nonneg _),
    ← Complex.ofReal_pow, Real.sq_sqrt h₀, Real.sq_sqrt (sub_nonneg.mpr h₁)]

variable (δ : ℝ) (g₀ : 0 ≤ δ) (g₁ : δ ≤ 1)

/-- Sequential damping multiplies survival probabilities. -/
theorem amplitudeDamping_comp :
    (amplitudeDamping b δ g₀ g₁).comp (amplitudeDamping b γ h₀ h₁) =
      amplitudeDamping b (1 - (1 - δ) * (1 - γ))
        (sub_nonneg.mpr ((mul_le_of_le_one_left (sub_nonneg.mpr h₁)
          (sub_le_self _ g₀)).trans (sub_le_self _ h₀)))
        (sub_le_self _ (mul_nonneg (sub_nonneg.mpr g₁) (sub_nonneg.mpr h₁))) := by
  apply QuantumChannel.ext
  apply LinearMap.ext
  intro A
  apply (LinearMap.toMatrixOrthonormal b).injective
  change LinearMap.toMatrixOrthonormal b ((amplitudeDamping b δ g₀ g₁).toSuperoperator
    ((amplitudeDamping b γ h₀ h₁).toSuperoperator A)) = LinearMap.toMatrixOrthonormal b _
  simp only [toMatrix_amplitudeDamping, sub_sub_cancel, Real.sqrt_mul (sub_nonneg.mpr g₁)]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The output fidelity of the two energy levels identifies the damping probability. -/
theorem fidelity_amplitudeDamping_basis :
    ((amplitudeDamping b γ h₀ h₁).map (Density.pure (UnitState.ofBasis b 1))).fidelity
      ((amplitudeDamping b γ h₀ h₁).map (Density.pure (UnitState.ofBasis b 0))) =
      Real.sqrt γ := by
  rw [map_amplitudeDamping_ground, map_amplitudeDamping_excited, Density.fidelity_pure,
    Density.expectation_mix]
  simp [UnitState.coe_ofBasis, b.inner_eq_ite]

/-- Postprocessing can simulate precisely the larger decay probabilities.
For complete damping reuse the channel itself via identity postprocessing. -/
theorem amplitudeDamping_isDegradableTo_iff :
    (amplitudeDamping b γ h₀ h₁).IsDegradableTo (amplitudeDamping b δ g₀ g₁) ↔ γ ≤ δ := by
  constructor
  · intro h
    have hf := h.fidelity_le (Density.pure (UnitState.ofBasis b 1))
      (Density.pure (UnitState.ofBasis b 0))
    rwa [fidelity_amplitudeDamping_basis, fidelity_amplitudeDamping_basis,
      Real.sqrt_le_sqrt_iff g₀] at hf
  · intro h
    rcases h.eq_or_lt with rfl | hlt
    · exact IsDegradableTo.refl _
    have hs : 0 < 1 - γ := sub_pos.mpr (hlt.trans_le g₁)
    refine ⟨amplitudeDamping b ((δ - γ) / (1 - γ))
      (div_nonneg (sub_nonneg.mpr h) hs.le)
      ((div_le_one hs).mpr (by linarith)), ?_⟩
    rw [amplitudeDamping_comp]
    have he : 1 - (1 - (δ - γ) / (1 - γ)) * (1 - γ) = δ := by
      rw [sub_mul, div_mul_cancel₀ _ hs.ne', one_mul]
      ring
    congr 1

/-- The environment coherently records whether an emission occurred. -/
def amplitudeDampingDilation : (amplitudeDamping b γ h₀ h₁).Dilation H where
  toHom := ofHom (Superoperator.krausDilation b (amplitudeDampingKraus b γ))
  isIsometry := Superoperator.isIsometry_krausDilation b _
    (amplitudeDampingKraus_normalized b γ h₀ h₁)
  channel_eq := (Superoperator.partialTraceRight_conjugate_krausDilation b _).symm

/-- Swapping receiver and environment exchanges survival and emission. -/
theorem complementary_amplitudeDampingDilation :
    (amplitudeDampingDilation b γ h₀ h₁).complementary =
      amplitudeDamping b (1 - γ) (sub_nonneg.mpr h₁) (sub_le_self _ h₀) := by
  have he : (amplitudeDampingDilation b γ h₀ h₁).symm.toHom =
      (amplitudeDampingDilation b (1 - γ) (sub_nonneg.mpr h₁) (sub_le_self _ h₀)).toHom := by
    apply hom_ext
    apply b.toBasis.ext
    intro i
    change TensorProduct.comm ℂ H.state H.state
      (Superoperator.krausDilation b (amplitudeDampingKraus b γ) (b i)) =
      Superoperator.krausDilation b (amplitudeDampingKraus b (1 - γ)) (b i)
    fin_cases i <;>
      simp [Superoperator.krausDilation_apply, Fin.sum_univ_two, amplitudeDampingKraus,
        b.inner_eq_ite, -Complex.coe_smul, TensorProduct.comm_tmul,
        ← TensorProduct.smul_tmul', add_comm]
  apply QuantumChannel.ext
  exact (amplitudeDampingDilation b γ h₀ h₁).symm.channel_eq.trans
    (by rw [he]; exact (amplitudeDampingDilation b _ _ _).channel_eq.symm)

/-- The receiver can reproduce the environment exactly up to half damping. -/
theorem isDegradable_amplitudeDamping_iff :
    (amplitudeDamping b γ h₀ h₁).IsDegradable ↔ γ ≤ 1 / 2 := by
  rw [(amplitudeDampingDilation b γ h₀ h₁).isDegradable_iff
    (by simp [Module.finrank_eq_card_basis b.toBasis]), complementary_amplitudeDampingDilation,
    amplitudeDamping_isDegradableTo_iff]
  constructor <;> intro h <;> linarith

/-- The environment can reproduce the receiver exactly from half damping onward. -/
theorem isAntidegradable_amplitudeDamping_iff :
    (amplitudeDamping b γ h₀ h₁).IsAntidegradable ↔ 1 / 2 ≤ γ := by
  rw [(amplitudeDampingDilation b γ h₀ h₁).isAntidegradable_iff
    (by simp [Module.finrank_eq_card_basis b.toBasis]), complementary_amplitudeDampingDilation,
    amplitudeDamping_isDegradableTo_iff]
  constructor <;> intro h <;> linarith

end Qudit.QuantumChannel

namespace Qudit

/-- Transverse components shrink by the survival amplitude. The longitudinal component
moves toward the ground state by the decay probability. -/
def BlochBall.amplitudeDamping (γ : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (r : BlochBall) : BlochBall :=
  ⟨!₂[Real.sqrt (1 - γ) * r.val 0, Real.sqrt (1 - γ) * r.val 1, (1 - γ) * r.val 2 + γ], by
    have hr : ‖r.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using r.property
    have hr2 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hr
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, one_pow] at hr2 ⊢
    simp [mul_pow, Real.sq_sqrt (sub_nonneg.mpr h₁)]
    have hs := sub_nonneg.mpr h₁
    linarith [mul_le_mul_of_nonneg_left hr2 hs, mul_nonneg (mul_nonneg h₀ hs)
      (sq_nonneg (r.val 2 - 1))]⟩

/-- The two Kraus operators implement the affine Bloch map in the computational basis. -/
theorem QuantumChannel.map_amplitudeDamping_bloch (γ : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (r : BlochBall) :
    (amplitudeDamping (ZBasis 2) γ h₀ h₁).map r.density =
      (r.amplitudeDamping γ h₀ h₁).density := by
  apply Density.ext
  apply (LinearMap.toMatrixOrthonormal (ZBasis 2)).injective
  change LinearMap.toMatrixOrthonormal (ZBasis 2)
    ((amplitudeDamping (ZBasis 2) γ h₀ h₁).toSuperoperator r.density.op) =
    (r.amplitudeDamping γ h₀ h₁).density.toMatrix _
  rw [toMatrix_amplitudeDamping, BlochBall.toMatrix_density,
    show LinearMap.toMatrixOrthonormal (ZBasis 2) r.density.op = r.matrix from
      r.toMatrix_density]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [BlochBall.matrix, BlochBall.amplitudeDamping, Complex.mul_re, Complex.mul_im] <;> ring

end Qudit
