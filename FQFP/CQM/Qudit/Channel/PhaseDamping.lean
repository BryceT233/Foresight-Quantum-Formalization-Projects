/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/PhaseDampingChannel.lean: phaseDampKraus and phaseDampChannel become
phaseDampingKraus and phaseDamping. phaseFlip and phaseFlipZ implement the weighted
identity and sign in phaseDampKrausTilde. phaseDampMixingUnitary, its membership proof
and phaseDamp_unitaryFreedom become phaseDampingMixing, phaseDampingMixing_unitary
and phaseDampingKraus_eq_mix. We apply the reflection in the reverse direction.
AxQM/Concrete/RelaxationRates.lean: phaseDampingChannel_inner_zero_one and the
population identities are combined in toMatrix_phaseDamping.
AxQM/Concrete/ChannelUnitality.lean: phaseDampChannel_apply_one follows here from
isRandomUnitary_phaseDamping and IsRandomUnitary.isUnital.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.KrausMixing
public import FQFP.CQM.Qudit.Channel.Process.Classical
public import FQFP.CQM.Qudit.Measurement.RandomUnitary

/-!
# Phase damping and phase flips

Nielsen and Chuang, §8.3.6, Eqs. (8.127)–(8.130) and Exercises 8.27 and 8.29.
The scattering probability `p` attenuates coherence by `√(1 - p)`. In the equivalent
random unitary description the probability of applying Z is `(1 - √(1 - p)) / 2`.
-/

@[expose] public noncomputable section

namespace Qudit.QuantumChannel

variable {H : Qudit} (b : OrthonormalBasis (Fin 2) ℂ H.state)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)

/-- The no-scattering and scattering operators in the chosen energy basis. -/
def phaseDampingKraus : Fin 2 → Operator H :=
  ![Operator.outer (b 0) (b 0) + (Real.sqrt (1 - p) : ℂ) • Operator.outer (b 1) (b 1),
    (Real.sqrt p : ℂ) • Operator.outer (b 1) (b 1)]

include hp₀ hp₁ in
/-- The diagonal Kraus operators preserve total probability. -/
theorem phaseDampingKraus_normalized :
    ∑ i, (phaseDampingKraus b p i).adjoint ∘ₗ phaseDampingKraus b p i = 1 := by
  apply b.toBasis.ext
  intro i
  fin_cases i <;>
    simp [Fin.sum_univ_two, phaseDampingKraus, map_smulₛₗ, -Complex.coe_smul,
      b.inner_eq_ite, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hp₀,
      Real.mul_self_sqrt (sub_nonneg.mpr hp₁), ← add_smul]

/-- Phase damping with scattering probability `p`. -/
def phaseDamping (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : QuantumChannel H H :=
  ofKraus (phaseDampingKraus b p) (phaseDampingKraus_normalized b p hp₀ hp₁)

/-- Both populations are unchanged. Both coherences have the same attenuation. -/
theorem toMatrix_phaseDamping (A : Operator H) :
    let M := LinearMap.toMatrixOrthonormal b A
    LinearMap.toMatrixOrthonormal b ((phaseDamping b p hp₀ hp₁).toSuperoperator A) =
      !![M 0 0, Real.sqrt (1 - p) * M 0 1; Real.sqrt (1 - p) * M 1 0, M 1 1] := by
  change LinearMap.toMatrixOrthonormal b (Superoperator.kraus (phaseDampingKraus b p) A) = _
  rw [Superoperator.kraus_apply, Fin.sum_univ_two]
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrixOrthonormal_apply_apply, inner_add_right, inner_smul_right,
      phaseDampingKraus, map_smulₛₗ, -Complex.coe_smul, b.inner_eq_ite, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hp₀, Real.mul_self_sqrt (sub_nonneg.mpr hp₁),
      ← add_mul]

/-- Zero scattering leaves every input unchanged. -/
theorem phaseDamping_zero : phaseDamping b 0 le_rfl zero_le_one = id H := by
  apply QuantumChannel.ext
  apply LinearMap.ext
  intro A
  apply (LinearMap.toMatrixOrthonormal b).injective
  change LinearMap.toMatrixOrthonormal b _ = LinearMap.toMatrixOrthonormal b A
  rw [toMatrix_phaseDamping]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp

/-- At unit scattering probability only the diagonal survives. -/
theorem phaseDamping_one : phaseDamping b 1 zero_le_one le_rfl = dephase b := by
  apply QuantumChannel.ext
  rw [dephase_eq_kraus]
  change Superoperator.kraus (phaseDampingKraus b 1) = _
  congr 1
  funext i
  fin_cases i <;> simp [phaseDampingKraus]

/-- Pauli Z in the chosen basis, reversing the sign of the excited vector. -/
def phaseFlipZ : unitary (Operator H) :=
  POVM.signUnitary (POVM.basisResolution b) ![false, true]

/-- The sign change is the difference of the two eigenprojections. -/
theorem phaseFlipZ_val :
    (phaseFlipZ b).val = Operator.outer (b 0) (b 0) - Operator.outer (b 1) (b 1) := by
  simp [phaseFlipZ, POVM.signUnitary_val, Fin.sum_univ_two, POVM.hom_basisResolution_proj,
    sub_eq_add_neg]

/-- Apply Z with probability `q`, otherwise leave the state unchanged. -/
def phaseFlip (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) : QuantumChannel H H :=
  randomUnitary ![1 - q, q] (by
    intro i
    fin_cases i
    · exact sub_nonneg.mpr hq₁
    · exact hq₀) (by simp [Fin.sum_univ_two]) ![1, phaseFlipZ b]

/-- Reflection on the two Kraus labels for a phase flip of probability `q`. -/
def phaseDampingMixing (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Real.sqrt (1 - q), Real.sqrt q; Real.sqrt q, -(Real.sqrt (1 - q) : ℂ)]

/-- The change of Kraus labels is unitary even at the probability endpoints. -/
theorem phaseDampingMixing_unitary {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    phaseDampingMixing q ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseDampingMixing, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hq₀, Real.mul_self_sqrt (sub_nonneg.mpr hq₁),
      mul_comm]

/-- The phase-flip probability determined by scattering is a valid probability. -/
theorem phaseDamping_flipProb_mem (hp₀ : 0 ≤ p) :
    (1 - Real.sqrt (1 - p)) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr (Real.sqrt_le_one.mpr (sub_le_self _ hp₀))) zero_le_two,
    by linarith [Real.sqrt_nonneg (1 - p)]⟩

include hp₀ hp₁ in
/-- Applying the reflection to the weighted identity and Z gives the scattering family. -/
theorem phaseDampingKraus_eq_mix (i : Fin 2) :
    let q := (1 - Real.sqrt (1 - p)) / 2
    phaseDampingKraus b p i = ∑ j, phaseDampingMixing q i j •
      ((Real.sqrt (![1 - q, q] j) : ℂ) • (![1, phaseFlipZ b] j).val) := by
  intro q
  obtain ⟨h₀, h₁⟩ := phaseDamping_flipProb_mem p hp₀
  have ha : (Real.sqrt (1 - q) : ℂ) * Real.sqrt (1 - q) = 1 - (q : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr h₁), Complex.ofReal_sub,
      Complex.ofReal_one]
  have hb : (Real.sqrt q : ℂ) * Real.sqrt q = (q : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h₀]
  have hc : (Real.sqrt (1 - q) : ℂ) * Real.sqrt q = (Real.sqrt p : ℂ) / 2 := by
    have he : Real.sqrt (1 - q) * Real.sqrt q = Real.sqrt p / 2 := by
      rw [← Real.sqrt_mul (sub_nonneg.mpr h₁), ← sq_eq_sq₀ (by positivity) (by positivity),
        Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr h₁) h₀), div_pow, Real.sq_sqrt hp₀]
      nlinarith [Real.sq_sqrt (sub_nonneg.mpr hp₁)]
    exact_mod_cast he
  have hd : (Real.sqrt (1 - p) : ℂ) = 1 - 2 * (q : ℂ) := by
    unfold q
    push_cast
    ring
  have hid : (1 : unitary (Operator H)).val =
      Operator.outer (b 0) (b 0) + Operator.outer (b 1) (b 1) := by
    change (1 : Operator H) = _
    simpa [Fin.sum_univ_two] using (Operator.sum_outer_basis b (1 : Operator H)).symm
  fin_cases i <;>
    simp only [Fin.sum_univ_two, phaseDampingMixing, phaseDampingKraus, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, phaseFlipZ_val,
      smul_smul, neg_mul, ha, hb, mul_comm (Real.sqrt q : ℂ) (Real.sqrt (1 - q) : ℂ), hc,
      hd, hid] <;> module

/-- Scattering is exactly a random phase flip with the indicated probability. -/
theorem phaseDamping_eq_phaseFlip :
    phaseDamping b p hp₀ hp₁ = phaseFlip b ((1 - Real.sqrt (1 - p)) / 2)
      (phaseDamping_flipProb_mem p hp₀).1 (phaseDamping_flipProb_mem p hp₀).2 := by
  let q := (1 - Real.sqrt (1 - p)) / 2
  obtain ⟨h₀, h₁⟩ := phaseDamping_flipProb_mem p hp₀
  apply QuantumChannel.ext
  exact Superoperator.kraus_eq_of_isometry (phaseDampingMixing q)
    (Matrix.mem_unitaryGroup_iff'.mp (phaseDampingMixing_unitary h₀ h₁))
    (phaseDampingKraus_eq_mix b p hp₀ hp₁)

/-- Phase damping is random unitary, hence unital. -/
theorem isRandomUnitary_phaseDamping : (phaseDamping b p hp₀ hp₁).IsRandomUnitary := by
  rw [phaseDamping_eq_phaseFlip]
  unfold phaseFlip randomUnitary
  exact isRandomUnitary_randomUnitaryOfDistribution _ _

end Qudit.QuantumChannel
