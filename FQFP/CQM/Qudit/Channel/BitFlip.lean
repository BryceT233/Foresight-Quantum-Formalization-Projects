/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch9/Exercise9_13.lean: bitFlipChannel, bitFlipChannel_isFixedPt_blochState_iff
and not_strictlyContractive_bitFlipChannel become bitFlip, map_bitFlip_eq_self_iff and
not_strictlyContractive_phaseFlip. We use diagonality in the X basis for all density states
and take p to be the flip probability (the upstream parameter is the no-flip probability).
AxQM/NC/Ch10/Exercise10_2.lean: bitFlipChannel_eq_measurementModel becomes
bitFlip_eq_mix_dephase. For the identity in AxQM/Postulates/API/DichotomicOperatorSum.lean
(Observable.dichotomic_operatorSum), phaseFlip_apply uses FQFP's full phase damping
identity at probability one. We extend the calculation to arbitrary iterates.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Mixing
public import FQFP.CQM.Qudit.Channel.PhaseDamping
public import FQFP.CQM.Qudit.State.Pure.Qubit
import FQFP.CQM.Qudit.Error.FidelityTraceDistance

/-!
# Bit flips and unread measurements

Nielsen and Chuang, Exercises 9.13 (p. 409) and 10.2 (p. 429). A bit flip is a phase
flip in the Hadamard basis. For any two-element basis the diagonal is preserved, while
each step multiplies the off-diagonal part by `1 - 2p`. The unread measurement model
with probability `2p` is physical only for `p ≤ 1/2`.
-/

@[expose] public noncomputable section

open Filter Topology

namespace Qudit.QuantumChannel

variable {H : Qudit} (b : OrthonormalBasis (Fin 2) ℂ H.state)
  (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)

/-- The random unitary realization chooses the sign change with probability `p`. -/
theorem phaseFlip_eq_mix :
    phaseFlip b p hp₀ hp₁ = mix p hp₀ hp₁ (ofUnitary (phaseFlipZ b)) (id H) := by
  apply QuantumChannel.ext
  rw [phaseFlip, toSuperoperator_randomUnitary, Fin.sum_univ_two, add_comm]
  change _ + _ • (Superoperator.conjugate (LinearMap.id : Operator H)) = _
  rw [Superoperator.conjugate_id]
  rfl

/-- A fair random sign change is complete dephasing in the chosen basis. -/
theorem phaseFlip_half : phaseFlip b (1 / 2) (by norm_num) (by norm_num) = dephase b := by
  have h := phaseDamping_eq_phaseFlip b 1 zero_le_one le_rfl
  rw [phaseDamping_one] at h
  simpa using h.symm

/-- The diagonal part is unchanged. The coefficient of the off-diagonal part can be negative. -/
theorem phaseFlip_apply (A : Operator H) :
    (phaseFlip b p hp₀ hp₁).toSuperoperator A =
      A + (2 * p : ℂ) • ((dephase b).toSuperoperator A - A) := by
  rw [← phaseFlip_half, phaseFlip_eq_mix, phaseFlip_eq_mix]
  change (p : ℂ) • _ + ((1 - p : ℝ) : ℂ) • A =
    A + (2 * p : ℂ) • (((1 / 2 : ℝ) : ℂ) • _ + ((1 - 1 / 2 : ℝ) : ℂ) • A - A)
  push_cast
  module

/-- With probability `2p` perform an unread projective measurement, otherwise do nothing. -/
theorem phaseFlip_eq_mix_dephase (hp : p ≤ 1 / 2) :
    phaseFlip b p hp₀ hp₁ = mix (2 * p) (by positivity) (by linarith) (dephase b) (id H) := by
  apply QuantumChannel.ext
  apply LinearMap.ext
  intro A
  rw [phaseFlip_apply]
  change _ = ((2 * p : ℝ) : ℂ) • (dephase b).toSuperoperator A + ((1 - 2 * p : ℝ) : ℂ) • A
  push_cast
  module

/-- At positive flip probability the stationary states are precisely the dephased states. -/
theorem map_phaseFlip_eq_self_iff (ρ : Density H) :
    (phaseFlip b p hp₀ hp₁).map ρ = ρ ↔ p = 0 ∨ (dephase b).map ρ = ρ := by
  rw [Density.ext_iff, op_map, phaseFlip_apply, add_eq_left, smul_eq_zero, sub_eq_zero,
    Density.ext_iff, op_map]
  simp

/-- The two orthogonal basis states remain perfectly distinguishable at every probability. -/
theorem not_strictlyContractive_phaseFlip : ¬ (phaseFlip b p hp₀ hp₁).StrictlyContractive := by
  let ρ (i : Fin 2) := Density.pure (UnitState.ofBasis b i)
  have h (i) : (phaseFlip b p hp₀ hp₁).map (ρ i) = ρ i :=
    (map_phaseFlip_eq_self_iff b p hp₀ hp₁ _).mpr (.inr (Density.ext (dephase_outer b i)))
  have hd : (ρ 0).traceDistance (ρ 1) = 1 := by
    simp [ρ, Density.traceDistance_pure_pure, b.inner_eq_ite]
  intro hc
  rw [hc.eq_of_isFixedPoint (h 0) (h 1), Density.traceDistance_self] at hd
  exact zero_ne_one hd

/-- After `n` steps only the off-diagonal part carries the signed attenuation factor. -/
theorem op_iterate_phaseFlip (ρ : Density H) (n : ℕ) :
    ((phaseFlip b p hp₀ hp₁).map^[n] ρ).op =
      ((dephase b).map ρ).op + ((1 - 2 * p : ℂ) ^ n) • (ρ.op - ((dephase b).map ρ).op) := by
  have hd : (dephase b).toSuperoperator ((dephase b).map ρ).op = ((dephase b).map ρ).op :=
    congrArg (fun Φ : QuantumChannel H H => (Φ.map ρ).op) (dephase_idempotent b)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', op_map, phaseFlip_apply, ih, map_add, map_smul,
      map_sub, hd, ← op_map, sub_self, smul_zero, add_zero, pow_succ]
    module

/-- At probability one the sign alternates, so two steps restore every input. -/
theorem involutive_phaseFlip_one :
    Function.Involutive (phaseFlip b 1 zero_le_one le_rfl).map := by
  intro ρ
  apply Density.ext
  change ((phaseFlip b 1 zero_le_one le_rfl).map^[2] ρ).op = ρ.op
  rw [op_iterate_phaseFlip]
  norm_num

/-- The trace distance to the unread measurement output has an exact geometric rate. -/
theorem traceDistance_iterate_phaseFlip_dephase (ρ : Density H) (n : ℕ) :
    ((phaseFlip b p hp₀ hp₁).map^[n] ρ).traceDistance ((dephase b).map ρ) =
      |1 - 2 * p| ^ n * ρ.traceDistance ((dephase b).map ρ) := by
  rw [Density.traceDistance, op_iterate_phaseFlip, add_sub_cancel_left,
    LinearMap.traceNorm_smul, norm_pow, Density.traceDistance, mul_div_assoc]
  rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- At every interior probability the iterates converge to the input's diagonal part. -/
theorem tendsto_iterate_phaseFlip (h₀ : 0 < p) (h₁ : p < 1) (ρ : Density H) :
    Tendsto (fun n => (phaseFlip b p hp₀ hp₁).map^[n] ρ) atTop (𝓝 ((dephase b).map ρ)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Density.dist_eq_traceDistance, traceDistance_iterate_phaseFlip_dephase]
  have h : |1 - 2 * p| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) h).mul_const
    (ρ.traceDistance ((dephase b).map ρ))

end Qudit.QuantumChannel

namespace Qudit

/-- The X eigenbasis, ordered as the plus state followed by the minus state. -/
def Qubit.xBasis : OrthonormalBasis (Fin 2) ℂ Qubit.state :=
  (ZBasis 2).map (LIEquivOfIsUnitary Qubit.H.asHom)

/-- Hadamard exchanges the Z and X eigenbases without changing the eigenvalue labels. -/
theorem Qubit.pauliX_xBasis (i : Fin 2) :
    pauliX.asHom.hom (xBasis i) = if i = 0 then xBasis i else -xBasis i := by
  have h := congrArg (fun U : CategoryTheory.End Qubit => U.asHom.hom (ZBasis 2 i))
    H_mul_pauliZ.symm
  change pauliX.asHom.hom (xBasis i) = H.asHom.hom (pauliZ.asHom.hom (ZBasis 2 i)) at h
  rw [h, pauliZ_basis, apply_ite H.asHom.hom, map_neg]
  rfl

namespace QuantumChannel

open Qubit

variable (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)

/-- A random Pauli X with flip probability `p`. -/
def bitFlip : QuantumChannel Qubit Qubit :=
  mix p hp₀ hp₁ (ofIsometry pauliX.asHom) (id Qubit)

/-- The bit-flip and phase-flip descriptions agree on the entire operator space. -/
theorem bitFlip_eq_phaseFlip :
    bitFlip p hp₀ hp₁ = phaseFlip xBasis p hp₀ hp₁ := by
  have hx : (phaseFlipZ xBasis).val = pauliX.asHom.hom := by
    rw [phaseFlipZ_val]
    apply xBasis.toBasis.ext
    intro i
    change (_ - _ : Operator Qubit) (xBasis i) = pauliX.asHom.hom (xBasis i)
    rw [pauliX_xBasis]
    fin_cases i <;> simp [Operator.outer_apply, xBasis.inner_eq_ite]
  have hu : ofUnitary (phaseFlipZ xBasis) = ofIsometry pauliX.asHom :=
    QuantumChannel.ext (congrArg Superoperator.conjugate hx)
  rw [phaseFlip_eq_mix, hu, bitFlip]

/-- Measuring X and forgetting the outcome with probability `2p` implements a bit flip. -/
theorem bitFlip_eq_mix_dephase (hp : p ≤ 1 / 2) :
    bitFlip p hp₀ hp₁ = mix (2 * p) (by positivity) (by linarith) (dephase xBasis) (id Qubit) := by
  rw [bitFlip_eq_phaseFlip, phaseFlip_eq_mix_dephase _ _ _ _ hp]

/-- Except at zero noise, exactly the states diagonal in the X basis are stationary. -/
theorem map_bitFlip_eq_self_iff (ρ : Density Qubit) :
    (bitFlip p hp₀ hp₁).map ρ = ρ ↔ p = 0 ∨ (ρ.toMatrix xBasis).IsDiag := by
  rw [bitFlip_eq_phaseFlip, map_phaseFlip_eq_self_iff, Matrix.isDiag_iff_diagonal_diag,
    ← toMatrix_map_dephase]
  exact or_congr Iff.rfl ⟨fun h => congrArg (Density.toMatrix · xBasis) h,
    fun h => Density.ext ((LinearMap.toMatrixOrthonormal xBasis).injective h)⟩

/-- Distinct X eigenstates witness failure of strict contraction at every probability. -/
theorem not_strictlyContractive_bitFlip : ¬ (bitFlip p hp₀ hp₁).StrictlyContractive := by
  rw [bitFlip_eq_phaseFlip]
  exact not_strictlyContractive_phaseFlip xBasis p hp₀ hp₁

end QuantumChannel

end Qudit
