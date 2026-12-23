/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

module

public import FQFP.CQM.Qudit.Measurement.POVM
public import FQFP.QuantumProgram.Circuit.Fourier.Inverse
public import FQFP.QuantumProgram.PhaseEstimation.Kernel

/-!
# Circuit semantics of the ideal phase readout

The binary-weighted eigenphase register is a product of equatorial qubit states. The verified
inverse circuit on this state has the geometric-sum amplitude, including off-grid phases.
-/

@[expose] public noncomputable section

open scoped TauCeti.DaggerCategory

namespace QuantumProgram.PhaseEstimation

open CategoryTheory CategoryTheory.DaggerCategory Qudit Qudit.Qubit
open FourierIteration InverseFourier Complex
open scoped ComplexConjugate

/-- Big-endian labels of the Fourier register as integers in its output range. -/
def wordEquiv (m : ℕ) : (Fin m → Fin 2) ≃ Fin (2 ^ m) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv

lemma wordEquiv_val {m : ℕ} (x : Fin m → Fin 2) : (wordEquiv m x).val = binaryValue x := by
  rw [wordEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply, binaryValue]
  have h := Equiv.sum_comp (Fin.revPerm (n := m)) (fun i => (x i).val * 2 ^ i.rev.val)
  simpa [Equiv.arrowCongr, Fin.val_rev, Nat.sub_sub, Nat.add_comm] using h

/-- Register after the controlled powers on an eigenvector with phase `φ` in turns. -/
def eigenRegister (m : ℕ) (φ : ℝ) : UnitState (Memory m) :=
  product fun i : Fin m => phaseState (2 * Real.pi * φ * 2 ^ i.rev.val)

private lemma register_coordinate {m : ℕ} (φ : ℝ) (x : Fin m → Fin 2) :
    inner ℂ (registerBasis (ZBasis 2) m x) (eigenRegister m φ).val =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ m * turn φ ^ binaryValue x := by
  rw [eigenRegister, product, inner_registerBasis_productState]
  simp_rw [phaseState_coordinate, ← exp_natCast_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← exp_sum, turn, ← exp_natCast_mul]
  congr 2
  unfold binaryValue
  push_cast
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.val_rev]
  have he : m - (i.val + 1) = m - 1 - i.val := by lia
  simp only [he]
  ring

/-- The amplitude of the actual inverse-QFT gate sequence on an arbitrary eigenphase. -/
theorem inverseCircuit_amplitude {m : ℕ} [NeZero m] (φ : ℝ) (y : Fin m → Fin 2) :
    inner ℂ (registerBasis (ZBasis 2) m y) (iqftRevCirOp m (eigenRegister m φ).val) =
      kernel (2 ^ m) (φ - binaryValue y / 2 ^ m) := by
  let B := registerBasis (ZBasis 2) m
  rw [iqftRevCirOp_eq_iqftOp, iqftOp, LinearMap.adjoint_inner_right, qftOp_basis]
  rw [← B.sum_repr (eigenRegister m φ).val, inner_sum]
  simp only [inner_smul_right, B.repr_apply_apply, B, register_coordinate]
  have hcoord (x : Fin m → Fin 2) := (inner_conj_symm (𝕜 := ℂ)
    (fourierState y).val (registerBasis (ZBasis 2) m x)).symm
  simp_rw [hcoord, fourierState_amplitude]
  have coeff : ((Real.sqrt 2 : ℂ)⁻¹) ^ m * ((Real.sqrt 2 : ℂ)⁻¹) ^ m = 1 / (2 : ℂ) ^ m := by
    rw [← mul_pow, ← mul_inv, ← pow_two]
    have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; norm_num
    simp [h]
  have term (x : Fin m → Fin 2) :
      ((Real.sqrt 2 : ℂ)⁻¹ ^ m * turn φ ^ binaryValue x) *
        conj ((Real.sqrt 2 : ℂ)⁻¹ ^ m *
          exp (2 * (Real.pi : ℂ) * binaryValue y * binaryValue x / 2 ^ m * I)) =
      turn (φ - binaryValue y / 2 ^ m) ^ binaryValue x / (2 : ℂ) ^ m := by
    simp only [map_mul, map_pow, map_inv₀, conj_ofReal, ← exp_conj,
      map_div₀, map_ofNat, map_natCast, conj_I, turn, ← exp_natCast_mul]
    rw [mul_mul_mul_comm, coeff, ← exp_add]
    push_cast
    simp only [div_eq_mul_inv]
    rw [mul_comm (cexp _)]
    congr 2 <;> ring
  simp_rw [term]
  rw [← Finset.sum_div]
  unfold kernel
  push_cast
  congr 1
  rw [← Fin.sum_univ_eq_sum_range, ← (wordEquiv m).sum_comp]
  simp only [wordEquiv_val]

/-- The conditional bit amplitude is the computational coordinate after the physical Hadamard. -/
theorem hadamard_bitAmplitude (x : ℝ) (b : Fin 2) :
    inner ℂ (ZBasis 2 b) (Qubit.H.asHom (phaseState (2 * Real.pi * x)).val) = bitAmplitude x b := by
  let B := (ZBasis 2).toBasis
  let A : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 1; 1, -1]
  have h := congrFun (Matrix.repr_toLin B B A (phaseState (2 * Real.pi * x)).val) b
  change inner ℂ _ ((A.toLin B B) _) = _
  rw [← (ZBasis 2).repr_apply_apply]
  change B.repr ((A.toLin B B) _) b = _
  rw [h]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, B,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    phaseState_coordinate]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; norm_num
  have hc : Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I) = turn x := by rw [turn, mul_comm]
  push_cast at hc
  fin_cases b <;> simp [A, bitAmplitude, hc] <;> field_simp <;> ring_nf <;> rw [hsq] <;> ring

/-- Joint probability from repeated single-qubit Hadamard readouts with classical feedback. -/
def feedback : ℕ → ℝ → ℕ → ℝ
  | 0, _, _ => 1
  | m + 1, φ, y =>
    let n := 2 ^ m
    let r := y % n
    let b : Fin 2 := if y < n then 0 else 1
    feedback m (2 * φ) r * ‖bitAmplitude (φ - r / (2 * n)) b‖ ^ 2

/-- The feedforward transcript has the same probability as the inverse Fourier measurement. -/
theorem feedback_eq_readout (m : ℕ) (φ : ℝ) {y : ℕ} (hy : y < 2 ^ m) :
    feedback m φ y = readout (2 ^ m) φ y := by
  induction m generalizing φ y with
  | zero => simp [feedback, readout, kernel, turn]
  | succ m ih =>
    let n := 2 ^ m
    have hn : 0 < n := by dsimp [n]; positivity
    have hy' : y < 2 * n := by simpa [n, pow_succ'] using hy
    let b : Fin 2 := if y < n then 0 else 1
    have he : y % n + (b : ℕ) * n = y := by
      by_cases h : y < n
      · simp [b, h, Nat.mod_eq_of_lt h]
      · simp [b, h, Nat.mod_eq_sub_mod (show n ≤ y by lia),
          Nat.mod_eq_of_lt (show y - n < n by lia)]
        lia
    simp only [feedback]
    rw [ih _ (Nat.mod_lt _ hn), pow_succ' 2 m]
    exact ((readout_feedback hn φ (y % n) b).symm.trans (by rw [he]))

/-- The measured basis probability of the coherent inverse circuit. -/
theorem inverseGate_probability {m : ℕ} [NeZero m] (φ : ℝ) (y : Fin m → Fin 2) :
    (POVM.ofBasis (registerBasis (ZBasis 2) m)).probability
      (Density.pure (UnitState.map (qftGate m)† (eigenRegister m φ))) y =
      readout (2 ^ m) φ (binaryValue y) := by
  rw [POVM.probability_ofBasis_pure]
  change ‖inner ℂ _ (iqftOp m _)‖ ^ 2 = _
  rw [← iqftRevCirOp_eq_iqftOp, inverseCircuit_amplitude]
  simp [readout]

/-- Orthogonal target eigenvectors give an incoherent mixture of eigenphase readout laws
even when the initial amplitudes are coherent. -/
theorem spectral_readout {H : Qudit} {ι : Type*} [Fintype ι] (v : ι → H.state)
    (hv : Orthonormal ℂ v) (a : ι → ℂ) (φ : ι → ℝ) (q : ℕ) (y : ℤ) :
    ‖∑ i, (a i * kernel q (φ i - y / q)) • v i‖ ^ 2 =
      ∑ i, ‖a i‖ ^ 2 * readout q (φ i) y := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hv.inner_sum]
  change Complex.re (∑ i, _) = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (conj _), Complex.mul_conj, ofReal_re, ← Complex.sq_norm, norm_mul, mul_pow]
  rfl

end QuantumProgram.PhaseEstimation
