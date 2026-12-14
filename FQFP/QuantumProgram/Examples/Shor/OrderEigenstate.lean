/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/OrderFindingEigenstate.lean: normalized orbit Fourier states and reconstruction.
AxQM/Concrete/OrderFindingOrbit.lean: indexing one multiplicative orbit by its period.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.Shor.ControlledModMul
public import FQFP.QuantumProgram.PhaseEstimation.Readout
public import Mathlib.Analysis.Fourier.ZMod

/-! # Fourier states of the enabled modular multiplication orbit -/

@[expose] public noncomputable section

open Qudit
open scoped ComplexConjugate

namespace QuantumProgram.Shor

variable {N n : ℕ} [NeZero N] (a : (ZMod N)ˣ)

/-- The multiplicative orbit in a finite residue ring has positive period. -/
scoped instance : NeZero (orderOf a) := ⟨(orderOf_pos a).ne'⟩

/-- The basis ket for one point of the orbit with the enable bit set and scratch clean. -/
def orbitKet (n : ℕ) (k : ZMod (orderOf a)) : (qubitMemory n).state :=
  NativeGate.wordBasis (residueWord n true ((a ^ k.val : (ZMod N)ˣ) : ZMod N).val)

/-- Distinct orbit positions give orthogonal words whenever the residue register fits. -/
theorem orthonormal_orbitKet (fits : 2 * N ≤ 2 ^ n) : Orthonormal ℂ (orbitKet a n) := by
  apply (qubitWordBasis n).orthonormal.comp
  intro k l he
  let x (j : ZMod (orderOf a)) : Fin N :=
    ⟨((a ^ j.val : (ZMod N)ˣ) : ZMod N).val, ZMod.val_lt _⟩
  have hw : (residueWord n true (x k).val).toNat = (residueWord n true (x l).val).toNat :=
    congrArg Fin.val he
  rw [residueWord_toNat_of_le fits, residueWord_toNat_of_le fits] at hw
  have hx : (x k).val = (x l).val := by lia
  apply ZMod.val_injective
  exact pow_injOn_Iio_orderOf k.val_lt l.val_lt (Units.ext ((ZMod.val_injective N) hx))

/-- Uniform real amplitude of each member of a finite cyclic orbit. -/
def orbitAmplitude (r : ℕ) : ℝ := (Real.sqrt r)⁻¹

private lemma amplitude_sq {r : ℕ} :
    orbitAmplitude r * orbitAmplitude r = (r : ℝ)⁻¹ := by
  rw [orbitAmplitude, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg r)]

/-- Normalized negative-exponent DFT on the encoded orbit. -/
def orbitFourier (n : ℕ) (s : ZMod (orderOf a)) : (qubitMemory n).state :=
  (orbitAmplitude (orderOf a) : ℂ) • ZMod.dft (orbitKet a n) s

/-- Orbit Fourier vectors form an orthonormal family on the physical register. -/
theorem orthonormal_orbitFourier (fits : 2 * N ≤ 2 ^ n) :
    Orthonormal ℂ (orbitFourier a n) := by
  classical
  rw [orthonormal_iff_ite]
  intro s t
  rw [orbitFourier, orbitFourier, inner_smul_left, inner_smul_right,
    ZMod.dft_apply, ZMod.dft_apply, (orthonormal_orbitKet a fits).inner_sum]
  have hc (k : ZMod (orderOf a)) :
      conj (ZMod.stdAddChar (-(k * s))) * ZMod.stdAddChar (-(k * t)) =
        ZMod.stdAddChar (k * (s - t)) := by
    rw [← AddChar.map_neg_eq_conj, neg_neg, ← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]
  simp only [hc, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ZMod.card,
    Complex.conj_ofReal, sub_eq_zero]
  split_ifs with h
  · rw [← mul_assoc, ← Complex.ofReal_mul, amplitude_sq, Complex.ofReal_inv, Complex.ofReal_natCast,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (orderOf_pos a).ne')]
  · simp

/-- The physical unit state with phase label `s` on the encoded orbit. -/
def orderEigenstate (fits : 2 * N ≤ 2 ^ n) (s : ZMod (orderOf a)) : UnitState (qubitMemory n) :=
  ⟨orbitFourier a n s, (state.normalized_iff_norm_eq_one _).mpr
    ((orthonormal_orbitFourier a fits).norm_eq_one s)⟩

/-- Fourier inversion reconstructs every basis ket in the orbit. -/
theorem orderEigenstate_reconstruct (fits : 2 * N ≤ 2 ^ n) (k : ZMod (orderOf a)) :
    ∑ s, ((orbitAmplitude (orderOf a) : ℂ) * ZMod.stdAddChar (s * k)) •
      (orderEigenstate a fits s).val = orbitKet a n k := by
  have hi := congrFun (ZMod.dft.symm_apply_apply (orbitKet a n)) k
  rw [ZMod.invDFT_apply, Finset.smul_sum] at hi
  convert hi using 1
  apply Finset.sum_congr rfl
  intro s _
  change _ • ((orbitAmplitude _ : ℂ) • _) = _
  rw [smul_smul, smul_smul, mul_right_comm, ← Complex.ofReal_mul, amplitude_sq,
    Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Initializing to residue one gives the uniform superposition over all phase labels. -/
theorem orderEigenstate_sum_eq_one (hN : 1 < N) (fits : 2 * N ≤ 2 ^ n) :
    ∑ s, (orbitAmplitude (orderOf a) : ℂ) • (orderEigenstate a fits s).val =
      NativeGate.wordBasis (residueWord n true 1) := by
  simpa [orbitKet, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN] using
    orderEigenstate_reconstruct a fits 0

/-- Modular multiplication advances one step around the enabled orbit, including wraparound. -/
theorem ImplementsControlledModMul.unitary_orbitKet {gs : List (NativeGate n)}
    (h : ImplementsControlledModMul gs N (a : ZMod N).val) (k : ZMod (orderOf a)) :
    NativeGate.unitary gs (orbitKet a n k) = orbitKet a n (k + 1) := by
  let x : Fin N := ⟨((a ^ k.val : (ZMod N)ˣ) : ZMod N).val, ZMod.val_lt _⟩
  have hp : a ^ (k + 1).val = a * a ^ k.val := by
    rw [← ZMod.natCast_zmod_val k, ← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast,
      pow_mod_orderOf, ZMod.val_natCast, Nat.mod_eq_of_lt k.val_lt, pow_succ']
  simpa [orbitKet, hp, ZMod.val_mul, x] using h.unitary_basis true x

/-- On the encoded Fourier state the certified gates act by the positive eigenphase. -/
theorem ImplementsControlledModMul.unitary_orderEigenstate {gs : List (NativeGate n)}
    (h : ImplementsControlledModMul gs N (a : ZMod N).val) (s : ZMod (orderOf a)) :
    NativeGate.unitary gs (orderEigenstate a h.fits s).val =
      ZMod.stdAddChar s • (orderEigenstate a h.fits s).val := by
  change NativeGate.unitary gs ((orbitAmplitude _ : ℂ) • ZMod.dft (orbitKet a n) s) =
    _ • ((orbitAmplitude _ : ℂ) • ZMod.dft (orbitKet a n) s)
  rw [map_smul, smul_comm (ZMod.stdAddChar s)]
  congr 1
  rw [ZMod.dft_apply, map_sum, Finset.smul_sum]
  simp only [map_smul, h.unitary_orbitKet a, smul_smul]
  refine (Fintype.sum_equiv (Equiv.addRight 1) _ _ ?_)
  intro k
  simp only [Equiv.coe_addRight]
  rw [← AddChar.map_add_eq_mul]
  congr 2
  ring

/-- Phase estimation on the equal-amplitude expansion of residue one averages the ideal laws. -/
theorem orderEigenstate_readout (fits : 2 * N ≤ 2 ^ n) (q : ℕ) (y : ℤ) :
    ‖∑ s : ZMod (orderOf a), ((orbitAmplitude (orderOf a) : ℂ) *
        PhaseEstimation.kernel q (s.val / (orderOf a : ℝ) - y / q)) •
      (orderEigenstate a fits s).val‖ ^ 2 =
        (orderOf a : ℝ)⁻¹ * ∑ s : ZMod (orderOf a),
          PhaseEstimation.readout q (s.val / (orderOf a : ℝ)) y := by
  simp only [orderEigenstate]
  rw [PhaseEstimation.spectral_readout (orbitFourier a n) (orthonormal_orbitFourier a fits)
    (fun _ => (orbitAmplitude (orderOf a) : ℂ)) (fun s => s.val / (orderOf a : ℝ)) q y,
    Finset.mul_sum]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ orbitAmplitude (orderOf a)
    from inv_nonneg.mpr (Real.sqrt_nonneg _)), sq, amplitude_sq]

/-- The orbit character is measured in turns in the phase-estimation kernel. -/
lemma stdAddChar_eq_turn {r : ℕ} [NeZero r] (s : ZMod r) :
    ZMod.stdAddChar s = PhaseEstimation.turn (s.val / (r : ℝ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, PhaseEstimation.turn]
  push_cast
  congr 1
  ring

/-- Fourier readout of the actual modular multiplier powers on residue one is the uniform
average of the single-eigenphase readouts. -/
theorem ImplementsControlledModMul.readout_one {gs : List (NativeGate n)}
    (h : ImplementsControlledModMul gs N (a : ZMod N).val) (hN : 1 < N) (q : ℕ) (y : ℤ) :
    ‖(q : ℂ)⁻¹ • ∑ j ∈ Finset.range q, PhaseEstimation.turn (-(y / (q : ℝ))) ^ j •
        ((NativeGate.unitary gs).toLinearEquiv.toLinearMap ^ j)
          (NativeGate.wordBasis (residueWord n true 1))‖ ^ 2 =
      (orderOf a : ℝ)⁻¹ * ∑ s : ZMod (orderOf a),
        PhaseEstimation.readout q (s.val / (orderOf a : ℝ)) y := by
  let U := (NativeGate.unitary gs).toLinearEquiv.toLinearMap
  let ψ := orderEigenstate a h.fits
  let φ (s : ZMod (orderOf a)) := s.val / (orderOf a : ℝ)
  have hp (s : ZMod (orderOf a)) (j : ℕ) :
      (U ^ j) (ψ s).val = PhaseEstimation.turn (φ s) ^ j • (ψ s).val := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, pow_succ, ← stdAddChar_eq_turn,
        show U (ψ s).val = _ from h.unitary_orderEigenstate a s, smul_smul]
  rw [← orderEigenstate_readout a h.fits q y]
  congr 2
  rw [← orderEigenstate_sum_eq_one a hN h.fits]
  simp only [map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  change ∑ j ∈ Finset.range q, _ • (_ • (_ • ((U ^ j) (ψ s).val))) = _
  simp only [hp, smul_smul, PhaseEstimation.kernel, div_eq_mul_inv, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [sub_eq_add_neg, PhaseEstimation.turn_add, mul_pow]
  congr 1
  dsimp only [φ]
  simp only [div_eq_mul_inv]
  ring

end QuantumProgram.Shor
