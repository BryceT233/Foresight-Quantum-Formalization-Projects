/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.PhaseEstimation.Readout
public import TauCeti.Analysis.Fourier.ZMod.Matrix

/-!
# The register Fourier transform in residue coordinates

The positive exponent in the circuit corresponds to the adjoint of the Fourier matrix.
-/

@[expose] public section

namespace QuantumProgram.FourierIteration

open QuantumProgram.PhaseEstimation

/-- Big-endian computational coordinates as residues. -/
def registerResidue (m : ℕ) : (Fin m → Fin 2) ≃ ZMod (2 ^ m) :=
  (wordEquiv m).trans (ZMod.finEquiv _).toEquiv

/-- The relabeling preserves the binary value modulo the register size. -/
theorem registerResidue_apply {m : ℕ} (x : Fin m → Fin 2) :
    registerResidue m x = (binaryValue x : ZMod (2 ^ m)) := by
  have castFin {n : ℕ} [NeZero n] (i : Fin n) : ZMod.finEquiv n i = (i.val : ZMod n) := by
    cases n with
    | zero => exact (Fin.elim0 i)
    | succ n => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (n + 1) i)).symm
  exact (castFin (wordEquiv m x)).trans (by rw [wordEquiv_val])

/-- The QFT kernel in the convention of `TauCeti.conjTranspose_dftMatrix_apply`,
including its normalization factor. -/
theorem qftMatrix_eq_character (m : ℕ) (y x : Fin m → Fin 2) :
    qftMatrix m y x = (Real.sqrt ((2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ *
      ZMod.stdAddChar (registerResidue m x * registerResidue m y) := by
  have hs : Real.sqrt ((2 ^ m : ℕ) : ℝ) = Real.sqrt 2 ^ m := by
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt 2 ^ m by positivity), ← pow_mul,
      mul_comm m 2, pow_mul, Real.sq_sqrt (by norm_num)]
    push_cast
    rfl
  rw [qftMatrix, hs, Complex.ofReal_pow, inv_pow, registerResidue_apply, registerResidue_apply,
    ← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  congr 2
  ring

/-- In residue coordinates the register transform is the normalized adjoint DFT. -/
theorem qftMatrix_eq_dftMatrix_adjoint (m : ℕ) :
    qftMatrix m = (Real.sqrt ((2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ •
      (Matrix.conjTranspose (TauCeti.dftMatrix (2 ^ m))).submatrix
        (registerResidue m) (registerResidue m) := by
  ext y x
  rw [qftMatrix_eq_character, Matrix.smul_apply, Matrix.submatrix_apply,
    TauCeti.conjTranspose_dftMatrix_apply, smul_eq_mul]

end QuantumProgram.FourierIteration
