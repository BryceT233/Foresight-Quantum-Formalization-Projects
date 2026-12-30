/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/AmplitudeDampingMasterEquation.lean
Adapt lindbladGenerator, dampedRho and dampedRho_hasDerivAt as
amplitudeDampingGenerator, amplitudeDampingFlow and hasDerivAt_amplitudeDampingFlow.
Replace dampedRho_eq_kraus by toMatrix_amplitudeDamping_eq_flow using FQFP's channel.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.AmplitudeDamping
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Spontaneous emission in the energy basis

Nielsen and Chuang, Problem 8.1, equation (8.188). The real-time extension
solves the differential equation even at zero. For nonnegative rates and
times the trajectory is precisely the action of the two-Kraus channel.
-/

@[expose] public noncomputable section

open Matrix

namespace Qudit.QuantumChannel

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- Lindblad generator with jump operator `|0⟩⟨1|` and emission rate `r`. -/
def amplitudeDampingGenerator (r : ℝ) (M : Mat₂) : Mat₂ :=
  let L : Mat₂ := !![0, 1; 0, 0]
  (-((r : ℂ) / 2)) • (Lᴴ * L * M + M * (Lᴴ * L) - (2 : ℂ) • (L * M * Lᴴ))

/-- Population loss feeds the ground state. Coherences decay at half the rate. -/
theorem amplitudeDampingGenerator_eq (r : ℝ) (M : Mat₂) :
    amplitudeDampingGenerator r M =
      !![(r : ℂ) * M 1 1, -((r : ℂ) / 2) * M 0 1;
         -((r : ℂ) / 2) * M 1 0, -(r : ℂ) * M 1 1] := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp only [amplitudeDampingGenerator, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    simp <;> ring

/-- Solution in the energy basis for initial matrix `M`. -/
def amplitudeDampingFlow (r : ℝ) (M : Mat₂) (t : ℝ) : Mat₂ :=
  let u : ℂ := Real.exp (-r * t)
  let v : ℂ := Real.exp (-(r / 2) * t)
  !![M 0 0 + (1 - u) * M 1 1, v * M 0 1; v * M 1 0, u * M 1 1]

/-- Initial value of the master equation. -/
theorem amplitudeDampingFlow_zero (r : ℝ) (M : Mat₂) :
    amplitudeDampingFlow r M 0 = M := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [amplitudeDampingFlow]

private lemma decay_deriv (r t : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.exp (-r * s) : ℂ))
      (-(r : ℂ) * Real.exp (-r * t)) t := by
  simpa [Function.comp_def, mul_comm] using
    (((hasDerivAt_id' t).const_mul (-r)).exp.ofReal_comp)

/-- The trajectory satisfies the amplitude-damping master equation. -/
theorem hasDerivAt_amplitudeDampingFlow (r : ℝ) (M : Mat₂) (t : ℝ) :
    HasDerivAt (amplitudeDampingFlow r M)
      (amplitudeDampingGenerator r (amplitudeDampingFlow r M t)) t := by
  rw [amplitudeDampingGenerator_eq]
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [amplitudeDampingFlow, mul_assoc] using
      (((decay_deriv r t).const_sub (1 : ℂ)).mul_const (M 1 1)).const_add (M 0 0)
  · simpa [amplitudeDampingFlow, mul_assoc] using (decay_deriv (r / 2) t).mul_const (M 0 1)
  · simpa [amplitudeDampingFlow, mul_assoc] using (decay_deriv (r / 2) t).mul_const (M 1 0)
  · simpa [amplitudeDampingFlow, mul_assoc] using (decay_deriv r t).mul_const (M 1 1)

/-- The solution in forward time is the normalized Kraus evolution in any energy basis. -/
theorem toMatrix_amplitudeDamping_eq_flow {H : Qudit} (b : OrthonormalBasis (Fin 2) ℂ H.state)
    (A : Operator H) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    LinearMap.toMatrixOrthonormal b ((amplitudeDamping b (1 - Real.exp (-r * t))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ht)))
      (sub_le_self _ (Real.exp_pos _).le)).toSuperoperator A) =
      amplitudeDampingFlow r (LinearMap.toMatrixOrthonormal b A) t := by
  rw [toMatrix_amplitudeDamping]
  simp only [amplitudeDampingFlow, sub_sub_cancel, ← Real.exp_half,
    show -r * t / 2 = -(r / 2) * t by ring, Complex.ofReal_sub, Complex.ofReal_one]

end Qudit.QuantumChannel
