/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.RealStepEstimate
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.ComplexCell

/-!
# Comparing two holomorphic paths through their right logarithmic derivatives

At real steps the two unitary factors preserve the norm of the relative velocity.
The removable zero of that velocity follows from the real order of stage matching.
-/

@[expose] public noncomputable section

namespace TrotterError

open Filter Set Metric Asymptotics
open scoped Topology
attribute [local instance] clockRealAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A] [CStarRing A]

/-- From real-axis matching of two entire, invertible paths and a common disk
bound on their logarithmic derivative difference, obtain a closed-step estimate. -/
theorem norm_sub_le_of_logDeriv_sub_le {S U : ℂ → A} (hS : Differentiable ℂ S)
    (hU : Differentiable ℂ U) (huS : ∀ z, IsUnit (S z)) (huU : ∀ z, IsUnit (U z))
    (hSr : ∀ t : ℝ, S t ∈ unitary A) (hUr : ∀ t : ℝ, U t ∈ unitary A)
    (n : ℕ) (hmatch : (fun t : ℝ ↦ U t - S t) =O[𝓝 0] (fun t : ℝ ↦ t ^ (n + 1)))
    {R M : ℝ} (hR : 0 < R) (hbd : ∀ z ∈ sphere 0 R,
      ‖deriv U z * Ring.inverse (U z) - deriv S z * Ring.inverse (S z)‖ ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 R) :
    ‖U x - S x‖ ≤ M * R / (n + 1) * (x / R) ^ (n + 1) := by
  obtain ⟨g, hg, heg⟩ := exists_differentiable_factor_of_isBigO_real (hU.sub hS) (n + 1) hmatch
  let I (z : ℂ) := Ring.inverse (S z)
  let J (z : ℂ) := Ring.inverse (U z)
  let P (z : ℂ) := I z * U z
  let f (z : ℂ) := I z * g z
  have hI : Differentiable ℂ I := fun z ↦ (differentiableAt_inverse (huS z)).comp z (hS z)
  have hJ : Differentiable ℂ J := fun z ↦ (differentiableAt_inverse (huU z)).comp z (hU z)
  have hP : Differentiable ℂ P := hI.mul hU
  have hf : Differentiable ℂ f := hI.mul hg
  have hIS z : I z * S z = 1 := Ring.inverse_mul_cancel _ (huS _)
  have hSI z : S z * I z = 1 := Ring.mul_inverse_cancel _ (huS _)
  have hJU z : J z * U z = 1 := Ring.inverse_mul_cancel _ (huU _)
  have hUJ z : U z * J z = 1 := Ring.mul_inverse_cancel _ (huU _)
  have he : P = fun z ↦ 1 + z ^ (n + 1) • f z := by
    funext z
    have hh : U z - S z = z ^ (n + 1) • g z := heg z
    change I z * U z = 1 + z ^ (n + 1) • (I z * g z)
    rw [← mul_smul_comm, ← hh, mul_sub, hIS]; abel
  have h0 : P 0 = 1 := by rw [he]; simp
  let a (z : ℂ) := (n + 1 : ℂ) • f z + z • deriv f z
  have ha : Differentiable ℂ a :=
    (hf.const_smul (n + 1 : ℂ)).add (differentiable_id.smul hf.deriv)
  have hda z : deriv P z = z ^ n • a z := by
    rw [he]
    have hh := (((hasDerivAt_pow (n + 1) z).smul (hf z).hasDerivAt).const_add (1 : A)).deriv
    change deriv (fun x ↦ 1 + x ^ (n + 1) • f x) z = _ at hh
    simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one] at hh
    rw [hh]
    simp only [a, smul_add, smul_smul, pow_succ]
    rw [add_comm, mul_comm (z ^ n) (n + 1 : ℂ)]
  let Ψ (z : ℂ) := S z * deriv P z * J z
  let b (z : ℂ) := S z * a z * J z
  have hSP z : S z * P z = U z := by simp only [P, ← mul_assoc, hSI, one_mul]
  have hΨ z : Ψ z = deriv U z * J z - deriv S z * I z := by
    have hh := ((hS z).hasDerivAt.mul (hP z).hasDerivAt).deriv
    change deriv (fun v ↦ S v * P v) z = _ at hh
    simp_rw [hSP] at hh
    rw [hh, add_mul, mul_assoc (deriv S z), show P z * J z = I z by
      simp only [P, mul_assoc, hUJ, mul_one]]
    dsimp only [Ψ]
    abel
  have hPr (t : ℝ) : HasDerivAt (fun v : ℝ ↦ P v) (deriv P (t : ℂ)) t := by
    simpa using! ((hP (t : ℂ)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      Complex.ofRealCLM.hasDerivAt
  have hb := norm_sub_le_of_analytic_speed hR n (hS.mul ha |>.mul hJ).diffContOnCl
    (Ψ := Ψ) (P := fun t : ℝ ↦ P t) (fun z _ ↦ by
      change S z * deriv P z * J z = z ^ n • (S z * a z * J z)
      rw [hda, mul_smul_comm, smul_mul_assoc])
    (fun z hz ↦ (congrArg norm (hΨ z)).trans_le (hbd z hz))
    ((hP.continuous.comp Complex.continuous_ofReal).continuousOn)
    (fun t _ ↦ (hPr t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ by
      rw [(hPr t).deriv]
      let u : unitary A := ⟨U t, hUr t⟩
      let v : unitary A := ⟨S t, hSr t⟩
      have hh : Ψ t * (u : A) = (v : A) * deriv P (t : ℂ) := by
        change S _ * deriv P _ * J _ * U _ = _; rw [mul_assoc, hJU, mul_one]
      rw [← CStarRing.norm_mul_coe_unitary (Ψ t) u, hh, CStarRing.norm_coe_unitary_mul])
    hx
  rw [Complex.ofReal_zero, h0] at hb
  let v : unitary A := ⟨S x, hSr x⟩
  have heq : (v : A) * (P x - 1) = U x - S x := by
    rw [mul_sub, mul_one]
    exact congrArg (· - S x) (hSP x)
  rw [← heq, CStarRing.norm_coe_unitary_mul]
  exact hb

end TrotterError
