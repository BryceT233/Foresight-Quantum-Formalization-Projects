/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ExponentialCalculus
public import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Commutator action on a local sum

Exponential conjugation of each local summand only sees the acting terms meeting
its support. Phragmén–Lindelöf transfers this exponential type to the norm of the
whole input, retaining cancellations between its summands.
-/

@[expose] public noncomputable section

namespace TrotterError

open Filter Asymptotics Complex NormedSpace Metric
open scoped Topology

private theorem norm_le_exp_re {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (hf : Differentiable ℂ f) {B C σ : ℝ} (hσ : 0 ≤ σ)
    (hg : ∀ z, ‖f z‖ ≤ B * Real.exp (σ * ‖z‖)) (hi : ∀ y : ℝ, ‖f (y * I)‖ ≤ C)
    (z : ℂ) (hz : 0 ≤ z.re) : ‖f z‖ ≤ C * Real.exp (σ * z.re) := by
  let g (w : ℂ) := Complex.exp (-(σ : ℂ) * w) • f w
  have hn w : ‖g w‖ = Real.exp (-(σ * w.re)) * ‖f w‖ := by
    simp [g, norm_smul, Complex.norm_exp, Complex.mul_re]
  have h := PhragmenLindelof.right_half_plane_of_bounded_on_real (f := g)
    (((differentiable_id.const_mul _).cexp.smul hf).diffContOnCl) (C := C) (z := z)
  have hbound : ‖g z‖ ≤ C := by
    apply h _ _ _ hz
    · refine ⟨1, by norm_num, σ, isBigO_iff.mpr ⟨B, eventually_inf_principal.mpr ?_⟩⟩
      filter_upwards with w hw
      rw [hn, Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hσ hw.le)))).trans (hg w)
    · refine ⟨B, ?_⟩
      change ∀ᶠ x : ℝ in atTop, ‖g x‖ ≤ B
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [hn, Complex.ofReal_re]
      have hh := hg (x : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hx] at hh
      calc
        _ ≤ Real.exp (-(σ * x)) * (B * Real.exp (σ * x)) :=
          mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
        _ = B := by rw [Real.exp_neg]; field_simp
    · intro y
      simpa only [hn, Complex.re_ofReal_mul, I_re, mul_zero, neg_zero, Real.exp_zero, one_mul]
        using hi y
  rw [hn, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hbound
  simpa only [mul_comm] using hbound

/-- An entire function bounded by `C` on the imaginary axis and of exponential type
`σ` has derivative norm at zero at most `3 σ C`, independently of the growth prefactor. -/
theorem norm_deriv_zero_le_of_exp_type {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (hf : Differentiable ℂ f) {B C σ : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C)
    (hg : ∀ z, ‖f z‖ ≤ B * Real.exp (σ * ‖z‖)) (hi : ∀ y : ℝ, ‖f (y * I)‖ ≤ C) :
    ‖deriv f 0‖ ≤ 3 * σ * C := by
  have hb (z : ℂ) : ‖f z‖ ≤ C * Real.exp (σ * |z.re|) := by
    rcases le_total 0 z.re with hz | hz
    · rw [abs_of_nonneg hz]; exact norm_le_exp_re hf hσ.le hg hi z hz
    · have h := norm_le_exp_re (f := fun w ↦ f (-w)) (hf.comp differentiable_neg) hσ.le
        (fun w ↦ by simpa using hg (-w)) (fun y ↦ by simpa using hi (-y)) (-z) (by simpa)
      simpa [abs_of_nonpos hz] using h
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := f) (c := 0)
    (inv_pos.mpr hσ) hf.diffContOnCl (C := C * Real.exp 1) (fun z hz ↦ by
      have hn : ‖z‖ = σ⁻¹ := by simpa [mem_sphere] using hz
      apply (hb z).trans
      apply mul_le_mul_of_nonneg_left _ hC
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left ((abs_re_le_norm z).trans_eq hn) hσ.le).trans_eq
        (mul_inv_cancel₀ hσ.ne'))
  rw [div_inv_eq_mul] at h
  nlinarith [mul_nonneg (mul_nonneg hC hσ.le) (sub_nonneg.mpr Real.exp_one_lt_three.le)]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private def conjugateExp (P X : A) (z : ℂ) : A := exp (z • P) * X * exp ((-z) • P)

private theorem conjugateExp_remove {P Q X : A} (h : Commute Q (P - Q))
    (hs : Commute (P - Q) X) (z : ℂ) : conjugateExp P X z = conjugateExp Q X z := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let R := P - Q
  have he (v : ℂ) : exp (v • P) = exp (v • Q) * exp (v • R) := by
    rw [← exp_add_of_commute ((h.smul_left v).smul_right v), ← smul_add]
    simp
  have hi : exp (z • R) * exp ((-z) • R) = 1 := by
    rw [neg_smul, ← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  unfold conjugateExp
  rw [he, he (-z), ((h.smul_left (-z)).smul_right (-z)).exp.eq]
  calc
    _ = exp (z • Q) * ((exp (z • R) * X) * exp ((-z) • R)) * exp ((-z) • Q) := by
      simp only [mul_assoc, R]
    _ = _ := by rw [((hs.smul_left z).exp_left).eq, mul_assoc X, hi, mul_one]

/-- If each summand only sees a commuting part of a self-adjoint `P` of norm at most
`b`, then commutation with `P` costs at most `6 b` on their whole complex span. -/
theorem norm_lie_le_of_local_parts [StarRing A] [CStarRing A] [StarModule ℂ A]
    {P X : A} (hP : star P = P) {S : Set A} (hX : X ∈ Submodule.span ℂ S)
    {b : ℝ} (hb : 0 < b)
    (hparts : ∀ Y ∈ S, ∃ Q : A, Commute Q (P - Q) ∧ Commute (P - Q) Y ∧ ‖Q‖ ≤ b) :
    ‖P * X - X * P‖ ≤ 6 * b * ‖X‖ := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim (P * X) (X * P), sub_self, norm_zero]; positivity
  have hg : ∃ B : ℝ, ∀ z, ‖conjugateExp P X z‖ ≤ B * Real.exp (2 * b * ‖z‖) := by
    induction hX using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨Q, hc, hy, hq⟩ := hparts Y hY
      refine ⟨‖Y‖, fun z ↦ ?_⟩
      rw [conjugateExp_remove hc hy]
      calc
        _ ≤ (Real.exp (‖z‖ * b) * ‖Y‖) * Real.exp (‖z‖ * b) := by
          apply (norm_mul_le ..).trans
          apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
          · apply (norm_mul_le ..).trans
            gcongr
            exact (FQFP.norm_exp_le _).trans (Real.exp_le_exp.mpr (by rw [norm_smul]; gcongr))
          · apply (FQFP.norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
            rw [norm_smul, norm_neg]; gcongr
        _ = _ := by rw [show 2 * b * ‖z‖ = ‖z‖ * b + ‖z‖ * b by ring, Real.exp_add]; ring
    | zero => exact ⟨0, by simp [conjugateExp]⟩
    | add x y _ _ hx hy =>
      obtain ⟨B, hB⟩ := hx
      obtain ⟨D, hD⟩ := hy
      refine ⟨B + D, fun z ↦ ?_⟩
      simpa only [conjugateExp, mul_add, add_mul] using
        (norm_add_le (conjugateExp P x z) (conjugateExp P y z)).trans (add_le_add (hB z) (hD z))
    | smul a x _ hx =>
      obtain ⟨B, hB⟩ := hx
      refine ⟨‖a‖ * B, fun z ↦ ?_⟩
      simpa only [conjugateExp, mul_smul_comm, smul_mul_assoc, norm_smul, mul_assoc] using
        mul_le_mul_of_nonneg_left (hB z) (norm_nonneg a)
  have hd (z : ℂ) := (((hasDerivAt_exp_smul_const P z).mul_const X).mul
    ((hasDerivAt_exp_smul_const P (-z)).scomp z (hasDerivAt_neg z)))
  obtain ⟨B, hB⟩ := hg
  have h := norm_deriv_zero_le_of_exp_type (f := conjugateExp P X)
    (fun z ↦ (hd z).differentiableAt) (by positivity : 0 < 2 * b) (norm_nonneg X) hB
    (fun y ↦ by
      let v := ((y : ℂ) * I) • P
      have hv : star v = -v := by simp [v, star_smul, hP]
      let u : unitary A := ⟨exp v, exp_mem_unitary_of_mem_skewAdjoint hv⟩
      let w : unitary A := ⟨exp (-v), exp_mem_unitary_of_mem_skewAdjoint
        (show star (-v) = -(-v) by rw [star_neg, hv])⟩
      change ‖NormedSpace.exp v * X * NormedSpace.exp ((-((y : ℂ) * I)) • P)‖ ≤ ‖X‖
      rw [neg_smul]
      exact (show ‖(u : A) * X * (w : A)‖ = ‖X‖ by
        rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]).le)
  have hd₀ : HasDerivAt (conjugateExp P X) (P * X - X * P) 0 :=
    (hd 0).congr_deriv (by simp [sub_eq_add_neg])
  rw [hd₀.deriv] at h
  linarith only [h]

end TrotterError
