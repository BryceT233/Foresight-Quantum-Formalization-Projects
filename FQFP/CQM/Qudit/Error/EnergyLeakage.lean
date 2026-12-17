/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Local.ImaginaryTime
public import FQFP.CQM.Qudit.Error.LowEnergyCommutator
import FQFP.Analysis.InnerProductSpace.TraceNorm
import FQFP.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Leakage across energy windows

Imaginary-time conjugation separates the cost of the energy gap from the
growth of the support of an observable.
-/

@[expose] public noncomputable section

open Finset NormedSpace Qudit

namespace Qudit.Operator

variable {S : Qudit} {H : Operator S}

private lemma exp_smul_basis (hH : H.IsSymmetric) (s : ℝ) (i) :
    exp (s • H) (hH.eigenvectorBasis rfl i) =
      (Real.exp (s * hH.eigenvalues rfl i) : ℂ) • hH.eigenvectorBasis rfl i := by
  rw [Complex.ofReal_exp]
  apply exp_apply_of_eigenvector
  simp [LinearMap.smul_apply, hH.apply_eigenvectorBasis, ← Complex.coe_smul, smul_smul]

-- Only the eigenvalues retained by the projection contribute to the norm.
private lemma norm_exp_mul_projection_le (hH : H.IsSymmetric) (p : ℝ → Prop) [DecidablePred p]
    {P : Operator S} {s C : ℝ} (hP : ∀ i, P (hH.eigenvectorBasis rfl i) =
      if p (hH.eigenvalues rfl i) then hH.eigenvectorBasis rfl i else 0)
    (hC : ∀ a, p a → s * a ≤ C) : ‖exp (s • H) * P‖ ≤ Real.exp C := by
  apply LinearMap.opNorm_le_of_diagonal (hH.eigenvectorBasis rfl) _
    (fun i ↦ if p (hH.eigenvalues rfl i) then (Real.exp (s * hH.eigenvalues rfl i) : ℂ)
      else 0) (Real.exp_nonneg _)
  · intro i
    rw [mul_apply_eq_comp, hP]
    split <;> simp [exp_smul_basis]
  · intro i
    split_ifs with hi
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (hC _ hi)
    · simp [Real.exp_nonneg]

/-- On energies at most `E`, forward imaginary time grows at most as `exp (s * E)`. -/
theorem norm_exp_mul_energyProjection_le (hH : H.IsSymmetric) (E : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖exp (s • H) * energyProjection H hH E‖ ≤ Real.exp (s * E) :=
  norm_exp_mul_projection_le hH (· ≤ E)
    (fun i ↦ energyProjection_apply_of_eigenvector hH (hH.apply_eigenvectorBasis rfl i) E)
    (fun _ hi ↦ mul_le_mul_of_nonneg_left hi hs)

/-- Above `F`, backward imaginary time decays at least as fast as `exp (-s * F)`. -/
theorem norm_compl_energyProjection_mul_exp_le (hH : H.IsSymmetric) (F : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖(1 - energyProjection H hH F) * exp ((-s) • H)‖ ≤ Real.exp (-s * F) := by
  have hc := (Commute.one_right H).sub_right (commute_energyProjection hH F)
  rw [← (hc.smul_left (-s)).exp_left.eq]
  refine norm_exp_mul_projection_le hH (F < ·) ?_
    (fun _ hi ↦ mul_le_mul_of_nonpos_left hi.le (neg_nonpos.mpr hs))
  intro i
  rw [LinearMap.sub_apply, one_apply_eq_self,
    energyProjection_apply_of_eigenvector hH (hH.apply_eigenvectorBasis rfl i)]
  simp [← not_le, ite_not, sub_ite]

/-- Spectral cost of crossing a gap, for any observable and any nonnegative imaginary time. -/
theorem norm_energyLeakage_le_conjugation (hH : H.IsSymmetric) (O : Operator S) (E F : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖(1 - energyProjection H hH F) * O * energyProjection H hH E‖ ≤
      Real.exp (-s * (F - E)) * ‖exp (s • H) * O * exp ((-s) • H)‖ := by
  let L := (1 - energyProjection H hH F) * exp ((-s) • H)
  let C := exp (s • H) * O * exp ((-s) • H)
  let R := exp (s • H) * energyProjection H hH E
  let : NormedAlgebra ℚ (Operator S) := .restrictScalars ℚ ℂ _
  have hc : exp ((-s) • H) * exp (s • H) = 1 := by
    rw [neg_smul, TrotterError.exp_neg_mul_self]
  have hid : L * C * R = (1 - energyProjection H hH F) * O * energyProjection H hH E := by
    dsimp [L, C, R]
    simp only [mul_assoc, ← mul_assoc (exp ((-s) • H)) (exp (s • H)), hc, one_mul]
  rw [← hid]
  calc
    _ ≤ Real.exp (-s * F) * ‖C‖ * Real.exp (s * E) :=
      norm_mul_le_of_le (norm_mul_le_of_le (norm_compl_energyProjection_mul_exp_le hH F hs)
        le_rfl) (norm_exp_mul_energyProjection_le hH E hs)
    _ = _ := by rw [mul_right_comm, ← Real.exp_add, mul_sub, neg_mul s E, sub_neg_eq_add]

end Qudit.Operator

namespace TrotterError.Interaction

variable {S : Qudit} {N : ℕ} {D : LocalAlgebras N (Operator S)}

-- Separate the support size from the gap between the two energy cutoffs.
private lemma leakage_exponent {k g : ℝ} (hk : 0 < k) (hg : 0 < g) (E F n : ℝ) :
    -(F - E - 3 * g * n) / (4 * k * g) = 3 / 4 * (n / k) - (F - E) / (4 * k * g) := by
  field_simp
  ring

/-- Exponential suppression of a local observable between two energy windows. -/
theorem norm_energyLeakage_le (P : Interaction D) {k : ℕ} {g : ℝ}
    (hk : 0 < k) (hg : 0 < g) (hb : P.Bounded k g) {X : Finset (Fin N)} {O : Operator S}
    (hO : O ∈ D.onSites X) (E F : ℝ) (hH : P.total.IsSymmetric) :
    ‖(1 - Operator.energyProjection P.total hH F) * O * Operator.energyProjection P.total hH E‖ ≤
      ‖O‖ * Real.exp (-(F - E - 3 * g * X.card) / (4 * k * g)) := by
  let s : ℝ := (4 * k * g)⁻¹
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hz : 2 * k * g * s = 1 / 2 := by dsimp [s]; field_simp; norm_num
  have hc := P.norm_exp_conj_le_of_supported hk hg.le hb hO hs (by rw [hz]; norm_num)
  rw [hz, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
    div_inv_eq_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hc
  apply (Operator.norm_energyLeakage_le_conjugation hH O E F hs).trans
  apply (mul_le_mul_of_nonneg_left hc (Real.exp_nonneg _)).trans
  rw [← mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hl : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  dsimp [s]
  rw [leakage_exponent hk' hg, neg_mul, inv_mul_eq_div, sub_eq_add_neg, add_comm]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hl (by positivity)) _

/-- Summing the leakage of the individual nested brackets retains their local supports. -/
theorem sum_norm_energyLeakage_nestedBracket_le {q k : ℕ} {g : ℝ} (H : Interaction D)
    (P : Fin (q + 1) → Interaction D) (hk : 0 < k) (hg : 0 < g) (hb : H.Bounded k g)
    (hl : ∀ j, (P j).Bounded k g) (hp : ∀ j i, ((P j).term i).IsPositive)
    (hne : ∀ i, ((P 0).support i).Nonempty) (E F : ℝ) (hH : H.total.IsSymmetric) :
    ∑ i, ‖(1 - Operator.energyProjection H.total hH F) * (nestedBracket P).term i *
        Operator.energyProjection H.total hH E‖ ≤
      q.factorial * (2 * k * g) ^ q * (N * g) *
        Real.exp (3 * (q + 1) / 4 - (F - E) / (4 * k * g)) := by
  let c := Real.exp (3 * (q + 1) / 4 - (F - E) / (4 * k * g))
  calc
    _ ≤ ∑ i, ‖(nestedBracket P).term i‖ * c := by
      apply sum_le_sum
      intro i _
      apply (H.norm_energyLeakage_le hk hg hb ((nestedBracket P).supported i) E F hH).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [leakage_exponent hk' hg, mul_div_right_comm (3 : ℝ) (q + 1)]
      gcongr
      rw [div_le_iff₀ hk']
      exact_mod_cast card_support_nestedBracket_le P (fun j ↦ (hl j).1) i
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_norm_nestedBracket_le P hg.le hp hl hne)
        (Real.exp_nonneg _)

end TrotterError.Interaction
