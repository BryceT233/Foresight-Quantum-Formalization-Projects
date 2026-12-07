/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Local.ImaginaryTime
public import FQFP.CQM.Qudit.Error.LowEnergyCommutator
import FQFP.Analysis.InnerProductSpace.TraceNorm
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

/-- On energies at most `E`, forward imaginary time grows at most as `exp (s * E)`. -/
theorem norm_exp_mul_energyProjection_le (hH : H.IsSymmetric) (E : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖exp (s • H) * energyProjection H hH E‖ ≤ Real.exp (s * E) := by
  let a := hH.eigenvalues rfl
  apply LinearMap.opNorm_le_of_diagonal (hH.eigenvectorBasis rfl) _
    (fun i ↦ if a i ≤ E then (Real.exp (s * a i) : ℂ) else 0) (Real.exp_nonneg _)
  · intro i
    rw [mul_apply_eq_comp,
      energyProjection_apply_of_eigenvector hH (a := a i) (hH.apply_eigenvectorBasis rfl i)]
    split_ifs <;> simp [exp_smul_basis, a]
  · intro i
    split_ifs with hi
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi hs)
    · simp [Real.exp_nonneg]

/-- Above `F`, backward imaginary time decays at least as fast as `exp (-s * F)`. -/
theorem norm_compl_energyProjection_mul_exp_le (hH : H.IsSymmetric) (F : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖(1 - energyProjection H hH F) * exp ((-s) • H)‖ ≤ Real.exp (-s * F) := by
  let a := hH.eigenvalues rfl
  apply LinearMap.opNorm_le_of_diagonal (hH.eigenvectorBasis rfl) _
    (fun i ↦ if a i ≤ F then 0 else (Real.exp (-s * a i) : ℂ)) (Real.exp_nonneg _)
  · intro i
    simp only [mul_apply_eq_comp, exp_smul_basis, map_smul, LinearMap.sub_apply,
      one_apply_eq_self,
      energyProjection_apply_of_eigenvector hH (a := a i) (hH.apply_eigenvectorBasis rfl i)]
    split_ifs <;> simp [a]
  · intro i
    split_ifs with hi
    · simp [Real.exp_nonneg]
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_ge hi) (neg_nonpos.mpr hs))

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
    rw [neg_smul, ← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, exp_zero]
  have hid : L * C * R = (1 - energyProjection H hH F) * O * energyProjection H hH E := by
    dsimp [L, C, R]
    simp only [mul_assoc, ← mul_assoc (exp ((-s) • H)) (exp (s • H)), hc, one_mul]
  rw [← hid]
  calc
    _ ≤ ‖L‖ * ‖C‖ * ‖R‖ := (norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
    _ ≤ Real.exp (-s * F) * ‖C‖ * Real.exp (s * E) := by
      gcongr
      · exact norm_compl_energyProjection_mul_exp_le hH F hs
      · exact norm_exp_mul_energyProjection_le hH E hs
    _ = _ := by rw [show -s * (F - E) = -s * F + s * E by ring, Real.exp_add]; ring

end Qudit.Operator

namespace TrotterError.Interaction

variable {S : Qudit} {N : ℕ} {D : LocalAlgebras N (Operator S)}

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
  have h := mul_le_mul_of_nonneg_right hl (show 0 ≤ (X.card : ℝ) / k by positivity)
  dsimp [s]
  field_simp at h ⊢
  nlinarith [mul_le_mul_of_nonneg_right h hg.le]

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
      have hc := card_support_nestedBracket_le P (fun j ↦ (hl j).1) i
      have hc' : (((nestedBracket P).support i).card : ℝ) ≤ (q + 1) * k := by exact_mod_cast hc
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hc' hg.le]
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_norm_nestedBracket_le P hg.le hp hl hne)
        (Real.exp_nonneg _)

end TrotterError.Interaction
