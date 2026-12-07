/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Commutator.WordMajorant
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Local.LowEnergySeries
public import FQFP.CQM.Qudit.Error.GroupedInteraction
public import FQFP.CQM.Qudit.Error.ProjectedDefect

/-!
# Low-energy single-step product-formula bounds

The finite Taylor estimate separates the local energy, the gap suppression and
the global norm of the remainder. The two word counts use the same local estimates.
-/

@[expose] public noncomputable section

open Finset NormedSpace MeasureTheory TrotterError TrotterError.Interaction

namespace Qudit

variable {S : Qudit} {N Υ Γ : ℕ} {D : LocalAlgebras N (Operator S)}
variable (P : ProductFormulaData Υ Γ) (K : Fin Γ → Interaction D)

/-- One product-formula step measured on input energies at most `E`. -/
def lowEnergyStepError (E t : ℝ) : ℝ :=
  ‖(P.eval (groupGenerator K) t - exp (t • ∑ j, groupGenerator K j)) *
    Operator.energyProjection (pooled K).total (pooled K).isSymmetric_total E‖

/-- Grouping the atoms preserves the original exact evolution and the input cutoff. -/
theorem lowEnergyStepError_groupBy (H : Interaction D) (label : H.Label → Fin Γ) (E t : ℝ) :
    lowEnergyStepError P (H.groupBy label) E t =
      ‖(P.eval (groupGenerator (H.groupBy label)) t - exp (t • (-Complex.I • H.total))) *
        Operator.energyProjection H.total H.isSymmetric_total E‖ := by
  simp only [lowEnergyStepError, sum_groupGenerator, pooled_groupBy_total]

private def CountsWords (k : ℕ) (g : ℝ) (rate : ℕ → ℝ) : Prop :=
  ∀ (q : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (f : Operator S →ₗ[ℂ] V)
    {M : ℝ}, 0 ≤ M → (∑ w : Fin (q + 1) → Fin Γ, ‖f (nestedComm (groupGenerator K ∘ w))‖ ≤
      q.factorial * (2 * k * g) ^ q * M) →
      defectWordMass P (f.restrictScalars ℝ) (groupGenerator K) q ≤ rate q * M

private lemma countsWords_fixed {k : ℕ} {g : ℝ} (hg : 0 ≤ g)
    (hc : P.CoeffAbsLeOne) (hΥ : 1 ≤ Υ) :
    CountsWords P K k g (fun q ↦ 2 * (Υ * Γ : ℝ) * (2 * (Υ * Γ : ℝ) * k * g) ^ q) := by
  intro q V _ _ f M hM hw
  apply (defectWordMass_le_of_forall P hc hΥ (f.restrictScalars ℝ) (groupGenerator K)
    (M := q.factorial * (2 * k * g) ^ q * M) (by positivity) (fun w ↦
      (single_le_sum (f := fun z ↦ ‖f (nestedComm (groupGenerator K ∘ z))‖)
        (fun _ _ ↦ norm_nonneg _) (mem_univ w)).trans hw)).trans_eq
  simp only [mul_pow]
  field_simp

private lemma norm_observed_coeff (A : Fin Γ → Operator S) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (f : Operator S →ₗ[ℂ] V) (q : ℕ) :
    ‖f (defectCoeff P A q)‖ ≤ defectWordMass P (f.restrictScalars ℝ) A q := by
  have he := norm_map_additiveKernelCoeff_le P (f.restrictScalars ℝ) A q
  simpa [defectCoeff, map_smul, ← Complex.coe_smul, norm_smul] using he

private theorem lowEnergyStepError_le_truncation {k : ℕ} {g : ℝ} (hk : 0 < k) (hg : 0 < g)
    (hb : (pooled K).Bounded k g) (hpos : ∀ i, ((pooled K).term i).IsPositive)
    (hne : ∀ i, ((pooled K).support i).Nonempty) {rate : ℕ → ℝ} (hr : ∀ q, 0 ≤ rate q)
    (hcount : CountsWords P K k g rate) {p m : ℕ} (hp : 1 ≤ p) (hm : p ≤ m)
    (ho : P.IsOrderOf p (groupGenerator K)) {E F : ℝ} (hEF : E ≤ F) (hF : 0 ≤ F) (t : ℝ) :
    lowEnergyStepError P K E t ≤
      lowEnergyTaylorBound p m rate |t| (N * g) ((F - E) / (4 * k * g)) F := by
  let H := pooled K
  let A := groupGenerator K
  let W : ℝ := N * g
  let gap := (F - E) / (4 * k * g)
  let R := Operator.energyProjection H.total H.isSymmetric_total E
  let L := Operator.energyProjection H.total H.isSymmetric_total F
  have hL : IsStarProjection L := Operator.isStarProjection_energyProjection H.isSymmetric_total F
  have hc (q : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (f : Operator S →ₗ[ℂ] V)
      {M : ℝ} (hM : 0 ≤ M)
      (hs : ∑ i, ‖f ((nestedBracket (fun _ : Fin (q + 1) ↦ H)).term i)‖ ≤
        q.factorial * (2 * k * g) ^ q * M) :
      defectWordMass P (f.restrictScalars ℝ) A q ≤ rate q * M :=
    hcount q f hM ((sum_norm_map_groupGenerator_le K f q).trans hs)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hfull := hc m (LinearMap.id : Operator S →ₗ[ℂ] Operator S) hW
    (sum_norm_nestedBracket_le (fun _ : Fin (m + 1) ↦ H) hg.le (fun _ ↦ hpos) (fun _ ↦ hb) hne)
  have hrem (v : ℝ) : ‖defectRemainder P A m v‖ ≤ |v| ^ m * (rate m * W) := by
    rw [defectRemainder, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (norm_additiveKernelRemainder_le P A (star_groupGenerator K) m v).trans
      (mul_le_mul_of_nonneg_left hfull (by positivity))
  have hi : (∫ v in 0..|t|, ‖defectRemainder P A m (if 0 ≤ t then v else -v)‖) ≤
      |t| ^ (m + 1) * (rate m * W) := by
    apply (Real.le_norm_self _).trans
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := |t| ^ m * (rate m * W))
      (fun v hv ↦ ?_)).trans_eq
    · rw [sub_zero, abs_abs, pow_succ]
      ring
    · rw [Set.uIoc_of_le (abs_nonneg t)] at hv
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      apply (hrem _).trans
      have ha : |if 0 ≤ t then v else -v| = v := by split <;> simp [abs_of_pos hv.1]
      rw [ha]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.1.le hv.2 _) (mul_nonneg (hr m) hW)
  have hleak (q : ℕ) : ‖(1 - L) * defectCoeff P A q * R‖ ≤
      rate q * (W * Real.exp (3 * (q + 1) / 4 - gap)) := by
    let f := LinearMap.mulLeftRight ℂ (1 - L, R)
    apply (norm_observed_coeff P A f q).trans
    apply hc q f (mul_nonneg hW (Real.exp_nonneg _))
    exact (sum_norm_energyLeakage_nestedBracket_le H (fun _ : Fin (q + 1) ↦ H) hk hg hb
      (fun _ ↦ hb) (fun _ ↦ hpos) hne E F H.isSymmetric_total).trans_eq (mul_assoc ..)
  have hlow (q : ℕ) : ‖L * defectCoeff P A q * L‖ ≤ rate q * F := by
    refine norm_le_of_form_le _ ?_ (mul_nonneg (hr q) hF) ?_
    · change star _ = _
      simp [star_mul, hL.isSelfAdjoint.star_eq, (isSelfAdjoint_defectCoeff P A
        (star_groupGenerator K) q).star_eq, mul_assoc]
    intro x
    let y := L x
    let f := (innerSL ℂ y).toLinearMap.comp (LinearMap.applyₗ (R := ℂ) (M₂ := S.state) y)
    change ‖inner ℂ x (L (defectCoeff P A q (L x)))‖ ≤ _
    rw [← ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr hL.isSelfAdjoint) x]
    apply (norm_observed_coeff P A f q).trans
    rw [mul_assoc]
    apply hc q f (by positivity)
    apply sum_norm_inner_nestedBracket_le (fun _ : Fin (q + 1) ↦ H) y hg.le (fun _ ↦ hpos)
      (fun _ ↦ hb)
    exact fun _ ↦ re_inner_projected_le hL hF
      (Operator.energyProjection_mul_le H.isSymmetric_total F) x
  apply (norm_step_mul_energyProjection_le P A (star_groupGenerator K) H.total H.isSymmetric_total
    hEF hp hm ho t).trans
  apply add_le_add (add_le_add hi _) _
  · exact sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hleak q) (by positivity)
  · exact sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hlow q) (by positivity)

/-- Fixed group count. The stage count times the number of groups controls the
geometric series, while the cutoff and remainder budget are explicit. -/
theorem lowEnergyStepError_le_fixedGroups {k p : ℕ} {g E δ t : ℝ} (hk : 0 < k)
    (hg : 0 < g) (hN : 0 < N) (hb : (pooled K).Bounded k g)
    (hpos : ∀ i, ((pooled K).term i).IsPositive) (hne : ∀ i, ((pooled K).support i).Nonempty)
    (hΥ : 1 ≤ Υ) (hc : P.CoeffAbsLeOne) (hp : 1 ≤ p) (ho : P.IsOrderOf p (groupGenerator K))
    (hE : 0 ≤ E) (hδ : 0 < δ) (ht : 2 * (Υ * Γ : ℝ) * k * g * |t| ≤ Real.exp (-1)) :
    let b : ℝ := Υ * Γ
    let F := fixedGroupCutoff E k g N δ
    lowEnergyStepError P K E t ≤
      2 * b / ((p + 1) * (1 - Real.exp (-1))) * (2 * b * k * g * |t|) ^ p * F * |t| + δ := by
  intro b F
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hEF := le_fixedGroupCutoff (E := E) hk' hg.le hN'.le hδ
  have hm : p ≤ lowEnergyTruncation p k N δ := (Nat.le_succ p).trans (le_max_left ..)
  apply (lowEnergyStepError_le_truncation P K hk hg hb hpos hne (fun q ↦ by positivity)
    (countsWords_fixed P K hg.le hc hΥ) hp hm ho hEF (hE.trans hEF) t).trans
  exact lowEnergyTaylorBound_fixed (by positivity) hk' hg (abs_nonneg t) hN' hE hδ ht

private theorem countsWords_general {k : ℕ} {g : ℝ} (hc : P.CoeffAbsLeOne) (hΥ : 1 ≤ Υ) :
    CountsWords P K k g (fun q ↦ 2 * Υ * (2 * Υ * k * g) ^ q * q.factorial) := by
  intro q V _ _ f M _ hw
  apply (defectWordMass_le_sum_words P hc hΥ (f.restrictScalars ℝ) (groupGenerator K) q).trans
  apply (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq
  rw [pow_succ]
  simp only [mul_pow]
  ring

/-- Single-step low-energy bound uniform in the number of groups. Only the stage
multiplicity, locality and pooled site strength enter the step restriction and bound. -/
theorem lowEnergyStepError_le_generalGroups {k p : ℕ} {g E δ t : ℝ} (hk : 0 < k)
    (hg : 0 < g) (hN : 0 < N) (hb : (pooled K).Bounded k g)
    (hpos : ∀ i, ((pooled K).term i).IsPositive) (hne : ∀ i, ((pooled K).support i).Nonempty)
    (hΥ : 1 ≤ Υ) (hc : P.CoeffAbsLeOne) (hp : 1 ≤ p) (ho : P.IsOrderOf p (groupGenerator K))
    (hE : 0 ≤ E) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ht : 2 * (Υ : ℝ) * lowEnergyTruncation p k N δ * k * g * |t| ≤ 1 / 2) :
    let m := lowEnergyTruncation p k N δ
    let F := generalGroupCutoff E k g N δ
    lowEnergyStepError P K E t ≤ 4 * (Υ : ℝ) / (p + 1) * (2 * Υ * m * k * g * |t|) ^ p *
      F * |t| + δ := by
  intro m F
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hEF := le_generalGroupCutoff (E := E) (by positivity : 0 ≤ (k : ℝ)) hg.le hN' hδ hδ'
  have hm : p ≤ m := (Nat.le_succ p).trans (le_max_left ..)
  apply (lowEnergyStepError_le_truncation P K hk hg hb hpos hne (fun q ↦ by positivity)
    (countsWords_general P K hc hΥ) hp hm ho hEF (hE.trans hEF) t).trans
  exact lowEnergyTaylorBound_general hp (Nat.cast_nonneg Υ) hk' hg (abs_nonneg t) hN' hE hδ hδ' ht

end Qudit
