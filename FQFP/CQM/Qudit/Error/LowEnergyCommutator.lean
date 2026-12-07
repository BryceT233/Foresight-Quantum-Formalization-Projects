/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Local.Bracket
public import FQFP.CQM.Qudit.State.Spectral.EnergyProjection
public import FQFP.CQM.Qudit.State.Spectral.OperatorSqrt
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Low-energy bounds for nested local commutators

For a fixed input vector, propagate both a norm weight and a quadratic-form bound
through the pair-indexed interaction bracket. Disjoint pairs carry zero weight.
This gives the factorial estimate of Mizuta and Kuwahara, supplementary Theorem S1
and Corollary S2 of *Trotterization is substantially efficient for low-energy states*.
-/

@[expose] public noncomputable section

open Finset Qudit
open scoped ComplexOrder
attribute [local instance] LieRing.ofAssociativeRing

namespace TrotterError.Interaction

variable {S : Qudit} {N : ℕ} {D : LocalAlgebras N (Operator S)}

private structure TermEstimate (x : S.state) (A : Operator S) (w e : ℝ) : Prop where
  norm_le : ‖A‖ ≤ w
  form_le : ‖inner ℂ x (A x)‖ ≤ e
  action_sq_le : ‖A x‖ ^ 2 ≤ w * e

private theorem positive_estimate {A : Operator S} (ha : A.IsPositive) (x : S.state) :
    TermEstimate x A ‖A‖ (inner ℂ x (A x)).re := by
  have hform := congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (ha.inner_nonneg_right x))
  refine ⟨le_rfl, hform.symm.le, ?_⟩
  rw [Operator.re_inner_apply_eq_norm_sqrt_sq A ha]
  have h := (LinearMap.toContinuousLinearMap A.sqrt).le_opNorm (A.sqrt x)
  change ‖(A.sqrt * A.sqrt) x‖ ≤ ‖A.sqrt‖ * ‖A.sqrt x‖ at h
  rw [Operator.sqrt_mul_sqrt A ha] at h
  have hn : ‖A.sqrt‖ ^ 2 = ‖A‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, A.sqrt_positive.isSelfAdjoint.star_eq,
      Operator.sqrt_mul_sqrt A ha]
  calc
    _ ≤ (‖A.sqrt‖ * ‖A.sqrt x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h _
    _ = _ := by rw [mul_pow, hn]

private theorem bracket_estimate {x : S.state} {A B : Operator S} {w v e d : ℝ}
    (ha : A.IsSymmetric) (hb : B.IsSymmetric)
    (a : TermEstimate x A w e) (b : TermEstimate x B v d) :
    TermEstimate x (Complex.I • ⁅A, B⁆) (2 * w * v) (w * d + v * e) := by
  have hw := (norm_nonneg _).trans a.norm_le
  have hv := (norm_nonneg _).trans b.norm_le
  have he := (norm_nonneg _).trans a.form_le
  have hd := (norm_nonneg _).trans b.form_le
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_I, one_mul]
    exact (norm_commutator_le A B).trans (by gcongr <;> first | exact a.norm_le | exact b.norm_le)
  · simp only [Ring.lie_def, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      inner_smul_right, norm_mul, Complex.norm_I, one_mul, inner_sub_right, ← ha x, ← hb x]
    calc
      _ ≤ ‖inner ℂ (A x) (B x)‖ + ‖inner ℂ (B x) (A x)‖ := norm_sub_le ..
      _ ≤ 2 * ‖A x‖ * ‖B x‖ := by
        simpa [two_mul, add_mul, mul_comm] using
          add_le_add (norm_inner_le_norm (𝕜 := ℂ) (A x) (B x))
            (norm_inner_le_norm (𝕜 := ℂ) (B x) (A x))
      _ ≤ w * d + v * e := by
        apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
        have h := mul_le_mul a.action_sq_le b.action_sq_le (sq_nonneg _) (mul_nonneg hw he)
        nlinarith [sq_nonneg (w * d - v * e)]
  · simp only [Ring.lie_def, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      norm_smul, Complex.norm_I, one_mul]
    have hAB : ‖A (B x)‖ ≤ w * ‖B x‖ :=
      ((LinearMap.toContinuousLinearMap A).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right a.norm_le (norm_nonneg _))
    have hBA : ‖B (A x)‖ ≤ v * ‖A x‖ :=
      ((LinearMap.toContinuousLinearMap B).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right b.norm_le (norm_nonneg _))
    calc
      _ ≤ (w * ‖B x‖ + v * ‖A x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add hAB hBA)) _
      _ ≤ _ := by
        nlinarith [sq_nonneg (w * ‖B x‖ - v * ‖A x‖),
          mul_le_mul_of_nonneg_left a.action_sq_le (sq_nonneg v),
          mul_le_mul_of_nonneg_left b.action_sq_le (sq_nonneg w)]

/-- The sum of termwise real expectations is the expectation of the total interaction. -/
theorem sum_re_inner_term (P : Interaction D) (x : S.state) :
    ∑ i, (inner ℂ x (P.term i x)).re = (inner ℂ x (P.total x)).re := by
  simp [total, LinearMap.sum_apply, inner_sum, Complex.re_sum]

private structure Estimates (P : Interaction D) (x : S.state) (k : ℕ) (g M W : ℝ) where
  weight : P.Label → ℝ
  energy : P.Label → ℝ
  term : ∀ i, TermEstimate x (P.term i) (weight i) (energy i)
  card : ∀ i, (P.support i).card ≤ k
  site : ∀ a, ∑ i, (if a ∈ P.support i then weight i else 0) ≤ g
  energy_sum : ∑ i, energy i ≤ M
  weight_sum : ∑ i, weight i ≤ W

private theorem Estimates.weight_nonneg {P : Interaction D} {x k g M W}
    (b : Estimates P x k g M W) (i) : 0 ≤ b.weight i := (norm_nonneg _).trans (b.term i).norm_le

private theorem Estimates.energy_nonneg {P : Interaction D} {x k g M W}
    (b : Estimates P x k g M W) (i) : 0 ≤ b.energy i := (norm_nonneg _).trans (b.term i).form_le

private def estimatesOfPositive (P : Interaction D) {x k g M}
    (hp : ∀ i, (P.term i).IsPositive) (hl : P.Bounded k g)
    (hx : (inner ℂ x (P.total x)).re ≤ M) :
    Estimates P x k g M (∑ i, ‖P.term i‖) where
  weight i := ‖P.term i‖
  energy i := (inner ℂ x (P.term i x)).re
  term i := positive_estimate (hp i) x
  card := hl.1
  site := hl.2
  energy_sum := (sum_re_inner_term P x).le.trans hx
  weight_sum := le_rfl

private def Estimates.bracket {P Q : Interaction D} {x k l g h M B W Z}
    (a : Estimates P x k g M W) (b : Estimates Q x l h B Z) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    Estimates (P.bracket Q) x (k + l) (2 * ((k : ℝ) + l) * g * h)
      (l * g * B + k * h * M) (2 * (l * g) * Z) := by
  classical
  let w (i : P.Label) (j : Q.Label) :=
    if Disjoint (P.support i) (Q.support j) then 0 else 2 * a.weight i * b.weight j
  let e (i : P.Label) (j : Q.Label) := if Disjoint (P.support i) (Q.support j) then 0
    else a.weight i * b.energy j + b.weight j * a.energy i
  refine ⟨fun ij ↦ w ij.1 ij.2, fun ij ↦ e ij.1 ij.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨i, j⟩
    change TermEstimate x (Complex.I • ⁅P.term i, Q.term j⁆) (w i j) (e i j)
    by_cases hij : Disjoint (P.support i) (Q.support j)
    · simp only [w, e, hij, ite_true, P.lie_term_eq_zero_of_disjoint Q hij, smul_zero]
      constructor <;> simp
    · simp only [w, e, hij, ite_false]
      exact bracket_estimate ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr (P.hermitian i))
        ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr (Q.hermitian j)) (a.term i) (b.term j)
  · intro ⟨i, j⟩
    exact (card_union_le ..).trans (Nat.add_le_add (a.card i) (b.card j))
  · intro s
    change (∑ ij : P.Label × Q.Label, if s ∈ P.support ij.1 ∪ Q.support ij.2
      then w ij.1 ij.2 else 0) ≤ _
    rw [Fintype.sum_prod_type]
    have h := sum_overlap_mul_incident_le P.support Q.support a.weight b.weight
      a.weight_nonneg b.weight_nonneg a.card b.card hg hh a.site b.site s
    simpa only [w, mul_sum, mul_ite, mul_zero, mul_assoc] using
      mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  · change ∑ ij : P.Label × Q.Label, e ij.1 ij.2 ≤ _
    rw [Fintype.sum_prod_type]
    apply (sum_overlap_charges_le P.support Q.support a.weight a.energy b.weight b.energy e
      a.weight_nonneg a.energy_nonneg b.weight_nonneg b.energy_nonneg a.card b.card hg hh
      a.site b.site (fun _ _ ↦ le_rfl)).trans
    exact add_le_add (mul_le_mul_of_nonneg_left b.energy_sum (by positivity))
      (mul_le_mul_of_nonneg_left a.energy_sum (by positivity))
  · change ∑ ij : P.Label × Q.Label, w ij.1 ij.2 ≤ _
    rw [Fintype.sum_prod_type]
    have hb := sum_overlap_mul_le P.support Q.support a.weight b.weight a.weight_nonneg
      b.weight_nonneg b.card hg a.site
    calc
      _ = 2 * ∑ i, ∑ j, (if Disjoint (P.support i) (Q.support j) then 0
          else a.weight i * b.weight j) := by simp only [w, mul_sum, mul_ite, mul_zero, mul_assoc]
      _ ≤ 2 * (l * g * Z) := by
        apply mul_le_mul_of_nonneg_left (hb.trans _) (by norm_num)
        exact mul_le_mul_of_nonneg_left b.weight_sum (by positivity)
      _ = _ := by ring

private def nestedEstimates {q k : ℕ} {g Δ : ℝ} (P : Fin (q + 1) → Interaction D)
    (x : S.state) (hg : 0 ≤ g) (hp : ∀ j i, ((P j).term i).IsPositive)
    (hl : ∀ j, (P j).Bounded k g) (hx : ∀ j, (inner ℂ x ((P j).total x)).re ≤ Δ) :
    Estimates (nestedBracket P) x ((q + 1) * k) ((q + 1).factorial * (2 * k * g) ^ q * g)
      (q.factorial * (2 * k * g) ^ q * Δ)
      (q.factorial * (2 * k * g) ^ q * ∑ i, ‖(P 0).term i‖) := by
  induction q with
  | zero => simpa [nestedBracket] using estimatesOfPositive (P 0) (hp 0) (hl 0) (hx 0)
  | succ q ih =>
    let j := Fin.last (q + 1)
    have a := estimatesOfPositive (P j) (hp j) (hl j) (hx j)
    have b := ih (fun i ↦ P i.castSucc) (fun i ↦ hp i.castSucc) (fun i ↦ hl i.castSucc)
      (fun i ↦ hx i.castSucc)
    have h := a.bracket b hg (by positivity)
    convert h using 1
    · rfl
    · ring
    all_goals
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ,
        Fin.castSucc_zero]
      ring_nf
    rfl

/-- Sum of absolute local commutator expectations at a fixed vector. The energy hypothesis
bounds each Hamiltonian separately and does not require the vector to be normalized. -/
theorem sum_norm_inner_nestedBracket_le {q k : ℕ} {g Δ : ℝ} (P : Fin (q + 1) → Interaction D)
    (x : S.state) (hg : 0 ≤ g) (hp : ∀ j i, ((P j).term i).IsPositive)
    (hl : ∀ j, (P j).Bounded k g) (hx : ∀ j, (inner ℂ x ((P j).total x)).re ≤ Δ) :
    ∑ i, ‖inner ℂ x ((nestedBracket P).term i x)‖ ≤ q.factorial * (2 * k * g) ^ q * Δ := by
  let b := nestedEstimates P x hg hp hl hx
  exact (sum_le_sum fun i _ ↦ (b.term i).form_le).trans b.energy_sum

/-- Absolute expectations summed over all local label tuples, with the original unphased
commutator in every summand (Mizuta–Kuwahara, Corollary S2). -/
theorem sum_norm_inner_nestedComm_le {q k : ℕ} {g Δ : ℝ} (P : Fin (q + 1) → Interaction D)
    (x : S.state) (hg : 0 ≤ g) (hp : ∀ j i, ((P j).term i).IsPositive)
    (hl : ∀ j, (P j).Bounded k g) (hx : ∀ j, (inner ℂ x ((P j).total x)).re ≤ Δ) :
    ∑ a : ∀ i, (P i).Label, ‖inner ℂ x (nestedComm (fun i ↦ (P i).term (a i)) x)‖ ≤
      q.factorial * (2 * k * g) ^ q * Δ := by
  have h := sum_norm_inner_nestedBracket_le P x hg hp hl hx
  rw [← (nestedLabelEquiv P).sum_comp (fun i ↦ ‖inner ℂ x ((nestedBracket P).term i x)‖)] at h
  simpa only [nestedBracket_term, LinearMap.smul_apply, inner_smul_right, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul] using h

/-- Full-space sum of local commutator norms with nonempty innermost supports. -/
theorem sum_norm_nestedBracket_le {q k : ℕ} {g : ℝ} (P : Fin (q + 1) → Interaction D)
    (hg : 0 ≤ g) (hp : ∀ j i, ((P j).term i).IsPositive) (hl : ∀ j, (P j).Bounded k g)
    (hne : ∀ i, ((P 0).support i).Nonempty) :
    ∑ i, ‖(nestedBracket P).term i‖ ≤ q.factorial * (2 * k * g) ^ q * (N * g) := by
  let b := nestedEstimates P 0 hg hp hl (Δ := 0) (by simp)
  have hw := (sum_le_sum fun i _ ↦ (b.term i).norm_le).trans b.weight_sum
  apply hw.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := (P 0).overlap_le univ (hl 0).2
  have hn i : ¬ Disjoint univ ((P 0).support i) :=
    let ⟨a, ha⟩ := hne i
    not_disjoint_iff.mpr ⟨a, mem_univ _, ha⟩
  simpa only [hn, ite_false, card_univ, Fintype.card_fin] using h

/-- A compressed energy bound controls the energy form on projected vectors. -/
theorem re_inner_projected_le {R H : Operator S} (hR : IsStarProjection R) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hE : R * H * R ≤ Δ • R) (y : S.state) :
    (inner ℂ (R y) (H (R y))).re ≤ Δ * ‖y‖ ^ 2 := by
  have hsym := (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr hR.isSelfAdjoint
  have hpy : ‖R y‖ ≤ ‖y‖ :=
    ((LinearMap.toContinuousLinearMap R).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hR.norm_le)
  have h := (LinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hE)).re_inner_nonneg_right y
  have hid : R (R y) = R y := DFunLike.congr_fun hR.isIdempotentElem.eq y
  have hinner : inner ℂ y (R y) = inner ℂ (R y) (R y) := by rw [hsym, hid]
  have hleft : (inner ℂ y ((Δ • R) y)).re = Δ * ‖R y‖ ^ 2 := by
    rw [LinearMap.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
      hinner, inner_self_eq_norm_sq_to_K]
    change ((Δ : ℂ) * (‖R y‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  change 0 ≤ (inner ℂ y (((Δ • R) - R * H * R) y)).re at h
  rw [LinearMap.sub_apply, inner_sub_right, Complex.sub_re, hleft, mul_apply_eq_comp,
    mul_apply_eq_comp, ← hsym] at h
  exact (sub_nonneg.mp h).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hpy 2) hΔ)

/-- A quadratic-form bound controls the norm of a Hermitian observable. -/
theorem norm_le_of_form_le (B : Operator S) (hself : IsSelfAdjoint B) {M : ℝ} (hM : 0 ≤ M)
    (hform : ∀ x : S.state, ‖inner ℂ x (B x)‖ ≤ M * ‖x‖ ^ 2) : ‖B‖ ≤ M := by
  let T := LinearMap.toContinuousLinearMap B
  change ‖T‖ ≤ _
  rw [T.norm_eq_iSup_rayleighQuotient ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr hself)]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · rw [hx, ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
    exact hM
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    abs_div, abs_sq, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))]
  apply (Complex.abs_re_le_norm _).trans
  change ‖inner ℂ (B x) x‖ ≤ _
  rw [norm_inner_symm]
  exact hform x

/-- Restricted operator norm of the nested commutator of positive local Hamiltonians.
The projection need only bound the compressed energies of the individual Hamiltonians. -/
theorem norm_mul_nestedComm_mul_le {q k : ℕ} {g Δ : ℝ} (P : Fin (q + 1) → Interaction D)
    {R : Operator S} (hR : IsStarProjection R) (hg : 0 ≤ g) (hΔ : 0 ≤ Δ)
    (hp : ∀ j i, ((P j).term i).IsPositive) (hl : ∀ j, (P j).Bounded k g)
    (hE : ∀ j, R * (P j).total * R ≤ Δ • R) :
    ‖R * nestedComm (fun j ↦ (P j).total) * R‖ ≤ q.factorial * (2 * k * g) ^ q * Δ := by
  let B := (nestedBracket P).total
  have hsym : R.IsSymmetric := (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr hR.isSelfAdjoint
  have hform (y : S.state) : ‖inner ℂ y ((R * B * R) y)‖ ≤
      q.factorial * (2 * k * g) ^ q * Δ * ‖y‖ ^ 2 := by
    have he (j) := re_inner_projected_le hR hΔ (hE j) y
    change ‖inner ℂ y (R (B (R y)))‖ ≤ _
    rw [← hsym y]
    calc
      _ ≤ ∑ i, ‖inner ℂ (R y) ((nestedBracket P).term i (R y))‖ := by
        simpa [B, total, LinearMap.sum_apply, inner_sum] using
          (norm_sum_le univ fun i ↦ inner ℂ (R y) ((nestedBracket P).term i (R y)))
      _ ≤ _ := (sum_norm_inner_nestedBracket_le P (R y) hg hp hl he).trans_eq (by ring)
  have hself : IsSelfAdjoint (R * B * R) := by
    change star (R * B * R) = _
    simp [star_mul, hR.isSelfAdjoint.star_eq, B, star_total, mul_assoc]
  have hnorm : ‖R * B * R‖ ≤ q.factorial * (2 * k * g) ^ q * Δ :=
    norm_le_of_form_le _ hself (by positivity) hform
  simpa [B, total_nestedBracket, mul_smul_comm, smul_mul_assoc, norm_smul] using hnorm

/-- Low-energy specialization for interactions dominated by a common Hamiltonian. -/
theorem norm_energyProjection_nestedComm_le {q k : ℕ} {g E : ℝ} (P : Fin (q + 1) → Interaction D)
    {H : Operator S} (hH : H.IsSymmetric) (hg : 0 ≤ g) (hE : 0 ≤ E)
    (hp : ∀ j i, ((P j).term i).IsPositive) (hl : ∀ j, (P j).Bounded k g)
    (hdom : ∀ j, (P j).total ≤ H) :
    ‖Operator.energyProjection H hH E * nestedComm (fun j ↦ (P j).total) *
      Operator.energyProjection H hH E‖ ≤ q.factorial * (2 * k * g) ^ q * E :=
  norm_mul_nestedComm_mul_le P (Operator.isStarProjection_energyProjection hH E) hg hE hp hl
    (fun j ↦ Operator.energyProjection_mul_le_of_le hH (hdom j) E)

end TrotterError.Interaction
