/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Local.Interaction

/-!
# Locality and site strength of a commutator

Multiplication by the imaginary unit makes a bracket of Hermitian interactions
Hermitian again, without changing its norm or its support.
-/

@[expose] public noncomputable section

namespace TrotterError.Interaction

open Finset
attribute [local instance] LieRing.ofAssociativeRing
variable {N : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
variable [StarRing A] [StarModule ℂ A] {D : LocalAlgebras N A}

/-- The pair-indexed local decomposition of `i[P,Q]`. -/
def bracket (P Q : Interaction D) : Interaction D where
  Label := P.Label × Q.Label
  support ij := P.support ij.1 ∪ Q.support ij.2
  term ij := Complex.I • ⁅P.term ij.1, Q.term ij.2⁆
  supported ij := by
    let B := D.onSites (P.support ij.1 ∪ Q.support ij.2)
    have hx : P.term ij.1 ∈ B := D.mono subset_union_left (P.supported _)
    have hy : Q.term ij.2 ∈ B := D.mono subset_union_right (Q.supported _)
    exact B.smul_mem (B.sub_mem (B.mul_mem hx hy) (B.mul_mem hy hx)) _
  hermitian ij := by
    simp [Ring.lie_def, star_smul, P.hermitian, Q.hermitian, neg_smul, ← smul_neg]

/-- Summing the pair decomposition recovers the full commutator with its phase. -/
theorem total_bracket (P Q : Interaction D) :
    (P.bracket Q).total = Complex.I • ⁅P.total, Q.total⁆ := by
  change ∑ ij : P.Label × Q.Label, Complex.I • ⁅P.term ij.1, Q.term ij.2⁆ = _
  rw [Fintype.sum_prod_type, total, total, sum_lie]
  simp only [lie_sum, smul_sum]

omit [StarModule ℂ A] in
/-- Local terms with disjoint supports have zero Lie bracket. -/
theorem lie_term_eq_zero_of_disjoint (P Q : Interaction D) {i : P.Label} {j : Q.Label}
    (h : Disjoint (P.support i) (Q.support j)) : ⁅P.term i, Q.term j⁆ = 0 := by
  rw [Ring.lie_def, (D.commute h (P.supported i) (Q.supported j)).eq, sub_self]

omit [StarModule ℂ A] in
private theorem norm_lie_term_le (P Q : Interaction D) (i : P.Label) (j : Q.Label) :
    ‖⁅P.term i, Q.term j⁆‖ ≤ if Disjoint (P.support i) (Q.support j) then 0
      else 2 * ‖P.term i‖ * ‖Q.term j‖ := by
  split
  · rename_i h
    rw [P.lie_term_eq_zero_of_disjoint Q h, norm_zero]
  · exact norm_commutator_le ..

omit [StarModule ℂ A] in
private theorem row_le (P Q : Interaction D) (i : P.Label) {k : ℕ} {g : ℝ}
    (hs : (P.support i).card ≤ k) (hg : 0 ≤ g) (hq : ∀ a, Q.strength a ≤ g) :
    ∑ j, ‖⁅P.term i, Q.term j⁆‖ ≤ 2 * ‖P.term i‖ * (k * g) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left ((Q.overlap_le (P.support i) hq).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hg)) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun j _ => by simpa only [mul_ite, mul_zero] using norm_lie_term_le P Q i j

/-- Intersecting supports give locality `k+l` and site strength `2(k+l)gh`. -/
theorem bounded_bracket (P Q : Interaction D) {k l : ℕ} {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hp : P.Bounded k g) (hq : Q.Bounded l h) :
    (P.bracket Q).Bounded (k + l) (2 * (k + l : ℝ) * g * h) := by
  classical
  refine ⟨fun ij ↦ (card_union_le _ _).trans (Nat.add_le_add (hp.1 _) (hq.1 _)), fun a ↦ ?_⟩
  change ∑ ij : P.Label × Q.Label, (if a ∈ P.support ij.1 ∪ Q.support ij.2 then
    ‖Complex.I • ⁅P.term ij.1, Q.term ij.2⁆‖ else 0) ≤ _
  rw [Fintype.sum_prod_type]
  simp only [norm_smul, Complex.norm_I, one_mul]
  calc
    _ ≤ 2 * ∑ i, ∑ j, (if a ∈ P.support i ∪ Q.support j then
        if Disjoint (P.support i) (Q.support j) then 0 else ‖P.term i‖ * ‖Q.term j‖ else 0) := by
      simp only [mul_sum, mul_ite, mul_zero, ← mul_assoc]
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
        split
        · exact norm_lie_term_le P Q i j
        · rfl
    _ ≤ _ := by
      have h := sum_overlap_mul_incident_le P.support Q.support (fun i => ‖P.term i‖)
        (fun j => ‖Q.term j‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        hp.1 hq.1 hg hh hp.2 hq.2 a
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)

omit [StarModule ℂ A] in
/-- A pair of disjoint contraction layers contributes at most `2 k N` to the pair sum. -/
theorem norm_lie_total_le (P Q : Interaction D) {k : ℕ} (hk : ∀ i, (P.support i).card ≤ k)
    (hn : ∀ i, ‖P.term i‖ ≤ 1) (hcard : Fintype.card P.Label ≤ N)
    (hq : ∀ a, Q.strength a ≤ 1) : ‖⁅P.total, Q.total⁆‖ ≤ 2 * k * N := by
  rw [total, total, sum_lie]
  simp only [lie_sum]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _i : P.Label, 2 * (k : ℝ) := by
      apply sum_le_sum
      intro i _
      apply (norm_sum_le ..).trans
      apply (row_le P Q i (hk i) zero_le_one hq).trans
      rw [mul_one]
      calc
        _ ≤ 2 * 1 * (k : ℝ) := by gcongr; exact hn i
        _ = _ := by ring
    _ ≤ _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; rw [mul_comm]; gcongr

omit [StarModule ℂ A] in
/-- Counting unordered layer pairs yields a bound linear in the site count. -/
theorem pairCommutatorNormSum_le_of_layers {m k : ℕ} (P : Fin m → Interaction D)
    (hk : ∀ i j, ((P i).support j).card ≤ k) (hn : ∀ i j, ‖(P i).term j‖ ≤ 1)
    (hne : ∀ i j, ((P i).support j).Nonempty)
    (hd : ∀ i, Pairwise fun j l ↦ Disjoint ((P i).support j) ((P i).support l)) :
    pairCommutatorNormSum (fun i ↦ (P i).total) ≤ 2 * k * (m.choose 2 : ℝ) * N := by
  classical
  let pairs := univ.filter (fun ij : Fin m × Fin m ↦ ij.1 < ij.2)
  have he : pairCommutatorNormSum (fun i ↦ (P i).total) =
      ∑ ij ∈ pairs, ‖⁅(P ij.2).total, (P ij.1).total⁆‖ := by
    simp only [pairCommutatorNormSum, pairs, sum_filter, Fintype.sum_prod_type]
  rw [he]
  calc
    _ ≤ ∑ _ij ∈ pairs, 2 * (k : ℝ) * N := sum_le_sum fun ij _ ↦
      (P ij.2).norm_lie_total_le (P ij.1) (hk _) (hn _) ((P _).card_le_sites (hne _) (hd _))
        ((P _).strength_le_one (hd _) (hn _))
    _ = _ := by
      simp only [sum_const, pairs, Fintype.card_product_filter_lt, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Local interaction decomposition for a nested bracket, with a factor of `I` per bracket. -/
def nestedBracket {q : ℕ} (P : Fin (q + 1) → Interaction D) : Interaction D :=
  match q with
  | 0 => P 0
  | q + 1 => (P (Fin.last (q + 1))).bracket (nestedBracket (fun i ↦ P i.castSucc))
termination_by structural q

/-- Each layer adds at most the support size of its selected term. -/
theorem card_support_nestedBracket_le {q k : ℕ} (P : Fin (q + 1) → Interaction D)
    (hc : ∀ j i, ((P j).support i).card ≤ k) (i : (nestedBracket P).Label) :
    ((nestedBracket P).support i).card ≤ (q + 1) * k := by
  induction q with
  | zero => simpa [nestedBracket] using hc 0 i
  | succ q ih =>
    obtain ⟨j, l⟩ := i
    exact (Finset.card_union_le ..).trans ((Nat.add_le_add (hc _ j)
      (ih (fun t ↦ P t.castSucc) (fun t ↦ hc t.castSucc) l)).trans_eq (by ring))

/-- The Hermitian interaction realizes the usual nested commutator up to its phase. -/
theorem total_nestedBracket {q : ℕ} (P : Fin (q + 1) → Interaction D) :
    (nestedBracket P).total = Complex.I ^ q • nestedComm (fun i ↦ (P i).total) := by
  induction q with
  | zero => simp [nestedBracket, nestedComm]
  | succ q ih =>
    rw [nestedBracket, total_bracket, ih, nestedComm, lie_smul, smul_smul, pow_succ']
    rfl

/-- Each local term in a nested bracket is indexed by one label from each interaction. -/
def nestedLabelEquiv {q : ℕ} (P : Fin (q + 1) → Interaction D) :
    (∀ i, (P i).Label) ≃ (nestedBracket P).Label :=
  match q with
  | 0 => Equiv.piUnique (α := Fin 1) (fun i ↦ (P i).Label)
  | q + 1 => (Fin.snocEquiv (fun i ↦ (P i).Label)).symm.trans
      ((Equiv.refl _).prodCongr (nestedLabelEquiv (fun i : Fin (q + 1) ↦ P i.castSucc)))
termination_by structural q

/-- The selected local term is the nested commutator on the label tuple, up to phase. -/
theorem nestedBracket_term {q : ℕ} (P : Fin (q + 1) → Interaction D) (a : ∀ i, (P i).Label) :
    (nestedBracket P).term (nestedLabelEquiv P a) =
      Complex.I ^ q • nestedComm (fun i ↦ (P i).term (a i)) := by
  induction q with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ q ih =>
    let j := Fin.last (q + 1)
    change Complex.I • ⁅(P j).term (a j),
      (nestedBracket _).term (nestedLabelEquiv _ (fun i ↦ a i.castSucc))⁆ = _
    rw [ih, nestedComm, lie_smul, smul_smul, pow_succ']
    rfl

end TrotterError.Interaction
