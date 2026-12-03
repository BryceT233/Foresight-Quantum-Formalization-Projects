/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.GrowthWeight
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.ComplexCell

/-!
# Transport of the differentiated sweep correction

The leading physical generators and the collected corrections form one finite
word expansion along the segment. Its action budget controls the conjugation
of each insertion by the actual comparison propagator.
-/

@[expose] public noncomputable section

namespace TrotterError

open Finset FQFP MeasureTheory Set NormedSpace

private abbrev CorrectionIndex (m q : ℕ) :=
  (j : Fin (q - 1)) × ↥(sweepPhysicalWords m (2 * j.val + 3))

private def retainedWord {m n : ℕ} (w : ↥(sweepPhysicalWords m n)) : CommutatorWord (Fin m) :=
  match h : w.val with
  | [] => False.elim (by have := (length_mem_sweepPhysicalWords w.property).1; simp [h] at this)
  | i :: l => CommutatorWord.ofRightList i l

private theorem retainedWord_degree {m n : ℕ} (w : ↥(sweepPhysicalWords m n)) :
    (retainedWord w).degree = w.val.length := by
  unfold retainedWord
  split
  · contradiction
  · simp [CommutatorWord.degree_ofRightList, *]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
variable {m q : ℕ}

omit [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A] in
private theorem retainedWord_eval (H : Fin m → A) {n : ℕ} (w : ↥(sweepPhysicalWords m n)) :
    (retainedWord w).eval H = rightBracket H w.val := by
  unfold retainedWord
  split
  · contradiction
  · simp [CommutatorWord.eval_ofRightList, *]

private def wordAt (i : CorrectionIndex m q) := retainedWord i.2

private def coeffAt (i : CorrectionIndex m q) (u z : ℂ) :=
  z ^ (2 * i.1.val + 2) * sweepWordCoefficient m (2 * i.1.val + 3) i.2 u

private theorem sum_coeffAt (H : Fin m → A) (q : ℕ) (u z : ℂ) (a : ℕ → ℂ) :
    ∑ i : CorrectionIndex m q, (a i.1.val * coeffAt i u z) • (wordAt i).eval H =
      ∑ j ∈ range (q - 1), (a j * z ^ (2 * j + 2)) • (sweepCorrection (List.ofFn H)
        (2 * j + 3)).val u := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp only [wordAt, retainedWord_eval, coeffAt, ← mul_assoc, mul_smul]
  rw [← smul_sum, ← smul_sum, ← sum_sweepWordCoefficient H _ (by lia)]
  rw [(sweepPhysicalWords m (2 * j.val + 3)).sum_coe_sort
    (fun w ↦ sweepWordCoefficient m (2 * j.val + 3) w u • rightBracket H w)]

private theorem weighted_coeffAt_le (m q : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hqr : (2 * sweepCoefficientBase m) * (4 * q) * r ≤ 1 / 4)
    {K c : ℝ} (hK : 0 ≤ K) (hc : 2 * Real.exp c * K ≤ 1) (s : ℝ) {u z : ℂ}
    (hu : ‖u - s‖ ≤ 1 / 8) (hz : ‖z‖ ≤ r) (a : ℕ → ℂ) (ha : ∀ j, ‖a j‖ ≤ 2 * j + 2) :
    commutatorExpansionWeight (wordAt (m := m) (q := q)) (fun i ↦ a i.1.val * coeffAt i u z)
      K c ≤ 4 * (2 * sweepCoefficientBase m) ^ 3 * (6 * (2 * Real.exp c * K) ^ 3) *
        r ^ 2 * sweepWeight s := by
  apply le_trans _ (sum_sweepCorrection_growthWeight_le m q hr hqr hK hc s hu)
  rw [commutatorExpansionWeight, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  apply sum_le_sum
  intro j _
  rw [mul_sum]
  simp only [wordAt, CommutatorWord.growthWeight, retainedWord_degree, coeffAt, norm_mul,
    norm_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  conv_rhs => rw [← sum_coe_sort]
  apply sum_le_sum
  intro v _
  let w := v.val
  calc
    _ = (‖a j.val‖ * ‖z‖ ^ (2 * j.val + 2)) *
        (‖sweepWordCoefficient m (2 * j.val + 3) w u‖ *
          (Real.exp (c * w.length) * w.length.factorial * (2 * K) ^ w.length)) := by ring
    _ ≤ _ := by gcongr; exact ha _

/-- The dressed correction and its logarithmic step derivative have a common countable
word expansion. The exact conjugating time is allowed to vary across the sweep.
Both estimates use only the integrated cubic weight, independently of the size of the
pair commutator sum. The multiplier `a = 1` selects the correction and
`a j = 2*j+2` selects its logarithmic step derivative. -/
theorem exists_dressed_sweepCorrection_expansion (m q : ℕ) :
    ∃ (ι : Type) (_ : Countable ι) (w : ι → CommutatorWord (Fin m))
      (γ : (ℕ → ℂ) → ℂ → ℂ → ℂ → ι → ℂ),
      (∀ i, 3 ≤ (w i).degree) ∧ (∀ a i, Continuous fun p : ℂ × ℂ × ℂ ↦ γ a p.1 p.2.1 p.2.2 i) ∧
      (∀ (X : Fin m → A) a v u z, HasSum (fun i ↦ γ a v u z i • (w i).eval X)
        (exp (v • ∑ i, X i) * (∑ j ∈ range (q - 1), (a j * z ^ (2 * j + 2)) •
          (sweepCorrection (List.ofFn X) (2 * j + 3)).val u) * exp (-(v • ∑ i, X i)))) ∧
      ∀ {K r : ℝ}, 0 ≤ K → 2 * Real.exp 4 * K ≤ 1 → 0 ≤ r →
        (2 * sweepCoefficientBase m) * (4 * q) * r ≤ 1 / 4 →
        ∀ (a : ℕ → ℂ), (∀ j, ‖a j‖ ≤ 2 * j + 2) → ∀ (v : ℂ),
        2 * Real.exp 1 * m * K * ‖v‖ ≤ 1 / 2 → ∀ (s : ℝ) (z : ℂ), ‖z‖ ≤ r →
        ∃ B, HasSum (fun i ↦ ‖γ a v s z i‖ * (w i).growthWeight K 1) B ∧
          B ≤ 8 * (2 * sweepCoefficientBase m) ^ 3 * (6 * (2 * Real.exp 4 * K) ^ 3) *
            r ^ 2 * sweepWeight s := by
  let ι := Σ _ : CorrectionIndex m q, Σ n : ℕ, Fin n → Fin m
  let w (i : ι) := (wordAt i.1).appendActions i.2.1 i.2.2
  let γ (a : ℕ → ℂ) (v u z : ℂ) (i : ι) :=
    conjugationCoefficient v (a i.1.1.val * coeffAt i.1 u z) i.2.1
  refine ⟨ι, inferInstance, w, γ, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [w, CommutatorWord.degree_appendActions, wordAt, retainedWord_degree]
    have := (length_mem_sweepPhysicalWords i.1.2.property).1
    lia
  · intro a i
    dsimp only [γ, conjugationCoefficient, coeffAt]
    apply Continuous.div_const
    exact (continuous_fst.pow _).mul (continuous_const.mul
      ((continuous_snd.snd.pow _).mul ((differentiable_sweepWordCoefficient _ _ _).continuous.comp
        continuous_snd.fst)))
  · intro X a v u z
    apply hasSum_exp_conj_wordExpansion X v wordAt (fun i ↦ a i.1.val * coeffAt i u z)
    · rw [← sum_coeffAt X q u z a]
      exact hasSum_fintype _
    · exact Summable.of_finite
  · intro K r hK hc hr hqr a ha v hv s z hz
    obtain ⟨B, hB, hle⟩ := hasSum_growthWeight_exp_conj_wordExpansion
      (wordAt (m := m) (q := q)) (fun i ↦ a i.1.val * coeffAt i s z) v hK hv Summable.of_finite
    refine ⟨B, hB, hle.trans ?_⟩
    rw [tsum_fintype]
    have hh := weighted_coeffAt_le m q hr hqr hK hc s (u := s) (by simp) hz a ha
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

private abbrev StageIndex (m q : ℕ) := Fin m ⊕ CorrectionIndex m q

private def stageWord : StageIndex m q → CommutatorWord (Fin m) :=
  Sum.elim (fun i ↦ ⟨i, []⟩) wordAt

private def stageCoeff (s z : ℂ) (i : StageIndex m q) (t : ℝ) : ℂ :=
  z * Sum.elim (fun _ ↦ sweepDensity (s + t * z)) (fun v ↦ coeffAt v (s + t * z) z) i

private theorem continuous_stageCoeff (s z : ℂ) (i : StageIndex m q) :
    Continuous (stageCoeff s z i) := by
  have hu : Continuous (fun t : ℝ ↦ s + t * z) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  cases i with
  | inl i => exact continuous_const.mul (differentiable_sweepDensity.continuous.comp hu)
  | inr i => exact continuous_const.mul (continuous_const.mul
      ((differentiable_sweepWordCoefficient _ _ _).continuous.comp hu))

private theorem sum_stageCoeff (H : Fin m → A) (q : ℕ) (s z : ℂ) (t : ℝ) :
    ∑ i : StageIndex m q, stageCoeff s z i t • (stageWord i).eval H =
      segmentGenerator (fun h u ↦ sweepComparisonGenerator (List.ofFn H) q u h) s z t := by
  simp only [stageCoeff, mul_smul, ← smul_sum, Fintype.sum_sum_type, stageWord, Sum.elim_inl,
    Sum.elim_inr, CommutatorWord.eval_singleton, segmentGenerator]
  have h := sum_coeffAt H q (s + t * z) z (fun _ ↦ 1)
  simp only [one_mul] at h
  rw [h, sweepComparisonGenerator, List.sum_ofFn]

private theorem stageWeight_le (m q : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1 / 8)
    (hqr : (2 * sweepCoefficientBase m) * (4 * q) * r ≤ 1 / 4) {K : ℝ} (hK : 0 ≤ K)
    (hc : 2 * Real.exp 1 * K ≤ 1) (s : ℝ) {z : ℂ} (hz : ‖z‖ ≤ r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    commutatorExpansionWeight (stageWord (m := m) (q := q)) (fun i ↦ stageCoeff s z i t) K 1 ≤
      r * (m * (4 * Real.exp (1 / 4)) * (2 * Real.exp 1 * K) +
        4 * (2 * sweepCoefficientBase m) ^ 3 * (6 * (2 * Real.exp 1 * K) ^ 3) * r ^ 2) := by
  let u := (s : ℂ) + t * z
  have hu : ‖u - s‖ ≤ 1 / 8 := by
    simp only [u, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hz.trans hr₁)
  have hμ : sweepWeight s ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.exp_pos s])
  have hg : ‖sweepDensity u‖ ≤ 4 * Real.exp (1 / 4) :=
    (norm_sweepDensity_le s (hu.trans (by norm_num))).trans
      (mul_le_of_le_one_right (by positivity) hμ)
  have hh := weighted_coeffAt_le m q hr hqr hK hc s hu hz (fun _ ↦ 1) (by
    intro j; rw [norm_one]; linarith [Nat.cast_nonneg (α := ℝ) j])
  simp only [one_mul] at hh
  have hsum : ∑ i : Fin m, ‖sweepDensity u‖ * (CommutatorWord.mk i []).growthWeight K 1 =
      m * ‖sweepDensity u‖ * (2 * Real.exp 1 * K) := by
    simp [CommutatorWord.growthWeight, CommutatorWord.degree]; ring
  unfold commutatorExpansionWeight stageCoeff
  simp only [norm_mul, mul_assoc, ← mul_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    stageWord] at hsum ⊢
  rw [hsum]
  apply mul_le_mul hz _ _ hr
  rotate_left
  · apply add_nonneg (by positivity)
    exact sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (by
      unfold CommutatorWord.growthWeight; positivity)
  apply add_le_add
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hg (show 0 ≤ 2 * Real.exp 1 * K by positivity))
      (Nat.cast_nonneg (α := ℝ) m)
  · apply hh.trans
    simpa only [mul_assoc] using mul_le_of_le_one_right
      (show 0 ≤ 4 * (2 * sweepCoefficientBase m) ^ 3 * (6 * (2 * Real.exp 1 * K) ^ 3) * r ^ 2 by
        positivity [sweepCoefficientBase_pos m]) hμ

/-- The step times the step derivative of the generator, at fixed clock. -/
def sweepStepInsertion (H : List A) (q : ℕ) (u z : ℂ) : A :=
  ∑ j ∈ range (q - 1), ((2 * j + 2 : ℕ) * z ^ (2 * j + 2) : ℂ) •
    (sweepCorrection H (2 * j + 3)).val u

/-- The logarithmic step derivative contains only cubic and higher physical words. -/
theorem smul_deriv_sweepComparisonGenerator (H : List A) (q : ℕ) (u z : ℂ) :
    z • deriv (fun v ↦ sweepComparisonGenerator H q u v) z = sweepStepInsertion H q u z := by
  let k (j : ℕ) := 2 * j + 2
  have hd (j : ℕ) : HasDerivAt (fun v : ℂ ↦ v ^ k j • (sweepCorrection H (k j + 1)).val u)
      (((k j : ℂ) * z ^ (k j - 1)) • (sweepCorrection H (k j + 1)).val u) z :=
    (hasDerivAt_pow (k j) z).smul_const _
  have hh := (HasDerivAt.fun_sum (u := range (q - 1)) fun j _ ↦ hd j).const_add
    (sweepDensity u • H.sum)
  change z • deriv (fun v ↦ sweepDensity u • H.sum + ∑ j ∈ range (q - 1),
    v ^ k j • (sweepCorrection H (k j + 1)).val u) z = _
  rw [hh.deriv, smul_sum]
  apply sum_congr rfl
  intro j _
  rw [smul_smul, mul_left_comm, ← pow_succ']
  rfl

/-- Along every remaining part of a cell the transported step insertion retains the
pairwise-commutator and growth factors. The last radius condition bounds the integrated
action of the complete segment generator, including its leading degree-one term. -/
theorem norm_conj_sweepStepInsertion_le (H : Fin m → A) (q : ℕ) {K r : ℝ}
    (hK : IsCommutatorGrowthBound H K) (hK₀ : 0 < K) (hc : 2 * Real.exp 1 * K ≤ 1)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1 / 8)
    (hqr : (2 * sweepCoefficientBase m) * (4 * q) * r ≤ 1 / 4)
    (hL : r * (m * (4 * Real.exp (1 / 4)) * (2 * Real.exp 1 * K) +
      4 * (2 * sweepCoefficientBase m) ^ 3 * (6 * (2 * Real.exp 1 * K) ^ 3) * r ^ 2) ≤ 1 / 2)
    (s : ℝ) {z : ℂ} (hz : ‖z‖ ≤ r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let G := segmentGenerator (fun h u ↦ sweepComparisonGenerator (List.ofFn H) q u h) s z
    ‖timeOrderedExp G t 1 * sweepStepInsertion (List.ofFn H) q (s + t * z) z *
      timeOrderedExp G 1 t‖ ≤
      (4 * (2 * sweepCoefficientBase m) ^ 3 * (2 * Real.exp 1) ^ 3) *
        pairCommutatorNormSum H * K * r ^ 2 * sweepWeight s := by
  let w := stageWord (m := m) (q := q)
  let γ := stageCoeff (m := m) (q := q) s z
  let a (j : ℕ) : ℂ := (2 * j + 2 : ℕ)
  let u := (s : ℂ) + t * z
  let L := ∫ v in t..1, commutatorExpansionWeight w (fun i ↦ γ i v) K 1
  have hγ i : Continuous (γ i) := continuous_stageCoeff _ _ _
  have hℓ : Continuous (fun v ↦ commutatorExpansionWeight w (fun i ↦ γ i v) K 1) :=
    continuous_finsetSum _ fun i _ ↦ (hγ i).norm.mul continuous_const
  have hLt : L ≤ 1 / 2 := by
    calc
      _ ≤ ∫ _ in t..1, (1 / 2 : ℝ) :=
        intervalIntegral.integral_mono_on ht.2 (hℓ.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun v hv ↦
            (stageWeight_le m q hr hr₁ hqr hK.1 hc s hz ⟨ht.1.trans hv.1, hv.2⟩).trans hL
      _ ≤ _ := by simp; linarith [ht.1]
  have hw (i : CorrectionIndex m q) : 3 ≤ (wordAt i).degree := by
    rw [wordAt, retainedWord_degree]
    exact (length_mem_sweepPhysicalWords i.2.property).1
  have hh := norm_timeOrderedExp_conj_cubic_le_of_growthBound H hK hK₀ w γ hγ ht.2
    (show L < 1 by linarith) wordAt (fun i ↦ a i.1.val * coeffAt i u z) hw
  dsimp only at hh ⊢
  simp_rw [show (fun v ↦ ∑ i, γ i v • (w i).eval H) =
      segmentGenerator (fun h p ↦ sweepComparisonGenerator (List.ofFn H) q p h) s z from
    funext (sum_stageCoeff H q s z), sum_coeffAt] at hh
  have hu : ‖u - s‖ ≤ 1 / 8 := by
    simp only [u, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hz.trans hr₁)
  have hW := weighted_coeffAt_le m q hr hqr hK.1 hc s hu hz a (by
    intro j
    change ‖((2 * j + 2 : ℕ) : ℂ)‖ ≤ _
    rw [Complex.norm_natCast]; push_cast; rfl)
  apply hh.trans
  have hd : 0 < 12 * K ^ 2 * (1 - L) := by
    exact mul_pos (by positivity) (by linarith)
  calc
    _ ≤ pairCommutatorNormSum H / (6 * K ^ 2) * _ := mul_le_mul
      (div_le_div_of_nonneg_left (pairCommutatorNormSum_nonneg H) (by positivity)
        (by nlinarith [mul_le_mul_of_nonneg_left hLt (sq_nonneg K)])) hW
      (sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (by
        unfold CommutatorWord.growthWeight; positivity))
      (by positivity [pairCommutatorNormSum_nonneg H])
    _ = _ := by field_simp

end TrotterError
