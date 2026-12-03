/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.FullEvolution
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Commutator.Growth
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Size of the modified sweep generator on a complex disk

For degrees below twice the truncation order both smallness regimes give a factor
of at most four times the order per additional physical letter. The innermost
three letters retain the sharper pair-commutator and growth factors.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP Finset
attribute [local instance] LieRing.ofAssociativeRing

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {m : ℕ}

private theorem norm_word_le (H : Fin m → A) {q : ℕ} (hsmall : commutatorGrowth H ≤ 1 ∨
    generatorNormSum H ≤ q) (w : CommutatorWord (Fin m)) (h₃ : 3 ≤ w.degree)
    (hq : w.degree ≤ 2 * q) :
    ‖w.eval H‖ ≤ 4 * pairCommutatorNormSum H * commutatorGrowth H *
      (4 * (q : ℝ)) ^ (w.degree - 3) := by
  have hK := isCommutatorGrowthBound_commutatorGrowth H
  induction w using CommutatorWord.snoc_induction with
  | single i => simp [CommutatorWord.degree] at h₃
  | step w i ih =>
    rw [CommutatorWord.degree_snoc] at h₃ hq ⊢
    by_cases hw : 3 ≤ w.degree
    · have hp : ‖(w.snoc i).eval H‖ ≤ (4 * q) * ‖w.eval H‖ := by
        rw [CommutatorWord.eval_snoc]
        rcases hsmall with h | h
        · apply (hK.norm_lie_generator_le i w.degree_pos
            (w.eval_mem_commutatorFiltration H le_rfl)).trans
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          have hd : (w.degree : ℝ) ≤ 2 * q := by exact_mod_cast (by lia : w.degree ≤ 2 * q)
          nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg w.degree)]
        · apply (norm_commutator_le _ _).trans
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          linarith [(norm_le_maxGeneratorNorm H i).trans (maxGeneratorNorm_le_generatorNormSum H),
            Nat.cast_nonneg (α := ℝ) q]
      apply hp.trans
      apply (mul_le_mul_of_nonneg_left (ih hw (by lia)) (by positivity : 0 ≤ 4 * (q : ℝ))).trans_eq
      rw [show w.degree + 1 - 3 = (w.degree - 3) + 1 by lia, pow_succ]
      ring
    · have hd : (w.snoc i).degree = 3 := by rw [CommutatorWord.degree_snoc]; lia
      have hh := hK.norm_eval_le_of_two_le (w.snoc i) (by lia)
      rw [hd] at hh
      rw [show w.degree + 1 = 3 by lia]
      norm_num [Nat.factorial] at hh ⊢
      linarith only [hh]

variable [NormedAlgebra ℚ A]

/-- A nonempty right-nested list, in the innermost-first order used by growth estimates. -/
def CommutatorWord.ofRightList {ι : Type*} (i : ι) : List ι → CommutatorWord ι
  | [] => ⟨i, []⟩
  | j :: l => (ofRightList j l).snoc i

/-- Conversion preserves the number of physical generators. -/
theorem CommutatorWord.degree_ofRightList {ι : Type*} (i : ι) (l : List ι) :
    (ofRightList i l).degree = (i :: l).length := by
  induction l generalizing i with
  | nil => rfl
  | cons j l ih => simp [ofRightList, ih]

omit [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] in
/-- Conversion evaluates to the original right-nested bracket. -/
theorem CommutatorWord.eval_ofRightList (H : Fin m → A) (i : Fin m) (l : List (Fin m)) :
    (ofRightList i l).eval H = rightBracket H (i :: l) := by
  induction l generalizing i with
  | nil => rfl
  | cons j l ih => rw [ofRightList, eval_snoc, ih]; rfl

variable [CompleteSpace A]

/-- Summing the physical coefficients against any degree majorant incurs one factor
of order `q` per degree above three, including all clock derivatives. -/
theorem sum_sweepWordCoefficient_mul_le {q n : ℕ} (h₃ : 3 ≤ n) (hn : n ≤ 2 * q)
    (b : List (Fin m) → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ w ∈ sweepPhysicalWords m n, b w ≤ a * (4 * (q : ℝ)) ^ (w.length - 3))
    (s : ℝ) {u : ℂ} (hu : ‖u - s‖ ≤ 1 / 8) :
    ∑ w ∈ sweepPhysicalWords m n, ‖sweepWordCoefficient m n w u‖ * b w ≤
      (2 * sweepCoefficientBase m) ^ n * (4 * (q : ℝ)) ^ (n - 3) * a * sweepWeight s := by
  classical
  let S := sweepPhysicalWords m n
  let T := Icc 3 n
  let f (w : List (Fin m)) := ‖sweepWordCoefficient m n w u‖ * b w
  have hlen : ∀ w ∈ S, w.length ∈ T := fun _ h ↦ mem_Icc.mpr (length_mem_sweepPhysicalWords h)
  change ∑ w ∈ S, f w ≤ _
  rw [← sum_fiberwise_of_maps_to hlen]
  let D := 4 * (q : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hc := (sweepCoefficientBase_pos m).le
  have hrow (d : ℕ) (hd : d ∈ T) : ∑ w ∈ S.filter (fun w ↦ w.length = d), f w ≤
      sweepCoefficientBase m ^ n * D ^ (n - 3) * a * sweepWeight s := by
    obtain ⟨hd₃, hdn⟩ := mem_Icc.mp hd
    let V := S.filter (fun w ↦ w.length = d)
    calc
      _ ≤ ∑ w ∈ V, clockDiskSup (sweepWordCoefficient m n w) s * (a * D ^ (d - 3)) := by
        apply sum_le_sum
        intro w hw
        obtain ⟨hS, hw'⟩ := mem_filter.mp hw
        have hword := hb w hS
        rw [hw'] at hword
        have hsup := norm_le_clockDiskSup
          (differentiable_sweepWordCoefficient m n w).continuous s hu
        exact (mul_le_mul_of_nonneg_left hword (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hsup (mul_nonneg ha (pow_nonneg hD _)))
      _ ≤ (sweepCoefficientBase m ^ n * (n - d).factorial * sweepWeight s) * (a * D ^ (d - 3)) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_clockDiskSup_sweepWordCoefficient_le m n d hd₃
          (by lia) s) (mul_nonneg ha (pow_nonneg hD _))
      _ ≤ (sweepCoefficientBase m ^ n * D ^ (n - d) * sweepWeight s) * (a * D ^ (d - 3)) := by
        have hh : ((n - d).factorial : ℝ) ≤ D ^ (n - d) := by
          apply (Nat.cast_le.mpr (Nat.factorial_le_pow (n - d)) : ((n - d).factorial : ℝ) ≤ _).trans
          rw [Nat.cast_pow]
          apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ _
          dsimp [D]
          exact_mod_cast (by lia : n - d ≤ 4 * q)
        gcongr
        exact (Real.exp_pos _).le
      _ = _ := by
        rw [show n - 3 = (n - d) + (d - 3) by lia, pow_add]
        ring
  apply (sum_le_sum hrow).trans
  rw [sum_const, nsmul_eq_mul, mul_pow (2 : ℝ) (sweepCoefficientBase m)]
  have hcard : (T.card : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (show T.card ≤ 2 ^ n by
      rw [Nat.card_Icc]
      exact (by have := Nat.lt_two_pow_self (n := n); lia))
  have hμ : 0 ≤ sweepWeight s := (Real.exp_pos _).le
  calc
    _ ≤ 2 ^ n * (sweepCoefficientBase m ^ n * D ^ (n - 3) * a * sweepWeight s) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by dsimp only [D]; ring

/-- At every retained order, the factorial coefficient bound and the physical-word
growth bound together cost at most one factor of order `q` per degree above three. -/
theorem norm_sweepCorrection_le_of_small (H : Fin m → A) {q n : ℕ} (h₃ : 3 ≤ n)
    (hn : n ≤ 2 * q) (hsmall : commutatorGrowth H ≤ 1 ∨ generatorNormSum H ≤ q)
    (s : ℝ) {u : ℂ} (hu : ‖u - s‖ ≤ 1 / 8) :
    ‖(sweepCorrection (List.ofFn H) n).val u‖ ≤
      (2 * sweepCoefficientBase m) ^ n * (4 * (q : ℝ)) ^ (n - 3) *
        (4 * pairCommutatorNormSum H * commutatorGrowth H) * sweepWeight s := by
  rw [← sum_sweepWordCoefficient H n (by lia)]
  apply (norm_sum_le _ _).trans
  simp only [norm_smul]
  apply sum_sweepWordCoefficient_mul_le h₃ hn _ (by
    positivity [pairCommutatorNormSum_nonneg H, commutatorGrowth_nonneg H]) _ s hu
  intro w hw
  obtain ⟨hd, hdn⟩ := length_mem_sweepPhysicalWords hw
  cases w with
  | nil => simp at hd
  | cons i l =>
    simpa only [CommutatorWord.eval_ofRightList, CommutatorWord.degree_ofRightList] using
      norm_word_le H hsmall (CommutatorWord.ofRightList i l)
        (by rwa [CommutatorWord.degree_ofRightList])
        (by rw [CommutatorWord.degree_ofRightList]; lia)

/-- On radii with `4q (2 C_m) r ≤ 1/2` the full endpoint correction is quadratic
in the auxiliary step. Its prefactor is uniform in the truncation order. -/
theorem norm_sweepComparisonGenerator_sub_le (H : Fin m → A) (q : ℕ)
    (hsmall : commutatorGrowth H ≤ 1 ∨ generatorNormSum H ≤ q)
    {r : ℝ} (hr : 0 ≤ r) (hrq : (2 * sweepCoefficientBase m) * (4 * q) * r ≤ 1 / 2)
    (s : ℝ) {u δ : ℂ} (hu : ‖u - s‖ ≤ 1 / 8) (hδ : ‖δ‖ ≤ r) :
    ‖sweepComparisonGenerator (List.ofFn H) q u δ - sweepDensity u • (List.ofFn H).sum‖ ≤
      2 * (2 * sweepCoefficientBase m) ^ 3 * (4 * pairCommutatorNormSum H * commutatorGrowth H) *
        r ^ 2 * sweepWeight s := by
  let C := 2 * sweepCoefficientBase m
  let a := 4 * pairCommutatorNormSum H * commutatorGrowth H
  let b := C ^ 3 * a * r ^ 2 * sweepWeight s
  have hc : 0 ≤ C := by dsimp [C]; positivity [sweepCoefficientBase_pos m]
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity [pairCommutatorNormSum_nonneg H, commutatorGrowth_nonneg H]
  have hμ : 0 ≤ sweepWeight s := (Real.exp_pos _).le
  have hb : 0 ≤ b := by dsimp [b]; positivity
  simp only [sweepComparisonGenerator, add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ range (q - 1), b * (1 / 2 : ℝ) ^ j := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      rw [norm_smul, norm_pow]
      calc
        _ ≤ r ^ (2 * j + 2) * (C ^ (2 * j + 3) * (4 * q) ^ (2 * j) * a * sweepWeight s) := by
          apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hδ _) _ (norm_nonneg _) (by positivity)
          simpa only [Nat.add_sub_cancel] using norm_sweepCorrection_le_of_small H
            (n := 2 * j + 3) (by lia) (by lia) hsmall s hu
        _ = b * (C * (4 * q) * r) ^ (2 * j) := by simp only [b, pow_add, mul_pow]; ring
        _ ≤ b * (1 / 2 : ℝ) ^ j := by
          gcongr
          apply (pow_le_pow_left₀ (by positivity : 0 ≤ C * (4 * q) * r) hrq _).trans
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia)
    _ ≤ b * 2 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hb
    _ = _ := by dsimp [b, C, a]; ring

end TrotterError
