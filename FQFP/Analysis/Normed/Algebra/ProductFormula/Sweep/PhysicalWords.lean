/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Clock.CoefficientCollection
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.PhysicalDegree
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.StageLabels

/-!
# Physical word coefficients of the comparison generator

The table depends only on the arity and order. The keys are words in the
original physical indices; half weights are absorbed into the entire scalar
coefficients before equal words are collected.

Each half weight is contractive. Collecting all occurrences of a word and
taking the disk supremum therefore preserves the factorial bound for each
physical degree. The exponential base is independent of the order and clock.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP ClockBracketTerm Finset

/-- Canonical labelled schedule for `m` original physical generators. -/
def physicalSchedule : (m : ℕ) → List (SweepLetter (Fin m))
  | 0 => []
  | m + 1 => SweepLetter.schedule (-1) 0 (List.ofFn (Fin.succ : Fin m → Fin (m + 1)))

/-- An occurrence in the canonical schedule, independent of generator values. -/
abbrev PhysicalOccurrence (m : ℕ) := {p // p ∈ physicalSchedule m}

/-- Rows of the physical expansion after eliminating the first two degrees. -/
def physicalClockRows : (m n : ℕ) → List (ClockBracketTerm (PhysicalOccurrence m))
  | 0, _ => []
  | m + 1, n => (logRows (fun p ↦ p.val.speed) (physicalSchedule (m + 1)).attach n).filter
    (fun p ↦ 3 ≤ p.word.length)

/-- Original unweighted physical word underlying a clock row. -/
def physicalWord {m : ℕ} (p : ClockBracketTerm (PhysicalOccurrence m)) : List (Fin m) :=
  p.word.map (fun a ↦ a.val.index)

/-- Scalar of one row, including all half weights of the physical letters. -/
def physicalRowScalar {m : ℕ} (p : ClockBracketTerm (PhysicalOccurrence m)) (z : ℂ) : ℂ :=
  ((p.weight * (p.word.map fun a ↦ a.val.scale).prod : ℚ) : ℂ) * p.factor.eval z

/-- Finite word support for the homogeneous correction. -/
def sweepPhysicalWords (m n : ℕ) := clockRowKeys (physicalClockRows m n) physicalWord

/-- Entire scalar coefficient of a physical commutator, collected over all occurrences. -/
def sweepWordCoefficient (m n : ℕ) (w : List (Fin m)) (z : ℂ) : ℂ :=
  collectClockRows (physicalClockRows m n) physicalWord (fun p ↦ physicalRowScalar p z) w

/-- The word coefficients are entire, including at words outside the finite support. -/
theorem differentiable_sweepWordCoefficient (m n : ℕ) (w : List (Fin m)) :
    Differentiable ℂ (sweepWordCoefficient m n w) := by
  let l := physicalClockRows m n
  change Differentiable ℂ (fun z ↦
    collectClockRows l physicalWord (fun p ↦ physicalRowScalar p z) w)
  generalize l = v
  induction v with
  | nil => simp [collectClockRows]
  | cons p t ih =>
    by_cases hw : physicalWord p = w
    · have hrow : Differentiable ℂ (physicalRowScalar p) := p.factor.differentiable_eval.const_mul _
      simpa only [collectClockRows, List.map_cons, List.sum_cons, hw, ite_true, Pi.add_def] using
        hrow.add ih
    · simpa [collectClockRows, hw] using ih

/-- A word absent from the finite table has identically zero coefficient. -/
theorem sweepWordCoefficient_eq_zero_of_notMem {m n : ℕ} {w : List (Fin m)}
    (hw : w ∉ sweepPhysicalWords m n) (z : ℂ) : sweepWordCoefficient m n w z = 0 := by
  unfold sweepWordCoefficient collectClockRows
  apply List.sum_eq_zero
  intro c hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  have h : physicalWord p ≠ w := fun he ↦ hw (he ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hp))
  simp [h]

/-- Every retained key has physical degree between three and the logarithm order. -/
theorem length_mem_sweepPhysicalWords {m n : ℕ} {w : List (Fin m)}
    (hw : w ∈ sweepPhysicalWords m n) :
    3 ≤ w.length ∧ w.length ≤ n := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  cases m with
  | zero => simp [physicalClockRows] at hp
  | succ m =>
    obtain ⟨hr, hd⟩ := List.mem_filter.mp hp
    have hh := logRows_degrees _ _ _ hr
    simp only [physicalWord, List.length_map]
    exact ⟨of_decide_eq_true hd, by lia⟩

private theorem realize_physicalSchedule {A : Type*} [Ring A] [Algebra ℚ A] {m : ℕ}
    (H : Fin (m + 1) → A) :
    (physicalSchedule (m + 1)).attach.map (fun a ↦ (a.val.speed, a.val.scale • H a.val.index)) =
      strangClockStages (-1) (List.ofFn H) := by
  rw [List.attach_map_val (l := physicalSchedule (m + 1))
    (f := fun a : SweepLetter (Fin (m + 1)) ↦ (a.speed, a.scale • H a.index))]
  have he := SweepLetter.map_schedule H (-1) 0 (List.ofFn Fin.succ)
  simpa [physicalSchedule, List.map_ofFn, List.ofFn_succ (f := H), Function.comp_def] using he

/-- Complex-time expansion in collected commutators of the original generators. -/
theorem sum_sweepWordCoefficient {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [NormedAlgebra ℚ A] [CompleteSpace A] {m : ℕ} (H : Fin m → A) (n : ℕ) (hn : 1 < n) (z : ℂ) :
    ∑ w ∈ sweepPhysicalWords m n, sweepWordCoefficient m n w z • rightBracket H w =
      (sweepCorrection (List.ofFn H) n).val z := by
  unfold sweepPhysicalWords sweepWordCoefficient
  rw [sum_collected_smul]
  cases m with
  | zero =>
    simp [physicalClockRows, sweepCorrection, strangClockCorrection, strangClockFields,
      strangClockStages, expListLogCoeff_singleton_of_ne_one _ n (by lia)]
  | succ m =>
    let x (a : PhysicalOccurrence (m + 1)) := a.val.scale • H a.val.index
    have he := sum_highDegree_logRows _ _ x H (realize_physicalSchedule H) n hn
    let get : entireClockAlgebra A →+ A :=
      (Pi.evalAddMonoidHom _ z).comp (entireClockAlgebra A).val.toAddMonoidHom
    change ((physicalClockRows (m + 1) n).map (eval x)).sum = _ at he
    rw [← he, ← show ∀ v : entireClockAlgebra A, get v = v.val z from fun _ ↦ rfl, map_list_sum,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    change physicalRowScalar p z • rightBracket H (physicalWord p) =
      p.weight • (p.factor.eval z • rightBracket x p.word)
    rw [show rightBracket x p.word = _ from SweepLetter.rightBracket_scale _ _ H p.word]
    simp only [physicalRowScalar, physicalWord, Rat.cast_mul, mul_smul]
    rw [Rat.cast_smul_eq_qsmul, smul_comm (p.factor.eval z), Rat.cast_smul_eq_qsmul]

/-! ## Uniform bounds for physical word coefficients -/

/-- An admissible exponential base for all orders at a fixed splitting arity. -/
def sweepCoefficientBase (m : ℕ) : ℝ :=
  (2 ^ max 1 (2 * m - 1) * 4 : ℝ) * (8 * Real.exp 1) * Real.exp 1

/-- Positivity of the arity-dependent constant. -/
theorem sweepCoefficientBase_pos (m : ℕ) : 0 < sweepCoefficientBase m := by
  unfold sweepCoefficientBase
  positivity

private theorem scale_prod_bound {m : ℕ} (w : List (PhysicalOccurrence (m + 1))) :
    |(w.map (fun p ↦ p.val.scale)).prod| ≤ 1 := by
  induction w with
  | nil => simp
  | cons p l ih =>
    have hp := (SweepLetter.bounds_schedule (-1) 0 (List.ofFn Fin.succ) p.property).2
    simpa [abs_mul] using mul_le_mul hp ih (abs_nonneg _) zero_le_one

private theorem norm_physicalRowScalar_le {m : ℕ}
    (p : ClockBracketTerm (PhysicalOccurrence (m + 1)))
    (s : ℝ) (u : ℂ) (hu : ‖u - s‖ ≤ 1 / 8) :
    ‖physicalRowScalar p u‖ ≤ diskNorm p s := by
  have hw : |(((p.word.map fun a ↦ a.val.scale).prod : ℚ) : ℝ)| ≤ 1 := by
    exact_mod_cast scale_prod_bound p.word
  refine le_trans ?_ (le_diskNorm p s u hu)
  simp only [physicalRowScalar, norm_mul, Complex.norm_ratCast, Rat.cast_mul]
  gcongr
  exact mul_le_of_le_one_right (abs_nonneg _) hw

private theorem sum_degree_filter {ι : Type*} (l : List ι) (D : ι → ℕ) (B : ι → ℝ) (d : ℕ) :
    (l.map (fun p ↦ if D p = d then B p else 0)).sum =
      ((l.filter (fun p ↦ D p = d)).map B).sum := by
  induction l with
  | nil => simp
  | cons p t ih => by_cases h : D p = d <;> simp [h, ih]

/-- At fixed physical degree, the sum of separate disk suprema of the collected
coefficients has factorial growth only in the number of clock derivatives. -/
theorem sum_clockDiskSup_sweepWordCoefficient_le (m n d : ℕ) (hd : 3 ≤ d) (hn : 0 < n) (s : ℝ) :
    ∑ w ∈ (sweepPhysicalWords m n).filter (fun w ↦ w.length = d),
      clockDiskSup (sweepWordCoefficient m n w) s ≤
        sweepCoefficientBase m ^ n * (n - d).factorial * sweepWeight s := by
  cases m with
  | zero =>
    simp only [sweepPhysicalWords, physicalClockRows, clockRowKeys, List.map_nil,
      List.toFinset_nil, filter_empty, sum_empty]
    exact mul_nonneg (mul_nonneg (pow_nonneg (sweepCoefficientBase_pos _).le _) (by positivity))
      (Real.exp_pos _).le
  | succ m =>
    let rows := physicalClockRows (m + 1) n
    let S := (sweepPhysicalWords (m + 1) n).filter (fun w ↦ w.length = d)
    have h := sum_clockDiskSup_collect_le rows physicalWord physicalRowScalar (diskNorm · s) s S
      (fun p _ u hu ↦ norm_physicalRowScalar_le p s u hu)
    apply h.trans
    have he (p) (hp : p ∈ rows) : physicalWord p ∈ S ↔ p.word.length = d := by
      have hw : physicalWord p ∈ sweepPhysicalWords _ n := List.mem_toFinset.mpr
        (List.mem_map_of_mem hp)
      rw [mem_filter, and_iff_right hw]
      simp only [physicalWord, List.length_map]
    rw [List.map_congr_left (fun p hp ↦ if_congr (he p hp) rfl rfl), sum_degree_filter]
    let l := (physicalSchedule (m + 1)).attach
    let b (p : PhysicalOccurrence (m + 1)) := p.val.speed
    have hf : rows.filter (fun p ↦ p.word.length = d) =
        (logRows b l n).filter (fun p ↦ p.word.length = d) := by
      change ((logRows b l n).filter _).filter _ = _
      rw [List.filter_filter]
      apply List.filter_congr
      intro p _
      by_cases he : p.word.length = d
      · simp [he, hd]
      · simp [he]
    rw [hf]
    have hb (p : PhysicalOccurrence (m + 1)) : |b p| ≤ 1 := by
      simpa [b] using (SweepLetter.bounds_schedule (-1) 0 (List.ofFn Fin.succ) p.property).1.le
    have hlen : l.length = max 1 (2 * (m + 1) - 1) := by
      have hh := congrArg List.length (SweepLetter.map_schedule (fun _ : Fin (m + 1) ↦ (0 : ℚ))
        (-1) 0 (List.ofFn Fin.succ))
      simpa [l, physicalSchedule, length_strangClockStages, Nat.add_comm] using hh
    simpa only [sweepCoefficientBase, hlen] using sum_diskNorm_logRows_le b hb l n d hn s

/-- The coefficient bound in binomial-factorial form on the full physical range. -/
theorem sum_clockDiskSup_sweepWordCoefficient_le_choose (m n d : ℕ) (hd : 3 ≤ d) (hdn : d ≤ n)
    (s : ℝ) :
    ∑ w ∈ (sweepPhysicalWords m n).filter (fun w ↦ w.length = d),
      clockDiskSup (sweepWordCoefficient m n w) s ≤
        sweepCoefficientBase m ^ n * (n - 1).choose (d - 1) *
          (n - d).factorial * sweepWeight s := by
  refine (sum_clockDiskSup_sweepWordCoefficient_le m n d hd (by lia) s).trans ?_
  have hc : (1 : ℝ) ≤ ((n - 1).choose (d - 1) : ℕ) := by
    exact_mod_cast Nat.choose_pos (by lia : d - 1 ≤ n - 1)
  have hμ := sweepWeight_nonneg s
  gcongr
  exact le_mul_of_one_le_right (pow_nonneg (sweepCoefficientBase_pos _).le _) hc

private theorem rightBracket_const_smul {ι A : Type*} [Ring A] [Algebra ℚ A] [Algebra ℂ A]
    (c : ℂ) (H : ι → A) (w : List ι) :
    rightBracket (fun i ↦ c • H i) w = c ^ w.length • rightBracket H w := by
  match w with
  | [] => simp [rightBracket]
  | [i] => simp [rightBracket]
  | i :: j :: w =>
    change ⁅c • H i, rightBracket _ (j :: w)⁆ = _
    rw [rightBracket_const_smul c H (j :: w)]
    simp only [rightBracket, List.length_cons, pow_succ', mul_smul]
    simp [Ring.lie_def, smul_sub, smul_comm c]

/-- In Hamiltonian notation each physical letter contributes one factor of `-i`. -/
theorem sum_sweepWordCoefficient_hamiltonian {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [NormedAlgebra ℚ A] [CompleteSpace A] {m : ℕ} (H : Fin m → A) (n : ℕ) (hn : 1 < n) (z : ℂ) :
    ∑ w ∈ sweepPhysicalWords m n,
      (sweepWordCoefficient m n w z * (-Complex.I) ^ w.length) • rightBracket H w =
        (sweepCorrection (List.ofFn (fun i ↦ -Complex.I • H i)) n).val z := by
  simpa only [rightBracket_const_smul, mul_smul] using
    sum_sweepWordCoefficient (fun i ↦ -Complex.I • H i) n hn z

/-- Conversion from generator to Hamiltonian notation preserves each word's disk supremum. -/
theorem clockDiskSup_sweepWordCoefficient_hamiltonian (m n : ℕ) (w : List (Fin m)) (s : ℝ) :
    clockDiskSup (fun z ↦ sweepWordCoefficient m n w z * (-Complex.I) ^ w.length) s =
      clockDiskSup (sweepWordCoefficient m n w) s := by
  simp [clockDiskSup, norm_pow]

end TrotterError
