/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Clock.CoefficientCollection
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.StageLabels
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.PhysicalDegree

/-!
# Physical word coefficients of the comparison generator

The table depends only on the arity and order. The keys are words in the
original physical indices; half weights are absorbed into the entire scalar
coefficients before equal words are collected.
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

end TrotterError

