/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Strang.Quadratic
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Clock.Bracket

/-!
# Projection onto physical degrees one and two

The sum of two entries of the triangular test matrix recovers precisely the
rows of physical length at most two. The projection commutes with entire scalar
multipliers and finite sums.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP Matrix ClockBracketTerm
open scoped Matrix.Norms.Operator

variable {ι A : Type*} [Ring A] [Algebra ℚ A]
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem bracket_pair (a b : A) :
    ⁅firstSuperdiagonal a, firstSuperdiagonal b⁆ = secondSuperdiagonal ⁅a, b⁆ := by
  simp only [Ring.lie_def, firstSuperdiagonal_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [secondSuperdiagonal]

private theorem bracket_triple (x : ι → A) (i j k : ι) (w : List ι) :
    rightBracket (firstSuperdiagonal ∘ x) (i :: j :: k :: w) = 0 := by
  induction w generalizing i j k with
  | nil =>
    change ⁅firstSuperdiagonal (x i), ⁅firstSuperdiagonal (x j), firstSuperdiagonal (x k)⁆⁆ = 0
    rw [bracket_pair, Ring.lie_def, firstSuperdiagonal_mul_second, secondSuperdiagonal_mul_first,
      sub_self]
  | cons a w ih => rw [rightBracket, ih, lie_zero]

private theorem project_bracket (x : ι → A) (w : List ι) :
    rightBracket (firstSuperdiagonal ∘ x) w 0 1 + rightBracket (firstSuperdiagonal ∘ x) w 0 2 =
      if w.length ≤ 2 then rightBracket x w else 0 := by
  match w with
  | [] => simp [rightBracket]
  | [i] => simp [rightBracket, firstSuperdiagonal]
  | [i, j] =>
    simp only [rightBracket, Function.comp_apply, bracket_pair]
    simp [secondSuperdiagonal]
  | i :: j :: k :: w => simp [bracket_triple, Nat.add_assoc]

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [NormedAlgebra ℚ B]

/-- Summing entries of the lifted rows extracts exactly the terms of physical degree at most two. -/
theorem sum_lowDegree_rows_eq (x : ι → B) (l : List (ClockBracketTerm ι)) (z : ℂ) :
    ((l.filter (fun p ↦ p.word.length ≤ 2)).map (eval x)).sum.val z =
      ((l.map (eval (firstSuperdiagonal ∘ x))).sum.val z) 0 1 +
      ((l.map (eval (firstSuperdiagonal ∘ x))).sum.val z) 0 2 := by
  let get : entireClockAlgebra B →+ B := (Pi.evalAddMonoidHom _ z).comp
    (entireClockAlgebra B).val.toAddMonoidHom
  let proj : entireClockAlgebra (Matrix (Fin 3) (Fin 3) B) →+ B :=
    { toFun := fun v ↦ v.val z 0 1 + v.val z 0 2
      map_zero' := by change (0 : B) + 0 = 0; simp
      map_add' := fun a b ↦ by
        change (a.val z 0 1 + b.val z 0 1) + (a.val z 0 2 + b.val z 0 2) = _
        abel }
  change get _ = proj _
  rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
  induction l with
  | nil => rfl
  | cons p l ih =>
    let W := rightBracket (firstSuperdiagonal ∘ x) p.word
    have hr : proj (eval (firstSuperdiagonal ∘ x) p) =
        if p.word.length ≤ 2 then get (eval x p) else 0 := by
      change p.weight • (p.factor.eval z • W 0 1) + p.weight • (p.factor.eval z • W 0 2) = _
      rw [← smul_add, ← smul_add, show W 0 1 + W 0 2 = _ from project_bracket x p.word]
      split
      · rfl
      · rw [smul_zero, smul_zero]
    by_cases h : p.word.length ≤ 2
    · simp [h, ih, Function.comp_apply, hr]
    · simp [h, ih, Function.comp_apply, hr]

end TrotterError

