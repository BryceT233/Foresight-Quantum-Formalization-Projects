/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Clock.Coefficient
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Generator

/-!
# Physical words in a bracket of clock fields

Two fields produce two differentiated potentials and a physical commutator.
Every further bracket differentiates the coefficient or prepends a physical letter.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]

/-- A rational multiple of a scalar differential expression times a physical Lie word. -/
structure ClockBracketTerm (ι : Type*) where
  /-- Constant rational weight from the clock speeds. -/
  weight : ℚ
  /-- Entire scalar multiplier. -/
  factor : ClockCoefficient
  /-- Physical generators from the outside of the commutator inwards. -/
  word : List ι

namespace ClockBracketTerm

/-- Entire multiplication term represented by one row. -/
def eval (x : ι → A) (p : ClockBracketTerm ι) : entireClockAlgebra A :=
  p.weight • ⟨fun z ↦ p.factor.eval z • rightBracket x p.word,
    p.factor.differentiable_eval.smul_const _⟩

/-- Differentiate the row at clock speed `c`. -/
def diff (c : ℚ) (p : ClockBracketTerm ι) : ClockBracketTerm ι :=
  ⟨c * p.weight, .derivative p.factor, p.word⟩

/-- Multiply by the density and prepend the outer physical generator. -/
def prepend (i : ι) (p : ClockBracketTerm ι) : ClockBracketTerm ι :=
  ⟨p.weight, .multiply p.factor, i :: p.word⟩

/-- Signed differential monomials in the physical expansion of a bracket with
at least two letters. The tail starts after the two outermost letters. -/
def rows (b : ι → ℚ) (i j : ι) : List ι → List (ClockBracketTerm ι)
  | [] => [⟨b i, .derivative .density, [j]⟩, ⟨-b j, .derivative .density, [i]⟩,
      ⟨1, .multiply .density, [i, j]⟩]
  | k :: w => (rows b j k w).map (diff (b i)) ++ (rows b j k w).map (prepend i)

/-- The number of rows doubles once for each additional outer bracket. -/
theorem length_rows (b : ι → ℚ) (i j : ι) (w : List ι) :
    (rows b i j w).length = 3 * 2 ^ w.length := by
  induction w generalizing i j with
  | nil => rfl
  | cons k w ih => simp [rows, ih, pow_succ]; ring

/-- Every row has as many density factors as physical letters. The remaining
letters of the clock bracket account for exactly the derivative order. -/
theorem rows_degrees (b : ι → ℚ) (i j : ι) (w : List ι) {p : ClockBracketTerm ι}
    (hp : p ∈ rows b i j w) :
    0 < p.word.length ∧ p.factor.degree = p.word.length ∧
      p.factor.derivatives + p.word.length = w.length + 2 := by
  induction w generalizing p i j with
  | nil =>
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨Nat.zero_lt_succ _, rfl, rfl⟩
  | cons k w ih =>
    simp only [rows, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
      have hh := ih j k ht <;>
      simp only [diff, prepend, ClockCoefficient.degree, ClockCoefficient.derivatives,
        List.length_cons] <;> lia

/-- Unit clock speeds give rational weights of absolute value at most one. -/
theorem rows_weight_le (b : ι → ℚ) (hb : ∀ i, |b i| ≤ 1) (i j : ι) (w : List ι)
    {p : ClockBracketTerm ι} (hp : p ∈ rows b i j w) : |p.weight| ≤ 1 := by
  induction w generalizing p i j with
  | nil =>
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [hb]
  | cons k w ih =>
    simp only [rows, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact (abs_mul ..).le.trans ((mul_le_mul (hb i) (ih j k ht) (abs_nonneg _) zero_le_one)
        |>.trans_eq (one_mul _))
    · exact ih (p := t) j k ht

private theorem eval_diff (x : ι → A) (c : ℚ) (p : ClockBracketTerm ι) :
    (p.diff c).eval x = c • clockDerivative A (p.eval x) := by
  unfold eval
  rw [map_smul]
  apply Subtype.ext
  funext z
  change (c * p.weight) • (deriv p.factor.eval z • _) =
    c • p.weight • deriv (fun u ↦ p.factor.eval u • rightBracket x p.word) z
  rw [← smul_smul, ((p.factor.differentiable_eval z).hasDerivAt.smul_const _).deriv]
  rfl

omit [CompleteSpace A] in
private theorem eval_prepend (x : ι → A) (i : ι) (p : ClockBracketTerm ι)
    (hp : 0 < p.word.length) :
    (p.prepend i).eval x = ⁅sweepClockPotential (x i), p.eval x⁆ := by
  obtain ⟨c, f, w⟩ := p
  cases w with
  | nil => simp at hp
  | cons j w =>
    unfold eval
    rw [lie_smul]
    apply congrArg (c • ·)
    apply Subtype.ext
    funext z
    change (sweepDensity z * f.eval z) • ⁅x i, rightBracket x (j :: w)⁆ =
      ⁅sweepDensity z • x i, f.eval z • rightBracket x (j :: w)⁆
    rw [smul_lie, lie_smul, smul_smul]

private theorem derivative_potential (a : A) (z : ℂ) :
    (clockDerivative A (sweepClockPotential a)).val z = deriv sweepDensity z • a :=
  ((differentiable_sweepDensity z).hasDerivAt.smul_const a).deriv

/-- Evaluating the physical rows gives the multiplication operator of the original
clock bracket, including its signs and the ordering of noncommuting inputs. -/
theorem rightBracket_eq_lmul_rows (b : ι → ℚ) (x : ι → A) (i j : ι) (w : List ι) :
    rightBracket (fun k ↦ clockField (clockDerivative A) (b k) (sweepClockPotential (x k)))
      (i :: j :: w) = Algebra.lmul ℚ _ (((rows b i j w).map (eval x)).sum) := by
  induction w generalizing i j with
  | nil =>
    rw [rightBracket, rightBracket, lie_clockField _ clockDerivative_mul]
    apply congrArg
    apply Subtype.ext
    funext z
    change b i • (clockDerivative A (sweepClockPotential (x j))).val z -
      b j • (clockDerivative A (sweepClockPotential (x i))).val z +
      ⁅sweepDensity z • x i, sweepDensity z • x j⁆ = _
    rw [derivative_potential, derivative_potential, smul_lie, lie_smul, smul_smul]
    simp [rows, eval, ClockCoefficient.eval, rightBracket, sub_eq_add_neg, add_assoc]
  | cons k w ih =>
    rw [rightBracket, ih j k, show ∀ v : entireClockAlgebra A,
      Algebra.lmul ℚ _ v = clockField (clockDerivative A) 0 v by simp [clockField],
      lie_clockField _ clockDerivative_mul]
    apply congrArg
    simp only [zero_smul, sub_zero, rows, List.map_append, List.sum_append, List.map_map,
      map_list_sum, List.smul_sum]
    congr 1
    · exact congrArg List.sum (List.map_congr_left fun p _ ↦ (eval_diff x (b i) p).symm)
    · rw [show ∀ l : List (entireClockAlgebra A), ⁅sweepClockPotential (x i), l.sum⁆ =
        (l.map (LieAlgebra.ad ℚ _ (sweepClockPotential (x i)))).sum from
        fun l ↦ map_list_sum (LieAlgebra.ad ℚ _ (sweepClockPotential (x i))) l, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun p hp ↦
        (eval_prepend x i p (rows_degrees b j k w hp).1).symm)

/-- Rows of a logarithm word including the Dynkin divisor and the associative
logarithm weight. Words shorter than two do not occur at nonlinear orders. -/
def weightedRows (b : ι → ℚ) (n : ℕ) (p : List ι × ℚ) : List (ClockBracketTerm ι) :=
  match p.1 with
  | i :: j :: w => (rows b i j w).map fun t ↦ {t with weight := (p.2 / n) * t.weight}
  | _ => []

/-- Physical commutator expansion of a homogeneous logarithm coefficient. -/
def logRows (b : ι → ℚ) (l : List ι) (n : ℕ) : List (ClockBracketTerm ι) :=
  (CoeffWordTable.logarithmTerms l n).flatMap (weightedRows b n)

omit [CompleteSpace A] in
private theorem eval_scale (x : ι → A) (c : ℚ) (p : ClockBracketTerm ι) :
    eval x {p with weight := c * p.weight} = c • eval x p := by
  simp [eval, smul_smul]

/-- At nonlinear orders the logarithm evaluated on one equals the sum of the
listed physical words. This identity is in the algebra of entire clock functions. -/
theorem sum_eval_logRows (b : ι → ℚ) (x : ι → A) (l : List ι) (n : ℕ) (hn : 1 < n) :
    ((logRows b l n).map (eval x)).sum = expListLogCoeff
      (l.map fun k ↦ clockField (clockDerivative A) (b k) (sweepClockPotential (x k))) n 1 := by
  let X k := clockField (clockDerivative A) (b k) (sweepClockPotential (x k))
  let E := entireClockAlgebra A
  let get := LinearMap.applyₗ (R := ℚ) (M₂ := E) (1 : E)
  have he := congrArg get (sum_rightBracket_logarithmTerms l n (by lia) X)
  rw [map_list_sum, List.map_map, map_smul] at he
  have hc : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by lia)
  rw [← inv_smul_smul₀ hc (expListLogCoeff (l.map X) n 1)]
  change _ = (n : ℚ)⁻¹ • ((n : ℚ) • get (expListLogCoeff (l.map X) n))
  rw [← he, List.smul_sum, List.map_map]
  rw [logRows, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨w, a⟩ hw
  have hd := (CoeffWordTable.logarithmTerms_row l n hw).1
  cases w with
  | nil => simp_all
  | cons i w =>
    cases w with
    | nil => simp_all
    | cons j w =>
      change (((rows b i j w).map _).map (eval x)).sum =
        (n : ℚ)⁻¹ • get (a • rightBracket X (i :: j :: w))
      rw [map_smul, rightBracket_eq_lmul_rows]
      simp only [List.map_map, Function.comp_def, eval_scale]
      change _ = (n : ℚ)⁻¹ • a • (((rows b i j w).map (eval x)).sum * 1)
      simp [mul_one, smul_smul, div_eq_mul_inv, mul_comm, List.smul_sum, List.map_map,
        Function.comp_def]

/-- Each row at order `n` with physical degree `d` has exactly `n - d` differentiations. -/
theorem logRows_degrees (b : ι → ℚ) (l : List ι) (n : ℕ) {p : ClockBracketTerm ι}
    (hp : p ∈ logRows b l n) :
    0 < p.word.length ∧ p.factor.degree = p.word.length ∧
      p.factor.derivatives + p.word.length = n := by
  obtain ⟨⟨w, a⟩, hw, hp⟩ := List.mem_flatMap.mp hp
  have hd := (CoeffWordTable.logarithmTerms_row l n hw).1
  match w with
  | [] | [_] => simp [weightedRows] at hp
  | i :: j :: w =>
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    simpa [← hd, Nat.add_assoc] using rows_degrees b i j w ht

end ClockBracketTerm

end TrotterError
