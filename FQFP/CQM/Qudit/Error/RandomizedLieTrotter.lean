/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.RandomUnitary
public import FQFP.CQM.Qudit.Error.ProductFormula
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Basic
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Reversal

/-!
# Randomized first-order Lie–Trotter simulation

Each slice chooses the forward or reverse exponential product with equal probability.
The average of the two operators agrees with exact evolution through degree two.
The mixing bound upgrades this cancellation to a diamond-norm error for the channel.
The constants are those of Childs, Ostrander and Su, *Faster quantum simulation by
randomization* (Quantum 3, 182, 2019, randomized first-order error bound).
-/

@[expose] public noncomputable section

open NormedSpace TrotterError
open scoped BigOperators

namespace Qudit

variable {H : Qudit} {L : ℕ}

/-- In left-to-right multiplication order, branch zero is forward and branch one is reverse. -/
def lieTrotterBranch (A : Fin L → Operator H) (hA : ∀ i, star (A i) = -(A i))
    (t : ℝ) (branch : Fin 2) : unitary (Operator H) :=
  if branch = 0 then productFormulaEvolution (lieTrotterData L) (A ∘ Fin.revPerm)
    (fun i => hA (Fin.revPerm i)) t
  else productFormulaEvolution (lieTrotterData L) A hA t

/-- The first branch multiplies the exponentials from the lowest index to the highest. -/
lemma lieTrotterBranch_zero_val
    (A : Fin L → Operator H) (hA : ∀ i, star (A i) = -(A i)) (t : ℝ) :
    (lieTrotterBranch A hA t 0).val =
      ((List.finRange L).map fun i => exp (t • A i)).prod := by
  simp only [lieTrotterBranch, productFormulaEvolution, lieTrotterData_eval_eq]
  exact congrArg List.prod (TrotterError.List.finRange_reverse_map_comp_revPerm
    (fun i => exp (t • A i)))

/-- The second branch multiplies the exponentials from the highest index to the lowest. -/
lemma lieTrotterBranch_one_val
    (A : Fin L → Operator H) (hA : ∀ i, star (A i) = -(A i)) (t : ℝ) :
    (lieTrotterBranch A hA t 1).val =
      ((List.finRange L).reverse.map fun i => exp (t • A i)).prod := by
  simp [lieTrotterBranch, productFormulaEvolution, lieTrotterData_eval_eq]

/-- One randomized Lie–Trotter slice uses a fair choice between the two orders. -/
def randomizedLieTrotterStep (A : Fin L → Operator H) (hA : ∀ i, star (A i) = -(A i))
    (t : ℝ) : QuantumChannel H H :=
  QuantumChannel.randomUnitary (fun _ : Fin 2 => 1 / 2)
    (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two]) (lieTrotterBranch A hA t)

/-- One slice is the arithmetic mean of the two unitary channels. -/
lemma toSuperoperator_randomizedLieTrotterStep
    (A : Fin L → Operator H) (hA : ∀ i, star (A i) = -(A i)) (t : ℝ) :
    (randomizedLieTrotterStep A hA t).toSuperoperator =
      (1 / 2 : ℂ) • ((QuantumChannel.ofUnitary (lieTrotterBranch A hA t 0)).toSuperoperator +
        (QuantumChannel.ofUnitary (lieTrotterBranch A hA t 1)).toSuperoperator) := by
  rw [randomizedLieTrotterStep, QuantumChannel.toSuperoperator_randomUnitary, Fin.sum_univ_two]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, smul_add]

private lemma lieTrotterBranch_bounds
    (A : Fin L → Operator H) (hA : ∀ i, star (A i) = -(A i))
    (t Λ : ℝ) (hΛ : 0 ≤ Λ) (hbound : ∀ i, ‖A i‖ ≤ Λ) :
    let x := Λ * |t| * (L : ℝ)
    (∀ i, ‖(lieTrotterBranch A hA t i).val - (exactEvolution A hA t).val‖ ≤ x ^ 2 * Real.exp x) ∧
      ‖(∑ i, (1 / 2 : ℂ) • (lieTrotterBranch A hA t i).val) -
        (exactEvolution A hA t).val‖ ≤ x ^ 3 / 3 * Real.exp x := by
  dsimp only
  let x := Λ * |t| * (L : ℝ)
  have hx : 0 ≤ x := by positivity
  rcases subsingleton_or_nontrivial (Operator H) with hs | hn
  · have hzero (y : Operator H) : ‖y‖ = 0 := by rw [Subsingleton.elim y 0, norm_zero]
    simp only [hzero]
    exact ⟨fun _ => by positivity, by positivity⟩
  let : NormedAlgebra ℚ (Operator H) := .restrictScalars ℚ ℂ _
  let l := (List.finRange L).map fun i => t • A i
  have hsum : l.sum = t • ∑ i, A i := by
    simp [l, List.finRange, List.map_ofFn, List.sum_ofFn, Finset.smul_sum]
  have hscale : (l.map norm).sum ≤ x := by
    simp only [l, List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
      norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ ∑ _ : Fin L, |t| * Λ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbound i) (abs_nonneg _)
      _ = x := by simp [x, mul_comm, mul_assoc]
  have hforward : (lieTrotterBranch A hA t 0).val = (l.map exp).prod := by
    simpa only [l, List.map_map, Function.comp_def] using lieTrotterBranch_zero_val A hA t
  have hreverse : (lieTrotterBranch A hA t 1).val = (l.reverse.map exp).prod := by
    simpa only [l, List.map_reverse, List.map_map, Function.comp_def] using
      lieTrotterBranch_one_val A hA t
  have hV : (exactEvolution A hA t).val = exp l.sum := by rw [hsum]; rfl
  refine ⟨?_, ?_⟩
  · rw [Fin.forall_fin_two]
    constructor
    · rw [hforward, hV]
      exact FQFP.norm_prod_exp_sub_exp_sum_le l hx hscale
    · rw [hreverse, hV, ← List.sum_reverse (xs := l)]
      exact FQFP.norm_prod_exp_sub_exp_sum_le l.reverse hx
        (by simpa only [List.map_reverse, List.sum_reverse] using hscale)
  · rw [Fin.sum_univ_two, hforward, hreverse, hV, ← smul_add]
    have h := FQFP.norm_half_smul_prod_exp_add_reverse_sub_exp_sum_le l hx hscale
    simpa only [← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h

/-- Diamond-norm error of independent forward/reverse choices on `r` equal time slices. -/
theorem diamondNorm_randomizedLieTrotter_le
    (A : Fin L → Operator H) (hA : ∀ i, star (A i) = -(A i))
    (t Λ : ℝ) (hΛ : 0 ≤ Λ) (hbound : ∀ i, ‖A i‖ ≤ Λ) {r : ℕ} (hr : 0 < r) :
    let c := Λ * |t| * (L : ℝ)
    (((QuantumChannel.ofUnitary (exactEvolution A hA t)).toSuperoperator -
      (randomizedLieTrotterStep A hA (t / r)).toSuperoperator ^ r) :
        Superoperator H H).diamondNorm ≤
      c ^ 4 / (r : ℝ) ^ 3 * Real.exp (2 * (c / r)) +
        2 * c ^ 3 / (3 * (r : ℝ) ^ 2) * Real.exp (c / r) := by
  dsimp only
  rw [Superoperator.diamondNorm_sub_comm, toSuperoperator_exactEvolution_eq_pow_of_div A hA t hr]
  obtain ⟨ha, hb⟩ := lieTrotterBranch_bounds A hA (t / r) Λ hΛ hbound
  have hr₀ : (r : ℝ) ≠ 0 := by positivity
  let x := Λ * |t / (r : ℝ)| * (L : ℝ)
  have hmean : ‖(∑ i, ((1 / 2 : ℝ) : ℂ) • (lieTrotterBranch A hA (t / r) i).val) -
      (exactEvolution A hA (t / r)).val‖ ≤ x ^ 3 / 3 * Real.exp x := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hb
  refine (QuantumChannel.diamondNorm_randomUnitary_pow_sub_pow_le _ _ _ _ _
    ha hmean r).trans_eq ?_
  have heq : x = Λ * |t| * L / r := by
    dsimp [x]
    rw [abs_div, abs_of_nonneg (show 0 ≤ (r : ℝ) from Nat.cast_nonneg r)]
    ring
  change (r : ℝ) * ((x ^ 2 * Real.exp x) ^ 2 + 2 * (x ^ 3 / 3 * Real.exp x)) = _
  rw [heq, mul_pow, ← Real.exp_nat_mul]
  push_cast
  field_simp

/-- The randomized first-order error bound for a finite sum of self-adjoint Hamiltonians. -/
theorem diamondNorm_randomizedLieTrotter_hamiltonian_le
    (h : Fin L → selfAdjoint (Operator H))
    (t Λ : ℝ) (hΛ : 0 ≤ Λ) (hbound : ∀ i, ‖(h i).val‖ ≤ Λ) {r : ℕ} (hr : 0 < r) :
    let A := fun i => hamiltonianGenerator (h i)
    let hA := fun i => star_hamiltonianGenerator (h i)
    let c := Λ * |t| * (L : ℝ)
    (((QuantumChannel.ofUnitary (exactEvolution A hA t)).toSuperoperator -
      (randomizedLieTrotterStep A hA (t / r)).toSuperoperator ^ r) :
        Superoperator H H).diamondNorm ≤
      c ^ 4 / (r : ℝ) ^ 3 * Real.exp (2 * (c / r)) +
        2 * c ^ 3 / (3 * (r : ℝ) ^ 2) * Real.exp (c / r) :=
  diamondNorm_randomizedLieTrotter_le _ _ t Λ hΛ (by simpa using hbound) hr

end Qudit
