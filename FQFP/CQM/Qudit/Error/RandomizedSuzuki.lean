/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.RandomUnitary
public import FQFP.CQM.Qudit.Error.ProductFormula
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Suzuki.PermutationError

/-!
# Diamond-norm error of randomized Suzuki simulation

A single uniformly sampled permutation is shared by every stage of a slice,
with independent choices on successive slices. The operator estimates and
the mixing lemma give the explicit higher-order bound of Childs, Ostrander
and Su (Quantum 3, 182, 2019).
-/

@[expose] public noncomputable section

open NormedSpace TrotterError
open scoped BigOperators

namespace Qudit

variable {H : Qudit} {L : ℕ}

/-- Unitary evolution for a Suzuki slice with one permutation of the whole generator family. -/
def permutedSuzukiEvolution (k : ℕ+) (A : Fin L → Operator H)
    (hA : ∀ i, star (A i) = -(A i)) (t : ℝ) (σ : Equiv.Perm (Fin L)) : unitary (Operator H) :=
  productFormulaEvolution (suzukiData k L) (A ∘ σ) (fun i => hA (σ i)) t

/-- The Suzuki slice channel that chooses a uniformly random permutation. -/
def randomizedSuzukiStep (k : ℕ+) (A : Fin L → Operator H)
    (hA : ∀ i, star (A i) = -(A i)) (t : ℝ) : QuantumChannel H H :=
  QuantumChannel.randomUnitary (fun _ : Equiv.Perm (Fin L) => (L.factorial : ℝ)⁻¹)
    (fun _ => by positivity) (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_inv_cancel₀ (by positivity : (L.factorial : ℝ) ≠ 0)])
    (permutedSuzukiEvolution k A hA t)

/-- The underlying superoperator is the mean of the channels of all permuted slices. -/
lemma toSuperoperator_randomizedSuzukiStep (k : ℕ+) (A : Fin L → Operator H)
    (hA : ∀ i, star (A i) = -(A i)) (t : ℝ) :
    (randomizedSuzukiStep k A hA t).toSuperoperator =
      Complex.ofReal ((L.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin L),
        (QuantumChannel.ofUnitary (permutedSuzukiEvolution k A hA t σ)).toSuperoperator := by
  rw [randomizedSuzukiStep, QuantumChannel.toSuperoperator_randomUnitary, Finset.smul_sum]

/-- The Suzuki factorial tail bounds a single slice on any qudit, including dimension zero. -/
theorem norm_suzukiEvolution_sub_exactEvolution_le (k : ℕ+) (A : Fin L → Operator H)
    (hA : ∀ i, star (A i) = -(A i)) (t Λ : ℝ) (hΛ : 0 ≤ Λ) (hbound : ∀ i, ‖A i‖ ≤ Λ) :
    let y := (suzukiStages k : ℝ) * (Λ * |t|) * L
    ‖(productFormulaEvolution (suzukiData k L) A hA t).val - (exactEvolution A hA t).val‖ ≤
      2 * (y ^ (2 * (k : ℕ) + 1) / (2 * (k : ℕ) + 1).factorial * Real.exp y) := by
  dsimp only
  rcases subsingleton_or_nontrivial (Operator H) with hs | hn
  · rw [norm_of_subsingleton]
    positivity
  let : NormedAlgebra ℚ (Operator H) := .restrictScalars ℚ ℝ _
  exact norm_suzuki_eval_sub_exp_le k A t hΛ hbound

private lemma permutedSuzukiEvolution_bounds (k : ℕ+) (A : Fin L → Operator H)
    (hA : ∀ i, star (A i) = -(A i)) (t Λ : ℝ) (hΛ : 0 ≤ Λ) (hbound : ∀ i, ‖A i‖ ≤ Λ) :
    let z := (suzukiStages k : ℝ) * (Λ * |t|)
    let y := z * L
    (∀ σ, ‖(permutedSuzukiEvolution k A hA t σ).val - (exactEvolution A hA t).val‖ ≤
      2 * (y ^ (2 * (k : ℕ) + 1) / (2 * (k : ℕ) + 1).factorial * Real.exp y)) ∧
      ‖(∑ σ : Equiv.Perm (Fin L), Complex.ofReal ((L.factorial : ℝ)⁻¹) •
        (permutedSuzukiEvolution k A hA t σ).val) - (exactEvolution A hA t).val‖ ≤
        z ^ (2 * (k : ℕ) + 1) * (L : ℝ) ^ (2 * (k : ℕ)) /
          (2 * (k : ℕ) - 1).factorial * Real.exp y := by
  dsimp only
  constructor
  · intro σ
    simpa only [permutedSuzukiEvolution, exactEvolution_reindex] using
      norm_suzukiEvolution_sub_exactEvolution_le k (A ∘ σ) (fun i => hA (σ i)) t Λ hΛ
        (fun i => hbound (σ i))
  · rcases subsingleton_or_nontrivial (Operator H) with hs | hn
    · rw [norm_of_subsingleton]
      positivity
    let : NormedAlgebra ℚ (Operator H) := .restrictScalars ℚ ℝ _
    have h := norm_suzukiOperatorMean_sub_exp_le k A t hΛ hbound
    rw [suzukiOperatorMean, Finset.smul_sum] at h
    simp only [Complex.coe_smul]
    exact h

/-- The two-term diamond-norm bound for order `n`, `L` generators, total scale
`z = K * Λ * |t|`, and `R` time slices. -/
def randomizedSuzukiErrorBound (n L : ℕ) (z R : ℝ) : ℝ :=
  4 * (z * L) ^ (2 * n + 2) / (((n + 1).factorial : ℝ) ^ 2 * R ^ (2 * n + 1)) *
    Real.exp (2 * (z * L / R)) +
    2 * z ^ (n + 1) * (L : ℝ) ^ n / ((n - 1).factorial * R ^ n) * Real.exp (z * L / R)

private lemma suzuki_bound_mul_steps (n L : ℕ) (z R : ℝ) (hR : R ≠ 0) :
    let x := z / R
    let y := x * L
    R * ((2 * (y ^ (n + 1) / (n + 1).factorial * Real.exp y)) ^ 2 +
        2 * (x ^ (n + 1) * (L : ℝ) ^ n / (n - 1).factorial * Real.exp y)) =
      randomizedSuzukiErrorBound n L z R := by
  dsimp only [randomizedSuzukiErrorBound]
  rw [div_mul_eq_mul_div]
  have he : Real.exp (2 * (z * L / R)) = Real.exp (z * L / R) ^ 2 := by
    simpa only [Nat.cast_ofNat] using Real.exp_nat_mul (z * L / R) 2
  rw [he]
  have hn : (n + 1) * 2 = 2 * n + 2 := by lia
  simp only [mul_pow, div_pow, ← pow_mul, hn]
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by lia, pow_succ R (2 * n + 1), pow_succ R n]
  field_simp
  ring

/-- Diamond-norm error for independent uniform Suzuki permutations on equal time slices.
The stage count is `2 * 5^(k - 1)` and the bound retains both terms of the paper. -/
theorem diamondNorm_randomizedSuzuki_le (k : ℕ+) (A : Fin L → Operator H)
    (hA : ∀ i, star (A i) = -(A i)) (t Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hbound : ∀ i, ‖A i‖ ≤ Λ) {r : ℕ} (hr : 0 < r) :
    (((QuantumChannel.ofUnitary (exactEvolution A hA t)).toSuperoperator -
      (randomizedSuzukiStep k A hA (t / r)).toSuperoperator ^ r) :
        Superoperator H H).diamondNorm ≤ randomizedSuzukiErrorBound
          (2 * (k : ℕ)) L ((suzukiStages k : ℝ) * (Λ * |t|)) r := by
  rw [Superoperator.diamondNorm_sub_comm, toSuperoperator_exactEvolution_eq_pow_of_div A hA t hr]
  obtain ⟨ha, hb⟩ := permutedSuzukiEvolution_bounds k A hA (t / r) Λ hΛ hbound
  refine (QuantumChannel.diamondNorm_randomUnitary_pow_sub_pow_le _ _ _ _ _
    ha hb r).trans_eq ?_
  rw [abs_div, Nat.abs_cast, ← mul_div_assoc Λ, ← mul_div_assoc (suzukiStages k : ℝ)]
  exact suzuki_bound_mul_steps _ L _ _ (by positivity)

/-- The higher-order randomized Suzuki error bound for self-adjoint Hamiltonian terms. -/
theorem diamondNorm_randomizedSuzuki_hamiltonian_le (k : ℕ+)
    (h : Fin L → selfAdjoint (Operator H)) (t Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hbound : ∀ i, ‖(h i).val‖ ≤ Λ) {r : ℕ} (hr : 0 < r) :
    let A := fun i => hamiltonianGenerator (h i)
    let hA := fun i => star_hamiltonianGenerator (h i)
    (((QuantumChannel.ofUnitary (exactEvolution A hA t)).toSuperoperator -
      (randomizedSuzukiStep k A hA (t / r)).toSuperoperator ^ r) :
        Superoperator H H).diamondNorm ≤ randomizedSuzukiErrorBound
          (2 * (k : ℕ)) L ((suzukiStages k : ℝ) * (Λ * |t|)) r :=
  diamondNorm_randomizedSuzuki_le k _ _ t Λ hΛ (by simpa using hbound) hr

end Qudit
