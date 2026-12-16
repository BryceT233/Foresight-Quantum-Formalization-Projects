/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Capacity
public import FQFP.CQM.Qudit.Entropy.VonNeumann.Exchange
public import FQFP.CQM.Qudit.Entropy.VonNeumann.Typical

/-!
# Typical subspaces for memoryless channel coding

The block index counts the sites following the first. Rates in qubits are converted
to nats before comparison with the entropy of each typical state.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Qudit

variable {H K : Qudit}

/-- For a candidate code of dimension at most `2^(m R)`, the typical environment dimension
times the retained output purity gives the coherent-information exponent. Here `m = n + 1`. -/
theorem QuantumChannel.typical_rank_mul_purity_bound (Φ : QuantumChannel H K) (ρ : Density H)
    (n k : ℕ) (R δ : ℝ) (hk : (k : ℝ) ≤ Real.exp ((n + 1 : ℝ) * (R * Real.log 2))) :
    let m : ℝ := n + 1
    let B := (Φ.map ρ).tensorCopies (n + 1)
    let E := (Φ.complementary.map ρ).tensorCopies (n + 1)
    (k : ℝ) * (E.typicalIndices (m * δ)).card * (∑ i ∈ B.typicalIndices (m * δ), B.eigenvalue i ^ 2)
      ≤ Real.exp (m * (R * Real.log 2 - Φ.coherentInfo ρ + 2 * δ)) := by
  intro m B E
  calc
    _ ≤ Real.exp (m * (R * Real.log 2)) * Real.exp (E.vonNeumannEntropy + m * δ) *
        Real.exp (-B.vonNeumannEntropy + m * δ) := by
      apply mul_le_mul _ (B.sum_sq_typical_eigenvalues_le _) (by positivity) (by positivity)
      exact mul_le_mul hk (E.card_typicalIndices_le _) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, coherentInfo_eq_sub_entropyExchange,
        entropyExchange_eq_complementary]
      simp only [E, B, Density.vonNeumannEntropy_tensorPower, m]
      congr 1
      ring

/-- Below the coherent-information rate the product of code dimension, typical environment
dimension, and typical output purity tends to zero for a positive typicality width. -/
theorem QuantumChannel.tendsto_typical_rank_mul_purity_zero (Φ : QuantumChannel H K)
    (ρ : Density H) {R : ℝ} (hR : R < Φ.coherentInfo ρ / Real.log 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ → ℕ,
      (∀ n, (k n : ℝ) ≤ Real.exp ((n + 1 : ℝ) * (R * Real.log 2))) →
      Filter.Tendsto (fun n : ℕ =>
        let m : ℝ := n + 1
        let B := (Φ.map ρ).tensorCopies (n + 1)
        let E := (Φ.complementary.map ρ).tensorCopies (n + 1)
        (k n : ℝ) * (E.typicalIndices (m * δ)).card *
          (∑ i ∈ B.typicalIndices (m * δ), B.eigenvalue i ^ 2)) Filter.atTop (nhds 0) := by
  let δ := (Φ.coherentInfo ρ - R * Real.log 2) / 4
  have hgap := (lt_div_iff₀ (by positivity : 0 < Real.log 2)).mp hR
  refine ⟨δ, by dsimp [δ]; linarith, fun k hk => ?_⟩
  apply squeeze_zero (fun n => by positivity)
    (fun n => Φ.typical_rank_mul_purity_bound ρ n (k n) R δ (hk n))
  apply Real.tendsto_exp_atBot.comp
  apply (Filter.tendsto_mul_const_atBot_of_neg (show R * Real.log 2 - Φ.coherentInfo ρ + 2 * δ < 0
    by dsimp [δ]; linarith)).mpr
  exact Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

end Qudit
