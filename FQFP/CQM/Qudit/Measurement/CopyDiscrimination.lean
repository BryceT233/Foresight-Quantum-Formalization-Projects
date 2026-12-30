/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.DecoderAffinity

/-! # Discriminating a fixed label from independent copies

The sender draws one label and prepares the corresponding state repeatedly.
The receiver may measure the whole block jointly. The square-root decoder succeeds
asymptotically exactly when distinct labels of positive weight have distinct states.
-/

@[expose] public noncomputable section

open Filter Topology

namespace Qudit.Ensemble

variable {H : Qudit} {ι : Type*} [Fintype ι]

/-- Draw one label and prepare `n` independent copies of its state. -/
def tensorCopies (e : Ensemble H ι) (n : ℕ) : Ensemble (H.tensorCopies n) ι :=
  ⟨e.distribution, fun i => (e.state i).tensorCopies n⟩

/-- Average success cannot exceed one, even with an inconclusive outcome. -/
lemma successProbability_le_one (e : Ensemble H ι) (M : POVM H (Option ι)) :
    e.successProbability M ≤ 1 :=
  (Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (e.weight_nonneg i) (M.probability_le_one (e.state i) (some i))).trans_eq
    e.sum_weight

private lemma pair_le_sum {κ : Type*} [Fintype κ] {i j : κ} (hij : i ≠ j)
    (f : κ → ℝ) (hf : ∀ k, 0 ≤ f k) : f i + f j ≤ ∑ k, f k := by
  classical
  simpa [hij] using Finset.sum_le_sum_of_subset_of_nonneg (f := f)
    (Finset.subset_univ {i, j}) (fun k _ _ => hf k)

/-- If two labels encode the same state, every decoder loses at least the smaller prior. -/
theorem min_weight_le_error_of_state_eq (e : Ensemble H ι) (M : POVM H (Option ι))
    {i j : ι} (hij : i ≠ j) (he : e.state i = e.state j) :
    min (e.weight i) (e.weight j) ≤ 1 - e.successProbability M := by
  have hp := pair_le_sum (Option.some_injective ι |>.ne hij) (M.probability (e.state i))
    (M.probability_nonneg _)
  rw [M.sum_probability] at hp
  let f (k : ι) := 1 - M.probability (e.state k) (some k)
  have hf (k : ι) : 0 ≤ f k := sub_nonneg.mpr (M.probability_le_one _ _)
  have hs : 1 ≤ f i + f j := by
    unfold f
    rw [← he]
    linarith only [hp]
  calc
    _ ≤ min (e.weight i) (e.weight j) * (f i + f j) :=
      le_mul_of_one_le_right (le_min (e.weight_nonneg i) (e.weight_nonneg j)) hs
    _ ≤ e.weight i * f i + e.weight j * f j := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (hf i))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (hf j))
    _ ≤ ∑ k, e.weight k * f k :=
      pair_le_sum hij _ fun k => mul_nonneg (e.weight_nonneg k) (hf k)
    _ = _ := by simp only [f, mul_sub, mul_one, Finset.sum_sub_distrib, sum_weight,
      successProbability]

/-- A finite-block estimate in terms of the single-copy affinities. -/
theorem prettyGood_error_tensorCopies_le [DecidableEq ι] (e : Ensemble H ι) (n : ℕ) :
    1 - (e.tensorCopies n).successProbability (e.tensorCopies n).prettyGood ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, Real.sqrt (e.weight i) * Real.sqrt (e.weight j) *
        (e.state i).affinity (e.state j) ^ n := by
  simpa only [tensorCopies, Density.affinity_tensorCopies, weight] using
    (e.tensorCopies n).prettyGood_error_le_sum_affinity

/-- The square-root decoder is asymptotically reliable exactly for distinct
positive-prior signals. Orthogonality of the one-copy states is unnecessary. -/
theorem tendsto_successProbability_prettyGood_tensorCopies_iff (e : Ensemble H ι) :
    Tendsto (fun n => (e.tensorCopies n).successProbability (e.tensorCopies n).prettyGood)
      atTop (𝓝 1) ↔
      ∀ i j, i ≠ j → e.weight i ≠ 0 → e.weight j ≠ 0 → e.state i ≠ e.state j := by
  classical
  constructor
  · intro ht i j hij hi hj he
    have hu : 1 ≤ 1 - min (e.weight i) (e.weight j) := by
      refine le_of_tendsto' ht fun n => le_sub_comm.mp ?_
      exact (e.tensorCopies n).min_weight_le_error_of_state_eq _ hij
        (congrArg (fun ρ : Density H => ρ.tensorCopies n) he)
    exact (sub_lt_self _ (lt_min ((e.weight_nonneg i).lt_of_ne hi.symm)
      ((e.weight_nonneg j).lt_of_ne hj.symm))).not_ge hu
  · intro hd
    let a (i j : ι) (n : ℕ) := Real.sqrt (e.weight i) * Real.sqrt (e.weight j) *
      (e.state i).affinity (e.state j) ^ n
    have ht (i j : ι) (hji : j ≠ i) : Tendsto (a i j) atTop (𝓝 0) := by
      by_cases hi : e.weight i = 0
      · simp [a, hi]
      by_cases hj : e.weight j = 0
      · simp [a, hj]
      have hlt := ((e.state i).affinity_le_one (e.state j)).lt_of_ne
        (mt (Density.affinity_eq_one_iff _ _).mp (hd i j hji.symm hi hj))
      simpa only [a, mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Density.affinity_nonneg _ _) hlt).const_mul
          (Real.sqrt (e.weight i) * Real.sqrt (e.weight j))
    have hs : Tendsto (fun n => ∑ i, ∑ j ∈ Finset.univ.erase i, a i j n) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum (Finset.univ.erase i) fun j hj => ht i j (Finset.mem_erase.mp hj).1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using tendsto_const_nhds (x := (1 : ℝ)) |>.sub hs)
      tendsto_const_nhds ?_ (fun n => (e.tensorCopies n).successProbability_le_one _)
    exact fun n => sub_le_comm.mp (e.prettyGood_error_tensorCopies_le n)

end Qudit.Ensemble
