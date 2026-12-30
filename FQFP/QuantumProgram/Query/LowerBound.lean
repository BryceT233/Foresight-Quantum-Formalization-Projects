/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/SearchLowerBoundMultiSolution.lean: sum_markedProj_normSq_eq and
markedDeviation_le become sum_projection_sq and root_deviation_le. We apply
TauCeti's finite Minkowski inequality to the distances.
AxQM/NC/Ch6/Exercise6_16.lean: search_bornProb_averaged_success_imp_queries_ge
extends to arbitrary solution counts in search_lower_bound_of_average.
AxQM/NC/Ch6/Exercise6_17.lean: search_bornProb_multi_solution_imp_queries_ge becomes
search_lower_bound for arbitrary finite labels and success threshold.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Query.Search
import TauCeti.Analysis.MeanInequalities

/-! # Hybrid lower bound for multiple marked items (Nielsen and Chuang, Exercise 6.17) -/

@[expose] public noncomputable section

open Qudit Finset Real

namespace QuantumProgram.Query

variable {H : Qudit} {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ H.state)
  {m : ℕ}

/-- Each basis label occurs in exactly C(N − 1, m − 1) marked sets. -/
theorem sum_projection_sq (hm : 0 < m) (ψ : UnitState H) :
    ∑ s ∈ (univ : Finset ι).powersetCard m, ‖(marked b s).starProjection ψ.val‖ ^ 2 =
      (((Fintype.card ι - 1).choose (m - 1)) : ℝ) := by
  classical
  let A := (univ : Finset ι).powersetCard m
  let p := (POVM.ofBasis b).probability (Density.pure ψ)
  have hs (s : Finset ι) : ‖(marked b s).starProjection ψ.val‖ ^ 2 =
      ∑ i, if i ∈ s then p i else 0 := by
    rw [← probability_marked, sum_ite_mem, univ_inter]
  change ∑ s ∈ A, ‖(marked b s).starProjection ψ.val‖ ^ 2 = _
  simp_rw [hs]
  rw [sum_comm]
  have hc (i : ι) : (A.filter fun s => i ∈ s).card =
      (Fintype.card ι - 1).choose (m - 1) := by
    simpa [A] using card_filter_powersetCard_subset ({i} : Finset ι) univ m
      (subset_univ _) (by simpa using (show 1 ≤ m from hm))
  simp_rw [← sum_filter, sum_const, nsmul_eq_mul, hc]
  rw [← mul_sum, show ∑ i, p i = 1 from POVM.sum_probability _ _, mul_one]

variable (ψ : UnitState H) (U : ℕ → H.state ≃ₗᵢ[ℂ] H.state)

/-- Root sum of squared deviations from the run without an oracle. -/
theorem root_deviation_le (hm : 0 < m) (k : ℕ) :
    √(∑ s ∈ (univ : Finset ι).powersetCard m,
        ‖(run ψ U (phaseOracle (marked b s)) k).val - (run ψ U 1 k).val‖ ^ 2) ≤
      2 * k * √(((Fintype.card ι - 1).choose (m - 1)) : ℝ) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    let v := (run ψ U 1 k).val
    apply (sqrt_sum_le_sqrt_sum_add_sqrt_sum
      (a := fun s => ‖(run ψ U (phaseOracle (marked b s)) k).val - v‖ ^ 2)
      (b := fun s => 2 ^ 2 * ‖(marked b s).starProjection v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (fun _ _ => by positivity) ?_).trans
    · unfold v
      rw [← mul_sum, sum_projection_sq b hm, sqrt_mul (by norm_num),
        sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      linarith
    · intro s _
      rw [← mul_pow, sqrt_sq (by positivity), sqrt_sq (by positivity), sqrt_sq (by positivity),
        run_succ, run_succ, ← map_sub, LinearIsometryEquiv.norm_map]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (phaseOracle (marked b s) v) _).trans
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      change _ + ‖phaseOracle (marked b s) v - v‖ ≤ _
      rw [phaseOracle_apply, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
        Complex.norm_ofNat]

/-- A success guarantee averaged uniformly over size-m sets already suffices.
The premise is written without division by the number of such sets. -/
theorem search_lower_bound_of_average (hm : 0 < m) (hmn : m ≤ Fintype.card ι) (k : ℕ)
    {p : ℝ} (hp : 0 ≤ p)
    (success : ((Fintype.card ι).choose m : ℝ) * p ≤
      ∑ s ∈ (univ : Finset ι).powersetCard m, ∑ i ∈ s, (POVM.ofBasis b).probability
        (Density.pure (run ψ U (phaseOracle (marked b s)) k)) i) :
    (√(p * Fintype.card ι / m) - 1) / 2 ≤ (k : ℝ) := by
  let a : ℝ := (Fintype.card ι).choose m
  let c : ℝ := (Fintype.card ι - 1).choose (m - 1)
  have ha : 0 < a := by unfold a; exact_mod_cast Nat.choose_pos hmn
  have hc : 0 ≤ c := by unfold c; positivity
  have hcount : (Fintype.card ι : ℝ) * c = a * m := by
    have h := Nat.add_one_mul_choose_eq (Fintype.card ι - 1) (m - 1)
    rw [Nat.sub_add_cancel (hm.trans_le hmn), Nat.sub_add_cancel hm] at h
    unfold a c
    exact_mod_cast h
  have h : √(a * p) ≤ (2 * k + 1) * √c := by
    apply (sqrt_le_sqrt success).trans
    apply (sqrt_sum_le_sqrt_sum_add_sqrt_sum
      (a := fun s => ‖(run ψ U (phaseOracle (marked b s)) k).val - (run ψ U 1 k).val‖ ^ 2)
      (b := fun s => ‖(marked b s).starProjection (run ψ U 1 k).val‖ ^ 2)
      (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) ?_).trans
    · rw [sum_projection_sq b hm, add_mul, one_mul]
      exact add_le_add (root_deviation_le b ψ U hm k) le_rfl
    · intro s _
      rw [probability_marked, sqrt_sq (norm_nonneg _), sqrt_sq (norm_nonneg _),
        sqrt_sq (norm_nonneg _)]
      apply (norm_le_norm_sub_add _ ((marked b s).starProjection (run ψ U 1 k).val)).trans
      rw [← map_sub]
      exact add_le_add_left ((marked b s).norm_starProjection_apply_le _) _
  have hs := pow_le_pow_left₀ (sqrt_nonneg _) h 2
  rw [sq_sqrt (mul_nonneg ha.le hp), mul_pow, sq_sqrt hc] at hs
  have hr : √(p * Fintype.card ι / m) ≤ 2 * k + 1 := by
    rw [sqrt_le_left (by positivity), div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ ha
    calc
      _ = a * p * Fintype.card ι := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans (le_of_eq (by
        rw [mul_assoc, mul_comm c, hcount]
        ring))
  linarith

/-- If every m-element marked set is found with probability at least p, then
k ≥ (√(pN/m) − 1)/2. The same initial state and schedule must work for all sets. -/
theorem search_lower_bound (hm : 0 < m) (hmn : m ≤ Fintype.card ι) (k : ℕ)
    {p : ℝ} (hp : 0 ≤ p)
    (success : ∀ s : Finset ι, s.card = m →
      p ≤ ∑ i ∈ s, (POVM.ofBasis b).probability
        (Density.pure (run ψ U (phaseOracle (marked b s)) k)) i) :
    (√(p * Fintype.card ι / m) - 1) / 2 ≤ (k : ℝ) := by
  apply search_lower_bound_of_average b ψ U hm hmn k hp
  have ht := sum_le_sum (s := (univ : Finset ι).powersetCard m)
    (fun s hs => success s (mem_powersetCard.mp hs).2)
  simpa only [sum_const, nsmul_eq_mul, card_powersetCard, card_univ] using ht

end QuantumProgram.Query
