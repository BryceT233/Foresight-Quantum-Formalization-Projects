/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Capacity.ProductState
import FQFP.CQM.Qudit.Measurement.PrettyGood
import FQFP.CQM.Qudit.Classical.Independent

/-!
# Random coding from a family of tests

Sample a label independently for each message. The two-label marginal bounds the
probability of accepting a competing message, including repeated draws of the same
label. A codebook minimizing the sum of the error bounds performs at least as well
as the mean, so only that codebook needs a square-root decoder.
-/

open Convexity

namespace Qudit.QuantumChannel

variable {H K : Qudit} {n M : ℕ} {α : Type} [Fintype α]

private lemma exists_sum_le_of_mean_le (p : StdSimplex ℝ α) (f : α → Fin M → ℝ)
    {r : ℝ} (hf : ∀ i, ∑ w, p.weights w * f w i ≤ r) :
    ∃ w, ∑ i, f w i ≤ r * M := by
  have := p.nonempty
  obtain ⟨w, _, hw⟩ :=
    Finset.exists_min_image Finset.univ (fun w => ∑ i, f w i) Finset.univ_nonempty
  refine ⟨w, ?_⟩
  calc
    _ = ∑ v, p.weights v * ∑ i, f w i := by rw [← Finset.sum_mul, p.total_of_fintype, one_mul]
    _ ≤ ∑ v, p.weights v * ∑ i, f v i :=
      Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hw v hv) (p.nonneg v)
    _ = ∑ i, ∑ v, p.weights v * f v i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _i : Fin M, r := Finset.sum_le_sum fun i _ => hf i
    _ = _ := by simp [mul_comm]

private lemma mean_competing_le (p : StdSimplex ℝ α) (g : α → α → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hg : ∀ a, ∑ c, p.weights c * g a c ≤ b) (i : Fin M) :
    ∑ w, (p.iid M).weights w * (∑ j ∈ Finset.univ.erase i, g (w j) (w i)) ≤ M * b := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ b ?_).trans ?_
  · intro j hj
    rw [p.sum_iid_pair j i (Finset.mem_erase.mp hj).1 g]
    calc
      _ ≤ ∑ a, p.weights a * b :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hg a) (p.nonneg a)
      _ = b := by rw [← Finset.sum_mul, p.total_of_fintype, one_mul]
  · rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hb
    exact_mod_cast (Finset.card_erase_le.trans_eq (Fintype.card_fin M))

private lemma exists_codebook (p : StdSimplex ℝ α) (miss : α → ℝ) (g : α → α → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hg : ∀ a, ∑ c, p.weights c * g a c ≤ b) (M : ℕ) (δ : ℝ) :
    ∃ w : Fin M → α, (∑ i, (2 * miss (w i) +
      4 * (δ + ∑ j ∈ Finset.univ.erase i, g (w j) (w i)))) ≤
        (2 * (∑ a, p.weights a * miss a) + 4 * (δ + M * b)) * M := by
  apply exists_sum_le_of_mean_le (p.iid M)
  intro i
  simp only [mul_add, mul_left_comm ((p.iid M).weights _) 2,
    mul_left_comm ((p.iid M).weights _) 4, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul, p.sum_iid_eval i miss]
  linarith only [mean_competing_le p g hb hg i]

/-- Tests with small mean missed detection and small acceptance on the mixture
give a product-state code with a joint decoder and a bound on average error. -/
public theorem exists_code_of_tests (Φ : QuantumChannel H K)
    (e : Ensemble (Qudit.tensorCopies K n) α) (x : α → Fin n → Density H)
    (hx : ∀ a, (Φ.tensorCopies n).map (Density.product (x a)) = e.state a)
    (A : α → Operator (Qudit.tensorCopies K n)) (hA : ∀ a, 0 ≤ A a) (h₁ : ∀ a, A a ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (hfalse : ∀ a, e.mix.expectation (A a) ≤ b)
    (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ProductStateCode H K n (Fin M), c.averageError Φ ≤
      2 * (∑ a, e.weight a * (1 - (e.state a).expectation (A a))) + 4 * (δ + M * b) := by
  obtain ⟨w, hw⟩ := exists_codebook e.distribution
    (fun a => 1 - (e.state a).expectation (A a)) (fun a c => (e.state c).expectation (A a))
    hb (fun a => (e.expectation_mix (A a)).symm.trans_le (hfalse a)) M δ
  obtain ⟨D, hD⟩ := POVM.exists_decoder (fun i => A (w i)) (fun i => hA (w i))
    (fun i => h₁ (w i)) hδ
  refine ⟨⟨fun i => x (w i), D⟩, ?_⟩
  rw [ProductStateCode.averageError, Fintype.card_fin, div_le_iff₀ (by positivity)]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hw
  simpa only [ProductStateCode.error, hx] using hD i (e.state (w i))

end Qudit.QuantumChannel
