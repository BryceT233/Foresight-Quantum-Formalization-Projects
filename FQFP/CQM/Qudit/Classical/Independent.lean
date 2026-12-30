/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Classical.Channel

/-! # Independent sampling on a finite alphabet

The first two marginals of a random word suffice for both the variance calculation
and the random coding argument.
-/

@[expose] public noncomputable section

namespace Convexity.StdSimplex

variable {α : Type*} [Fintype α] (p : StdSimplex ℝ α) {n : ℕ}

/-- The distribution of a word formed by independent draws from `p`. -/
def iid (n : ℕ) : StdSimplex ℝ (Fin n → α) :=
  Qudit.MemorylessChannel.onWord ⟨fun _ : Unit => p⟩ (fun _ => ())

lemma weights_iid (w : Fin n → α) : (p.iid n).weights w = ∏ i, p.weights (w i) := rfl

private lemma iid_prod (f : Fin n → α → ℝ) :
    ∑ w, (p.iid n).weights w * ∏ i, f i (w i) = ∏ i, ∑ a, p.weights a * f i a := by
  rw [Fintype.prod_sum]
  simp only [weights_iid, Finset.prod_mul_distrib]

/-- Each position in a random word has the original distribution. -/
lemma sum_iid_eval (i : Fin n) (f : α → ℝ) :
    ∑ w, (p.iid n).weights w * f (w i) = ∑ a, p.weights a * f a := by
  have h := p.iid_prod (fun k a => if k = i then f a else 1)
  rw [Finset.prod_eq_single i (fun k _ hk => by simp [hk]) (by simp)] at h
  simpa using h

private lemma iid_mul (i j : Fin n) (hij : i ≠ j) (f g : α → ℝ) :
    ∑ w, (p.iid n).weights w * (f (w i) * g (w j)) =
      (∑ a, p.weights a * f a) * ∑ a, p.weights a * g a := by
  have h := p.iid_prod (fun k a => (if k = i then f a else 1) * (if k = j then g a else 1))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Finset.prod_eq_single j (fun k hk hkj => by simp [(Finset.mem_erase.mp hk).1, hkj])
      (by simp [hij.symm])] at h
  simp only [Finset.prod_mul_distrib] at h
  simpa [hij, hij.symm] using h

/-- Two distinct positions are independent, including when their values happen to agree. -/
lemma sum_iid_pair (i j : Fin n) (hij : i ≠ j) (f : α → α → ℝ) :
    ∑ w, (p.iid n).weights w * f (w i) (w j) =
      ∑ a, p.weights a * ∑ b, p.weights b * f a b := by
  classical
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ =>
    p.iid_mul i j hij (fun b => if a = b then 1 else 0) (f a)
  rw [Finset.sum_comm] at h
  simpa [ite_mul, mul_ite] using h

/-- The second moment of a sum of independent centered variables is additive. -/
lemma sum_iid_sq (n : ℕ) (f : α → ℝ) (hf : ∑ a, p.weights a * f a = 0) :
    ∑ w, (p.iid n).weights w * (∑ i, f (w i)) ^ 2 = n * ∑ a, p.weights a * f a ^ 2 := by
  have row (i : Fin n) : ∑ w, (p.iid n).weights w * (f (w i) * ∑ j, f (w j)) =
      ∑ a, p.weights a * f a ^ 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simpa only [sq] using p.sum_iid_eval i (fun a => f a * f a)
    · intro j _ hji
      rw [p.sum_iid_pair i j hji.symm (fun a b => f a * f b)]
      simp [mul_left_comm (p.weights _) (f _), ← Finset.mul_sum, hf]
    · simp
  have split (w : Fin n → α) : (p.iid n).weights w * (∑ i, f (w i)) ^ 2 =
      ∑ i, (p.iid n).weights w * (f (w i) * ∑ j, f (w j)) := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
  simp only [split]
  rw [Finset.sum_comm]
  simp [row]

variable {M : ℕ}

/-- Some sample bounds the total loss by the sum of the individual mean bounds. -/
lemma exists_sum_le_of_mean_le (p : StdSimplex ℝ α) (f : α → Fin M → ℝ)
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

/-- Expected interference from all other independent draws in a random codebook. -/
lemma mean_competing_le (p : StdSimplex ℝ α) (g : α → α → ℝ)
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

end Convexity.StdSimplex
