/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/InformationTheory/NoiselessCoding.lean: CompressionScheme, successProb,
exists_reliable_compressionScheme and successProb_tendsto_zero_of_lt correspond to
SourceCode, successProbability, exists_reliable_sourceCode and tendsto_successProbability_zero.
The proof uses StdSimplex.iid and an explicit finite-block converse.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Classical.Typical

/-! # Shannon's noiseless coding theorem

Nielsen and Chuang, Theorem 12.4. A block of length `n` has a budget of
`⌊n * R⌋₊` bits. Above the entropy rate the error can vanish. Below it even
the probability of correct decoding vanishes. Neither claim includes equality.
-/

@[expose] public noncomputable section

open Convexity Finset Real Filter Topology

namespace Qudit

/-- Fixed-length binary compression with a total decoder. -/
structure SourceCode (α : Type*) (n k : ℕ) where
  /-- Encode a source block in exactly `k` bits. -/
  encode : (Fin n → α) → Fin k → Bool
  /-- Reconstruct a source block from those bits. -/
  decode : (Fin k → Bool) → Fin n → α

variable {α : Type*} [Fintype α] {n k : ℕ} {R : ℝ} (p : StdSimplex ℝ α)

private lemma two_pow_eq (k : ℕ) : (2 : ℝ) ^ k = exp (k * log 2) := by
  rw [exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)]

namespace SourceCode

open Classical in
/-- Source words reconstructed without error. -/
def correct (c : SourceCode α n k) : Finset (Fin n → α) :=
  univ.filter fun x => c.decode (c.encode x) = x

/-- Probability of reconstructing the entire independent block. -/
def successProbability (c : SourceCode α n k) (p : StdSimplex ℝ α) : ℝ :=
  ∑ x ∈ c.correct, (p.iid n).weights x

/-- Correctly decoded words have distinct encodings. -/
theorem card_correct_le (c : SourceCode α n k) : c.correct.card ≤ 2 ^ k := by
  classical
  have h : c.correct.card ≤ (univ : Finset (Fin k → Bool)).card := by
    refine card_le_card_of_injOn c.encode (fun _ _ => mem_univ _) ?_
    intro x hx y hy he
    exact (mem_filter.mp hx).2.symm.trans ((congrArg c.decode he).trans (mem_filter.mp hy).2)
  simpa [Fintype.card_fun] using h

/-- Any set that fits in the bit budget can be recovered exactly. -/
theorem exists_correct [Nonempty α] (s : Finset (Fin n → α)) (hs : s.card ≤ 2 ^ k) :
    ∃ c : SourceCode α n k, s ⊆ c.correct := by
  classical
  obtain ⟨e⟩ : Nonempty (s ↪ (Fin k → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hs)
  let d := Function.extend e (fun x : s => x.val) (fun _ => Classical.arbitrary (Fin n → α))
  refine ⟨⟨fun x => if h : x ∈ s then e ⟨x, h⟩ else default, d⟩, ?_⟩
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  simp [hx, d, e.injective.extend_apply]

/-- At most `2 ^ k` typical words can be recovered. The remaining success
probability is bounded by the entire atypical mass. -/
theorem successProbability_le (c : SourceCode α n k) (ε : ℝ) :
    c.successProbability p ≤ 1 - (∑ w ∈ p.typicalSet n ε, (p.iid n).weights w) +
      2 ^ k * exp (-n * (p.shannonEntropy - ε)) := by
  classical
  let t := p.typicalSet n ε
  rw [successProbability, ← sum_sdiff (inter_subset_left (s₁ := c.correct) (s₂ := t)),
    sdiff_inter_self_left,
    ← (p.iid n).total_of_fintype, ← sum_sdiff (subset_univ (p.typicalSet n ε)),
    add_sub_cancel_right]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff (subset_univ _) Subset.rfl)
    (fun w _ _ => (p.iid n).weights_nonneg w)) ?_
  refine (sum_le_card_nsmul _ _ (exp (-n * (p.shannonEntropy - ε))) ?_).trans ?_
  · exact fun w hw => (p.mem_typicalSet.mp (mem_inter.mp hw).2).2
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    (card_le_card inter_subset_left).trans c.card_correct_le) (exp_pos _).le

/-- Strong converse for every sequence of source codes at a nonnegative rate
strictly below the entropy in bits. -/
theorem tendsto_successProbability_zero (h₀ : 0 ≤ R) (h : R * log 2 < p.shannonEntropy)
    (c : (n : ℕ) → SourceCode α n ⌊(n : ℝ) * R⌋₊) :
    Tendsto (fun n => (c n).successProbability p) atTop (𝓝 0) := by
  obtain ⟨r, hr, hr'⟩ := exists_between h
  have ht := (p.tendsto_sum_typicalSet (sub_pos.mpr hr')).const_sub 1
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (R * log 2 - r)).le
    (exp_lt_one_iff.mpr (sub_neg.mpr hr))
  refine squeeze_zero (fun n => sum_nonneg fun w _ => (p.iid n).weights_nonneg w)
    (fun n => ((c n).successProbability_le p (p.shannonEntropy - r)).trans
      (add_le_add le_rfl ?_)) (by simpa using ht.add hg)
  rw [sub_sub_cancel, two_pow_eq, ← exp_add, ← exp_natCast_mul, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right (Nat.floor_le (show 0 ≤ (n : ℝ) * R by positivity))
    (log_pos (by norm_num : (1 : ℝ) < 2)).le]

end SourceCode

/-- Achievability at every bit rate strictly above the source entropy. -/
theorem exists_reliable_sourceCode (h : p.shannonEntropy < R * log 2) :
    ∃ c : (n : ℕ) → SourceCode α n ⌊(n : ℝ) * R⌋₊,
      Tendsto (fun n => (c n).successProbability p) atTop (𝓝 1) := by
  classical
  have := p.nonempty
  obtain ⟨r, hr, hr'⟩ := exists_between h
  let ε := r - p.shannonEntropy
  have fit : ∀ᶠ n : ℕ in atTop, (p.typicalSet n ε).card ≤ 2 ^ ⌊(n : ℝ) * R⌋₊ := by
    have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr hr')
    filter_upwards [hg.eventually_ge_atTop (log 2)] with n hn
    have hf := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (n * R))
      (log_pos (by norm_num : (1 : ℝ) < 2))
    have he : exp (n * (p.shannonEntropy + ε)) ≤ (2 : ℝ) ^ ⌊(n : ℝ) * R⌋₊ := by
      rw [two_pow_eq, exp_le_exp]
      unfold ε
      linarith
    exact_mod_cast (p.card_typicalSet_le n ε).trans he
  let c (n : ℕ) : SourceCode α n ⌊(n : ℝ) * R⌋₊ :=
    if h : (p.typicalSet n ε).card ≤ 2 ^ ⌊(n : ℝ) * R⌋₊ then
      (SourceCode.exists_correct _ h).choose
    else ⟨fun _ => default, fun _ => Classical.arbitrary _⟩
  refine ⟨c, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (p.tendsto_sum_typicalSet (sub_pos.mpr hr)) tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [fit] with n hn
    have hs : p.typicalSet n ε ⊆ (c n).correct := by
      rw [show c n = (SourceCode.exists_correct _ hn).choose from dite_eq_left hn]
      exact (SourceCode.exists_correct _ hn).choose_spec
    exact sum_le_sum_of_subset_of_nonneg hs (fun w _ _ => (p.iid n).weights_nonneg w)
  · exact Eventually.of_forall fun n => (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun w _ _ => (p.iid n).weights_nonneg w)).trans_eq (p.iid n).total_of_fintype

end Qudit
