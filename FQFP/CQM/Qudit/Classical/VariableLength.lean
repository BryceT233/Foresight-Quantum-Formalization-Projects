/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/InformationTheory/VariableLengthCode.lean: typicalCode and typicalCode_injective
are generalized to SourceCode.lossless with any fallback embedding. The expected length
result exists_typicalCode_expectedLength_le is derived from fixed-length achievability.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Classical.SourceCoding
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log

/-! # Zero-error variable-length source coding

Nielsen and Chuang, Exercise 12.5. One flag bit identifies a fixed-length payload
or a longer raw index. The fallback covers every source word, including those
with zero probability.
-/

@[expose] public noncomputable section

open Convexity Real Filter Topology Finset

namespace Qudit

variable {α : Type*} [Fintype α] {n k l : ℕ}

namespace SourceCode

variable (c : SourceCode α n k) (e : (Fin n → α) ↪ (Fin l → Bool))

open Classical in
/-- Tag correctly decoded words and fall back to an exact raw index for all others. -/
def lossless (x : Fin n → α) : List Bool :=
  if x ∈ c.correct then false :: List.ofFn (c.encode x) else true :: List.ofFn (e x)

/-- A block can always be recovered from its tagged payload. -/
theorem lossless_injective : Function.Injective (c.lossless e) := by
  classical
  intro x y h
  unfold lossless at h
  split_ifs at h with hx hy hy
  · have he := List.ofFn_injective (List.cons.inj h).2
    exact (mem_filter.mp hx).2.symm.trans ((congrArg c.decode he).trans (mem_filter.mp hy).2)
  · simp at h
  · simp at h
  · exact e.injective (List.ofFn_injective (List.cons.inj h).2)

/-- The fallback payload costs at most its width times the block failure probability. -/
theorem expectedLength_lossless_le (p : StdSimplex ℝ α) :
    ∑ x, (p.iid n).weights x * ((c.lossless e x).length : ℝ) ≤
      k + 1 + (1 - c.successProbability p) * l := by
  classical
  have he : ∑ x ∈ c.correctᶜ, (p.iid n).weights x = 1 - c.successProbability p := by
    rw [eq_sub_iff_add_eq, add_comm, successProbability, sum_add_sum_compl,
      StdSimplex.total_of_fintype]
  calc
    _ ≤ ∑ x, (p.iid n).weights x * (k + 1 : ℝ) +
        ∑ x ∈ c.correctᶜ, (p.iid n).weights x * l := by
      rw [show c.correctᶜ = univ.filter (fun x => x ∉ c.correct) by ext; simp,
        sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      by_cases h : x ∈ c.correct
      · simp [lossless, h]
      · simp only [lossless, h, ↓reduceIte, List.length_cons, List.length_ofFn,
          Nat.cast_add, Nat.cast_one, not_false_eq_true]
        linarith [mul_nonneg ((p.iid n).weights_nonneg x) (Nat.cast_nonneg (α := ℝ) k)]
    _ = _ := by rw [← sum_mul, ← sum_mul, he, StdSimplex.total_of_fintype, one_mul]

end SourceCode

/-- At every bit rate above entropy, all sufficiently long blocks admit an
injective binary code whose expected length is within the rate budget. -/
theorem eventually_exists_lossless_code (p : StdSimplex ℝ α) {R : ℝ}
    (h : p.shannonEntropy < R * log 2) :
    ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → α) → List Bool, Function.Injective f ∧
      ∑ x, (p.iid n).weights x * ((f x).length : ℝ) ≤ n * R := by
  have hl := log_pos (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨r, hr, hrR⟩ := exists_between ((div_lt_iff₀ hl).mpr h)
  have hr₀ := (div_nonneg p.shannonEntropy_nonneg hl.le).trans hr.le
  obtain ⟨c, hc⟩ := exists_reliable_sourceCode p ((div_lt_iff₀ hl).mp hr)
  let d := Nat.clog 2 (Fintype.card α)
  have ht : Tendsto (fun n : ℕ => r + 1 / (n : ℝ) +
      (1 - (c n).successProbability p) * d) atTop (𝓝 r) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add r).add
      ((hc.const_sub 1).mul_const (d : ℝ))
  filter_upwards [ht.eventually (gt_mem_nhds hrR), eventually_gt_atTop 0] with n hn hn₀
  obtain ⟨e⟩ : Nonempty ((Fin n → α) ↪ (Fin (d * n) → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) n
  refine ⟨_, (c n).lossless_injective e, ((c n).expectedLength_lossless_le e p).trans ?_⟩
  have hb := mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg n)
  rw [mul_add, mul_add, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)] at hb
  push_cast
  linarith [Nat.floor_le (show 0 ≤ (n : ℝ) * r by positivity)]

end Qudit
