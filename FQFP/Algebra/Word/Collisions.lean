/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Finset.Powerset

/-!
# Counting words with repeated letters

The complement of the embeddings inside the functions on `Fin n` consists of
words with a repeated letter. Every such word lies in the fiber of some pair of
equal positions.
-/

@[expose] public noncomputable section

open Finset

namespace FQFP

variable (α : Type*) [Fintype α]

/-- The length-`n` words that repeat at least one label. -/
def repeatedWords (n : ℕ) : Finset (Fin n → α) := by
  classical
  exact univ.filter fun w => ¬Function.Injective w

@[simp] lemma mem_repeatedWords {n : ℕ} (w : Fin n → α) :
    w ∈ repeatedWords α n ↔ ¬Function.Injective w := by simp [repeatedWords]

/-- Repeated words are counted by the difference of the power and the falling factorial. -/
lemma card_repeatedWords (n : ℕ) :
    (repeatedWords α n).card =
      Fintype.card α ^ n - (Fintype.card α).descFactorial n := by
  classical
  let distinct := (univ : Finset (Fin n → α)).filter Function.Injective
  have hcard : distinct.card = (Fintype.card α).descFactorial n := by
    rw [← Fintype.card_coe]
    let e : distinct ≃ (Fin n ↪ α) :=
      { toFun := fun w => ⟨w.val, (mem_filter.mp w.property).2⟩
        invFun := fun w => ⟨w, mem_filter.mpr ⟨mem_univ _, w.injective⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin]
  have hc : (repeatedWords α n) = univ \ distinct := by
    ext w
    simp [distinct]
  rw [hc, card_sdiff, inter_univ, hcard]
  simp

open Classical in
private lemma card_equal_positions_le {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ((univ : Finset (Fin n → α)).filter fun w => w i = w j).card ≤
      Fintype.card α ^ (n - 1) := by
  let rest := (univ : Finset (Fin n)).erase i
  have hrest : rest.card = n - 1 := by simp [rest]
  let S := (univ : Finset (Fin n → α)).filter fun w => w i = w j
  let restrict (w : S) (k : rest) : α := w.val k.val
  have h : Function.Injective restrict := by
    intro u v huv
    apply Subtype.ext
    funext k
    have heq (k : Fin n) (hk : k ≠ i) : u.val k = v.val k :=
      congrFun huv ⟨k, by simp [rest, hk]⟩
    by_cases hk : k = i
    · subst k
      exact (mem_filter.mp u.property).2.trans
        ((heq j hij.symm).trans (mem_filter.mp v.property).2.symm)
    · exact heq k hk
  simpa only [Fintype.card_coe, Fintype.card_fun, hrest, S] using Fintype.card_le_of_injective _ h

/-- A union bound over unordered pairs of positions bounds the number of repeated words. -/
lemma card_repeatedWords_le (n : ℕ) :
    (repeatedWords α n).card ≤ n.choose 2 * Fintype.card α ^ (n - 1) := by
  classical
  let pairs := (univ : Finset (Fin n)).powersetCard 2
  let equalOn (p : Finset (Fin n)) := (univ : Finset (Fin n → α)).filter
    fun w => ∀ i ∈ p, ∀ j ∈ p, w i = w j
  have hsub : repeatedWords α n ⊆ pairs.biUnion equalOn := by
    intro w hw
    obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp ((mem_repeatedWords α w).mp hw)
    refine mem_biUnion.mpr ⟨{i, j}, ?_, ?_⟩
    · simp [pairs, hne]
    · simp only [equalOn, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rintro x (rfl | rfl) y (rfl | rfl) <;> first | rfl | exact heq | exact heq.symm
  have hf (p : Finset (Fin n)) (hp : p ∈ pairs) :
      (equalOn p).card ≤ Fintype.card α ^ (n - 1) := by
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
    apply le_trans (card_le_card ?_) (card_equal_positions_le α hij)
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2 i (by simp) j (by simp)⟩
  exact (card_le_card hsub).trans (by
    simpa [pairs] using card_biUnion_le_card_mul pairs equalOn _ hf)

end FQFP
