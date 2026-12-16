/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Finite antidiagonals and multinomial reindexing

Combinatorial identities for ordered-product expansions: splitting and reindexing
antidiagonals, multinomial coefficients, and products of factorials.
This module has no dependency on the TrotterError analysis modules.

## Main results

* `sum_finAntidiagonal_insertNth`: split an antidiagonal at any coordinate.
* `sum_finAntidiagonal_succ`, `sum_finAntidiagonal_snoc`: specialize to the two endpoints.
* `sum_piAntidiag_univ_equiv`, `multinomial_univ_equiv`: reindex by an equivalence.
* `sum_range_add_antidiagonal`: reindex the triangular sum in the conjugation expansion.
-/

@[expose] public section

namespace TrotterError

open Finset
open scoped BigOperators

/-- The multinomial coefficient is invariant under renaming the index type by an injective map. -/
lemma multinomial_image {α β : Type*} [DecidableEq β] (s : Finset α) (e : α → β)
    (he : Set.InjOn e s) (f : β → ℕ) :
    Nat.multinomial (s.image e) f = Nat.multinomial s (f ∘ e) := by
  simp [Nat.multinomial, Finset.sum_image he, Finset.prod_image he, Function.comp_apply]

/-- The multinomial recursion for `Fin (m + 1)`, splitting off the index `0`. -/
lemma multinomial_fin_succ {m : ℕ} (k : ℕ) (q : Fin m → ℕ) :
    Nat.multinomial (Finset.univ : Finset (Fin (m + 1))) (Fin.cons k q) =
      (k + ∑ i : Fin m, q i).choose k * Nat.multinomial (Finset.univ : Finset (Fin m)) q := by
  rw [Fin.univ_succ, Nat.multinomial_cons, sum_map, map_eq_image,
    multinomial_image _ _ (Function.Embedding.injective _).injOn]
  rfl

/-- Split an antidiagonal sum by the value at any chosen coordinate. -/
lemma sum_finAntidiagonal_insertNth {𝔸 : Type*} [AddCommMonoid 𝔸] {m : ℕ}
    (i : Fin (m + 1)) (n : ℕ) (G : (Fin (m + 1) → ℕ) → 𝔸) :
    (∑ q ∈ finAntidiagonal (m + 1) n, G q) =
      ∑ k ∈ range (n + 1), ∑ q ∈ finAntidiagonal m (n - k), G (i.insertNth k q) := by
  rw [sum_sigma']
  symm
  refine sum_equiv ((Equiv.sigmaEquivProd _ _).trans (Fin.insertNthEquiv (fun _ => ℕ) i))
    ?_ (fun _ _ => rfl)
  rintro ⟨k, q⟩
  change _ ↔ i.insertNth k q ∈ finAntidiagonal (m + 1) n
  rw [mem_sigma, mem_range, mem_finAntidiagonal, mem_finAntidiagonal, Fin.sum_insertNth]
  lia

/-- The antidiagonal of `Fin (m + 1)` fibers over that of `Fin m` by the value at `0`. -/
lemma sum_finAntidiagonal_succ {𝔸 : Type*} [AddCommMonoid 𝔸] (m n : ℕ)
    (G : (Fin (m + 1) → ℕ) → 𝔸) :
    (∑ q' ∈ Finset.finAntidiagonal (m + 1) n, G q') =
      ∑ k ∈ Finset.range (n + 1), ∑ q ∈ Finset.finAntidiagonal m (n - k), G (Fin.cons k q) := by
  simpa only [Fin.insertNth_zero'] using sum_finAntidiagonal_insertNth 0 n G

/-- The `Fin m` antidiagonal coincides with `piAntidiag` on `univ`. -/
lemma finAntidiagonal_eq_piAntidiag_univ (m n : ℕ) :
    Finset.finAntidiagonal m n = Finset.piAntidiag (Finset.univ : Finset (Fin m)) n := by
  ext f
  simp [Finset.mem_finAntidiagonal, Finset.mem_piAntidiag]

/-- The antidiagonal over the empty index type. -/
lemma finAntidiagonal_zero (n : ℕ) : Finset.finAntidiagonal 0 n = if n = 0 then {0} else ∅ := by
  ext f
  by_cases h : n = 0 <;> simp [h, funext_iff, eq_comm (a := 0) (b := n)]

/-- Reindexing a sum over `Finset.piAntidiag univ` by an equivalence of the index type. -/
lemma sum_piAntidiag_univ_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (n : ℕ) {𝕄 : Type*} [AddCommMonoid 𝕄] (G : (α → ℕ) → 𝕄) :
    (∑ q ∈ Finset.piAntidiag (Finset.univ : Finset α) n, G q) =
      ∑ q' ∈ Finset.piAntidiag (Finset.univ : Finset β) n, G (q' ∘ e) := by
  symm
  refine sum_equiv (e.symm.arrowCongr (Equiv.refl ℕ)) ?_ (fun _ _ => rfl)
  intro q
  change q ∈ piAntidiag univ n ↔ q ∘ e ∈ piAntidiag univ n
  simp [mem_piAntidiag, Function.comp_def, e.sum_comp]

/-- The multinomial coefficient over `univ` is invariant under reindexing by an equivalence. -/
lemma multinomial_univ_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (q : β → ℕ) :
    Nat.multinomial (Finset.univ : Finset β) q =
      Nat.multinomial (Finset.univ : Finset α) (q ∘ e) := by
  classical
  rw [← image_univ_equiv e]
  exact multinomial_image univ e e.injective.injOn q

/-! ### Finset / `finAntidiagonal` / multinomial reindexing -/

/-- The antidiagonal of `Fin (m + 1)` fibers over that of `Fin m` by the value at the last index,
via `Fin.snoc`. -/
lemma sum_finAntidiagonal_snoc {𝔸 : Type*} [AddCommMonoid 𝔸] (m n : ℕ)
    (G : (Fin (m + 1) → ℕ) → 𝔸) :
    (∑ q' ∈ finAntidiagonal (m + 1) n, G q') =
      ∑ k ∈ range (n + 1), ∑ q ∈ finAntidiagonal m (n - k), G (Fin.snoc q k) := by
  simpa only [Fin.insertNth_last'] using sum_finAntidiagonal_insertNth (Fin.last m) n G

/-- Appending a zero multiplicity does not change the multinomial coefficient. -/
lemma multinomial_snoc_zero {m : ℕ} (q : Fin m → ℕ) :
    Nat.multinomial (univ : Finset (Fin (m + 1))) (Fin.snoc q 0) =
      Nat.multinomial (univ : Finset (Fin m)) q := by
  simp only [Nat.multinomial]
  rw [Fin.sum_snoc, Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Reindexing `range (n+1)` minus `0` to `range n` by `k ↦ k + 1`. -/
lemma sum_range_filter_ne_zero {𝔸 : Type*} [AddCommMonoid 𝔸] (n : ℕ) (f : ℕ → 𝔸) :
    (∑ k ∈ (range (n + 1)).filter (fun k => k ≠ 0), f k) =
      ∑ k ∈ range n, f (k + 1) := by
  rw [sum_filter, sum_range_succ']
  simp

/-- The sum over `finAntidiagonal (s + 1) p` filtered by nonzero last entry equals the sum over the
`k ≥ 1` slices of the `Fin.snoc` fibration. -/
lemma sum_finAntidiagonal_filter_last_ne_zero {𝔸 : Type*} [AddCommMonoid 𝔸] (s p : ℕ)
    (G : (Fin (s + 1) → ℕ) → 𝔸) :
    (∑ q ∈ (finAntidiagonal (s + 1) p).filter (fun q => q (Fin.last s) ≠ 0), G q) =
      ∑ k ∈ range p, ∑ q ∈ finAntidiagonal s (p - (k + 1)),
        G (Fin.snoc q (k + 1)) := by
  rw [sum_filter, sum_finAntidiagonal_snoc, sum_range_succ']
  simp

/-- Split a sum over the antidiagonal into the last-coordinate zero slice and its complement. -/
lemma sum_finAntidiagonal_snoc_zero_add_filter {𝔸 : Type*} [AddCommMonoid 𝔸] (s p : ℕ)
    (G : (Fin (s + 1) → ℕ) → 𝔸) :
    (∑ q ∈ finAntidiagonal (s + 1) p, G q) =
      (∑ q ∈ finAntidiagonal s p, G (Fin.snoc q 0)) +
        ∑ q ∈ (finAntidiagonal (s + 1) p).filter (fun q => q (Fin.last s) ≠ 0), G q := by
  rw [sum_finAntidiagonal_filter_last_ne_zero, sum_finAntidiagonal_snoc, sum_range_succ',
    Nat.sub_zero, add_comm]

/-- The inverse factorial coefficient of a snoc'd multiplicity factors as `j!⁻¹ · ∏qᵢ!⁻¹`. -/
lemma factorial_inv_snoc {s : ℕ} (q : Fin s → ℕ) (j : ℕ) :
    (Nat.factorial j : ℝ)⁻¹ * (∏ i : Fin s, (Nat.factorial (q i) : ℝ))⁻¹ =
      (∏ i : Fin (s + 1), (Nat.factorial ((Fin.snoc q j : Fin (s + 1) → ℕ) i) : ℝ))⁻¹ := by
  rw [← mul_inv, mul_comm (Nat.factorial j : ℝ) (∏ i : Fin s, (Nat.factorial (q i) : ℝ)),
    Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Reindexing the double sum over `{(j, i) | j < p, i < p - j}` (equivalently `i + j < p`)
to the sum over `{(m, i) | m < p, i ≤ m}` via `m = i + j`. -/
lemma sum_range_add_antidiagonal {𝔸 : Type*} [AddCommMonoid 𝔸] (p : ℕ) (f : ℕ → ℕ → 𝔸) :
    (∑ j ∈ range p, ∑ i ∈ range (p - j), f i j) =
      ∑ m ∈ range p, ∑ i ∈ range (m + 1), f i (m - i) := by
  rw [← sum_range_diag_flip p (fun j i => f i j)]
  refine sum_congr rfl fun m _ => ?_
  simpa only [Nat.sum_antidiagonal_eq_sum_range_succ_mk, Prod.swap_prod_mk, Nat.succ_eq_add_one]
    using (Nat.sum_antidiagonal_swap (n := m) (f := fun q => f q.1 q.2))

/-- Reindexing `j ↦ p - j - 1` over the antidiagonal fibers: the sum over `j < p` of the
`Fin.snoc q (p - j)`-fiber equals the sum over `k < p` of the `Fin.snoc q (k + 1)`-fiber. -/
lemma sum_range_finAntidiagonal_reflect {s p : ℕ} {𝔸 : Type*} [AddCommMonoid 𝔸]
    (G : (Fin (s + 1) → ℕ) → 𝔸) :
    (∑ j ∈ range p, ∑ q ∈ finAntidiagonal s j, G (Fin.snoc q (p - j))) =
      ∑ k ∈ range p, ∑ q ∈ finAntidiagonal s (p - (k + 1)), G (Fin.snoc q (k + 1)) := by
  refine Eq.trans ?_ (sum_range_reflect _ p)
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [show p - 1 - j + 1 = p - j by lia, Nat.sub_sub_self hj'.le]

end TrotterError
