/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Word.Basic
public import FQFP.RingTheory.PowerSeries.Noncommutative.ExponentialListCoefficients
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

/-!
# Coefficients of labeled exponential products

Evaluating the homogeneous exponential-list coefficients in the free monoid algebra
retains every generator label. Forgetting the order of the letters takes these
coefficients to the commutative monoid algebra on multiplicity profiles.
-/

@[expose] public noncomputable section

open Finset

namespace FQFP

/-- In a commutative algebra, exponential-list coefficients depend only on the sum. -/
lemma expListTerm_eq_inv_factorial_smul_sum_pow {B : Type*} [CommRing B] [Algebra ℚ B]
    (l : List B) (n : ℕ) :
    expListTerm l n = (n.factorial : ℚ)⁻¹ • l.sum ^ n := by
  induction l generalizing n with
  | nil => by_cases hn : n = 0 <;> simp [expListTerm, hn, zero_pow]
  | cons a l ih =>
    simp only [expListTerm, List.sum_cons, ih, smul_mul_smul_comm]
    rw [(Commute.all a l.sum).add_pow' n, smul_sum]
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro i hi
    have hin : i ≤ n := by simpa using mem_range.mp hi
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    rw [Nat.cast_choose ℚ hin]
    field_simp

namespace WordCoefficient

variable {α β : Type*}

/-- The monomial of a single labeled generator. -/
def letter (a : α) : MonoidAlgebra ℝ (FreeMonoid α) :=
  MonoidAlgebra.single (FreeMonoid.of a) 1

/-- The degree-`s` word coefficients for an ordered list of labels and real weights. -/
def expTerm (l : List (α × ℝ)) (s : ℕ) : MonoidAlgebra ℝ (FreeMonoid α) :=
  expListTerm (l.map fun a => a.2 • letter a.1) s

/-- The coefficients of the exponential of a constant-weight sum of all letters. -/
def uniformTerm [Fintype α] (q : ℝ) (s : ℕ) : MonoidAlgebra ℝ (FreeMonoid α) :=
  (q ^ s / s.factorial) • (∑ a : α, letter a) ^ s

/-- Discard word order while retaining every multiplicity. -/
def multiplicities : FreeMonoid α →* Multiplicative (Multiset α) where
  toFun w := Multiplicative.ofAdd (w.toList : Multiset α)
  map_one' := rfl
  map_mul' w v := by
    change (↑(w.toList ++ v.toList) : Multiset α) = ↑w.toList + ↑v.toList
    simp

/-- Forget the order of the words in a coefficient sum. -/
def forgetOrder : MonoidAlgebra ℝ (FreeMonoid α) →ₐ[ℝ]
    MonoidAlgebra ℝ (Multiplicative (Multiset α)) :=
  MonoidAlgebra.mapDomainAlgHom ℝ ℝ multiplicities

/-- Relabel all letters through a function. -/
def relabel (f : α → β) : MonoidAlgebra ℝ (FreeMonoid α) →ₐ[ℝ]
    MonoidAlgebra ℝ (FreeMonoid β) :=
  MonoidAlgebra.mapDomainAlgHom ℝ ℝ (FreeMonoid.map f)

@[simp] lemma relabel_letter (f : α → β) (a : α) :
    relabel f (letter a) = letter (f a) := by
  simp [relabel, letter]

/-- Relabeling commutes with the exponential-list coefficient construction. -/
lemma relabel_expTerm (f : α → β) (l : List (α × ℝ)) (s : ℕ) :
    relabel f (expTerm l s) = expTerm (l.map fun a => (f a.1, a.2)) s := by
  rw [expTerm, ← AlgHom.restrictScalars_apply (R := ℚ) (relabel f), map_expListTerm]
  simp [expTerm, List.map_map, Function.comp_def]

/-- Relabeling by an equivalence sends each coefficient to the corresponding new word. -/
lemma coeff_relabel (e : α ≃ β) (p : MonoidAlgebra ℝ (FreeMonoid α)) (w : FreeMonoid α) :
    (relabel e p).coeff (FreeMonoid.map e w) = p.coeff w := by
  change p.coeff.mapDomain (FreeMonoid.map e) (FreeMonoid.map e w) = _
  exact Finsupp.mapDomain_apply_of_injective (FreeMonoid.freeMonoidCongr e).injective _ _

/-- Evaluation at operators respects the original ordered exponential-list coefficients. -/
lemma eval_expTerm {B : Type*} [Ring B] [Algebra ℝ B] [Algebra ℚ B] [IsScalarTower ℚ ℝ B]
    (H : α → B) (l : List (α × ℝ)) (s : ℕ) :
    MonoidAlgebra.lift ℝ B (FreeMonoid α) (FreeMonoid.lift H) (expTerm l s) =
      expListTerm (l.map fun a => a.2 • H a.1) s := by
  rw [expTerm, ← AlgHom.restrictScalars_apply (R := ℚ)
    (MonoidAlgebra.lift ℝ B (FreeMonoid α) (FreeMonoid.lift H)), map_expListTerm]
  simp [letter, List.map_map, Function.comp_def]

/-- Evaluating a uniform coefficient gives the factorial-weighted power of the sum. -/
lemma eval_uniformTerm {B : Type*} [Ring B] [Algebra ℝ B] [Fintype α]
    (H : α → B) (q : ℝ) (s : ℕ) :
    MonoidAlgebra.lift ℝ B (FreeMonoid α) (FreeMonoid.lift H) (uniformTerm q s) =
      (q ^ s / s.factorial) • (∑ a, H a) ^ s := by
  simp [uniformTerm, letter, map_pow, map_sum]

/-- Forgetting order reduces an exponential list to the power of the sum of its letters. -/
lemma forgetOrder_expTerm (l : List (α × ℝ)) (s : ℕ) :
    forgetOrder (expTerm l s) =
      (s.factorial : ℝ)⁻¹ • (l.map fun a => a.2 • forgetOrder (letter a.1)).sum ^ s := by
  rw [expTerm, ← AlgHom.restrictScalars_apply (R := ℚ) forgetOrder, map_expListTerm,
    expListTerm_eq_inv_factorial_smul_sum_pow]
  simp [List.map_map, Function.comp_def, ← Rat.cast_smul_eq_qsmul ℝ]

private lemma prod_map_letter (l : List α) :
    (l.map letter).prod = MonoidAlgebra.single (FreeMonoid.ofList l) 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih, letter, MonoidAlgebra.single_mul_single,
      one_mul, FreeMonoid.ofList_cons]

/-- The degree-`s` uniform coefficients are a sum over all words of length `s`. -/
lemma uniformTerm_eq_sum [Fintype α] (q : ℝ) (s : ℕ) :
    uniformTerm (α := α) q s =
      ∑ w : Fin s → α, MonoidAlgebra.single (FreeMonoid.ofList (List.ofFn w))
        (q ^ s / s.factorial) := by
  classical
  have h := (MultilinearMap.mkPiAlgebraFin ℝ s (MonoidAlgebra ℝ (FreeMonoid α))).map_sum
    (fun (_ : Fin s) (a : α) => letter a)
  simp only [MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate] at h
  rw [uniformTerm, h, smul_sum]
  apply sum_congr rfl
  intro w _
  rw [← Function.comp_def, ← List.map_ofFn, prod_map_letter]
  simp

private lemma expTerm_cons (a : α) (q : ℝ) (l : List (α × ℝ)) (n : ℕ) :
    expTerm ((a, q) :: l) n =
      ∑ ij ∈ antidiagonal n,
        MonoidAlgebra.single (FreeMonoid.of a ^ ij.1) (q ^ ij.1 / ij.1.factorial) *
          expTerm l ij.2 := by
  simp only [expTerm, List.map_cons, expListTerm, smul_pow, letter, MonoidAlgebra.single_pow,
    one_pow, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_natCast, smul_smul]
  apply sum_congr rfl
  intro i _
  simp [div_eq_inv_mul]

private lemma abs_coeff_single_mul_le {r c : ℝ} {a w : FreeMonoid α}
    {p Q : MonoidAlgebra ℝ (FreeMonoid α)} (hr : |r| ≤ c) (h : ∀ v, |p.coeff v| ≤ Q.coeff v) :
    |(MonoidAlgebra.single a r * p).coeff w| ≤ (MonoidAlgebra.single a c * Q).coeff w := by
  by_cases hw : ∃ v, a * v = w
  · obtain ⟨v, rfl⟩ := hw
    rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff v (fun _ _ => mul_left_cancel_iff),
      MonoidAlgebra.coeff_single_mul_eq_mul_coeff v (fun _ _ => mul_left_cancel_iff),
      abs_mul]
    exact mul_le_mul hr (h v) (abs_nonneg _) ((abs_nonneg _).trans hr)
  · simp [MonoidAlgebra.coeff_single_mul_of_forall_mul_ne, not_exists.mp hw]

/-- Replacing each weight bounded in modulus by one dominates each word coefficient. -/
lemma abs_coeff_expTerm_le (l : List (α × ℝ)) (hl : ∀ a ∈ l, |a.2| ≤ 1)
    (n : ℕ) (w : FreeMonoid α) :
    |(expTerm l n).coeff w| ≤ (expTerm (l.map fun a => (a.1, 1)) n).coeff w := by
  induction l generalizing n w with
  | nil =>
    classical
    by_cases hn : n = 0
    · have h : (1 : MonoidAlgebra ℝ (FreeMonoid α)) = MonoidAlgebra.single 1 1 := rfl
      simp only [hn, expTerm, List.map_nil, expListTerm_zero, h, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      split_ifs <;> simp
    · simp [expTerm, expListTerm, hn]
  | cons a l ih =>
    obtain ⟨a, q⟩ := a
    have hq := hl (a, q) (List.mem_cons_self ..)
    have ht (x : α × ℝ) (hx : x ∈ l) : |x.2| ≤ 1 := hl x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, expTerm_cons, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro i _
    have hpow : |q ^ i.1| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hq
    apply abs_coeff_single_mul_le ?_ (ih ht i.2)
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ i.1.factorial by positivity), one_pow]
    exact div_le_div_of_nonneg_right hpow (by positivity)

end WordCoefficient

end FQFP
