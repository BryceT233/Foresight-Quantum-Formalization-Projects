/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Lie.BCH.Associative.Terms
public import FQFP.Algebra.Word.PositivePower
public import FQFP.RingTheory.PowerSeries.Noncommutative.Coefficients
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Homogeneous terms in the Dynkin/Ree formula

Write `z = a + b` and let `T_k` be the degree-`k` part of `y = exp a * exp b - 1`. The Dynkin/Ree
form of `log (exp a * exp b)` expresses the degree-`k` part of `log (1 + y)` through the `y_j`, and
the *pure identity* of degree `k` says that this expression agrees with the explicit word formula of
`FQFP.Algebra.Lie.BCH.Associative.Terms`:

    ½·W_k + ⅓·(y³)_k - ¼·(y⁴)_k + … ± (1/k)·z^k - bch⟨k⟩Term = 0.

The identities in `DynkinReeQuintic.lean` through `DynkinReeOctic.lean` use the same ring
expressions for `z` and `T₂, …, T₈`. The table `bchTTable` encodes their coefficients.
Evaluation recovers each ring expression from its table.

## Main definitions and results

* `FQFP.BCH.bchTTable` stores the homogeneous coefficients of the exponential product through degree
  eight.
* `FQFP.BCH.quintic_pure_identity_cleared` proves the degree-four cancellation over an arbitrary
  ring.
* `FQFP.BCH.quintic_pure_identity` gives the corresponding rationally scaled identity.

## Elaboration of the homogeneous pieces

With six to nine nested `let` bindings in the statement, the cost of `isDefEq` and `whnf`
grows superlinearly before tactics run. Each identity uses the same `def` for a given piece,
such as `T₂`.

## Integer coefficient certificates

The Dynkin/Ree expression has rational coefficients `1/2, 1/3, …`, and `ℚ` has no kernel reduction,
so a coefficient comparison over `ℚ` can only be driven by `norm_num`, one small expression at a
time. `FQFP.Algebra.Word.Table` uses integer certificates: a degree-`d` table stores
`coefficientScale ^ d` times its rational coefficients, with `coefficientScale = 210`.
The kernel can reduce this integer arithmetic. The lemmas `eval_bchTTable_*` recover the
degree-`k` part of `y` from the integer coefficients in `bchTTable`.

## Provenance

Ported from `Lean-BCH/BCH/SmallSDischarge.lean` (`BCH/SmallSDischarge.lean:37-786`): the source
states each identity inline as a `let` chain over an arbitrary `RCLike 𝕂`. The statements here are
the same identities with the pieces named and the scalar interface narrowed to `ℚ`. The range covers
degrees 4–8; the degree-eight identity is proved in `DynkinReeOctic.lean`.
`quintic_pure_identity_cleared` is the degree-4 cancellation multiplied through by `24`.
It is proved directly over a bare `Ring` using natural-number scalars, whereas `eval` requires
`[Algebra ℚ 𝔸]`. Its rationally scaled companion is `quintic_pure_identity`.
-/

@[expose] public section

namespace FQFP.BCH

open WordTable

variable {𝔸 : Type*}

/-- A zero certificate for a nonzero rational multiple of a BCH expression
also certifies the original expression after clearing denominators. -/
theorem eq_zero_of_eval_eq_smul [Ring 𝔸] [Algebra ℚ 𝔸] {letters : Fin 2 → 𝔸}
    {t : Table (Fin 2)} {q : ℚ} {x : 𝔸}
    (he : eval coefficientScale letters t = q • x)
    (hz : eval coefficientScale letters t = 0) (hq : q ≠ 0) : x = 0 :=
  (smul_eq_zero.mp (he.symm.trans hz)).resolve_left hq

/-! ### The graded pieces of `y = exp a * exp b - 1`

The degree-five through degree-eight identities reuse each `T_n` in place of six local
`let`-bound expansions per identity. -/

/-- The degree-1 part of `y = exp a * exp b - 1`, i.e. `z = a + b`.

The definition only requires `Add`. -/
def bchZ {𝔸 : Type*} [Add 𝔸] (a b : 𝔸) : 𝔸 := a + b

/-- The degree-2 part `T₂` of `y = exp a * exp b - 1`. -/
def bchT2 {𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸] (a b : 𝔸) : 𝔸 :=
  a * b + (2 : ℚ)⁻¹ • a ^ 2 + (2 : ℚ)⁻¹ • b ^ 2

/-- The degree-3 part `T₃` of `y = exp a * exp b - 1`. -/
def bchT3 {𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸] (a b : 𝔸) : 𝔸 :=
  (6 : ℚ)⁻¹ • a ^ 3 + (2 : ℚ)⁻¹ • (a ^ 2 * b) + (2 : ℚ)⁻¹ • (a * b ^ 2) +
    (6 : ℚ)⁻¹ • b ^ 3

/-- The degree-4 part `T₄` of `y = exp a * exp b - 1`. -/
def bchT4 {𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸] (a b : 𝔸) : 𝔸 :=
  (24 : ℚ)⁻¹ • a ^ 4 + (6 : ℚ)⁻¹ • (a ^ 3 * b) + (4 : ℚ)⁻¹ • (a ^ 2 * b ^ 2) +
    (6 : ℚ)⁻¹ • (a * b ^ 3) + (24 : ℚ)⁻¹ • b ^ 4

/-- The degree-5 part `T₅` of `y = exp a * exp b - 1`. -/
def bchT5 {𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸] (a b : 𝔸) : 𝔸 :=
  (120 : ℚ)⁻¹ • a ^ 5 + (24 : ℚ)⁻¹ • (a ^ 4 * b) + (12 : ℚ)⁻¹ • (a ^ 3 * b ^ 2) +
    (12 : ℚ)⁻¹ • (a ^ 2 * b ^ 3) + (24 : ℚ)⁻¹ • (a * b ^ 4) + (120 : ℚ)⁻¹ • b ^ 5

/-- The degree-6 part `T₆` of `y = exp a * exp b - 1`. -/
def bchT6 {𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸] (a b : 𝔸) : 𝔸 :=
  (720 : ℚ)⁻¹ • (a ^ 6) + (120 : ℚ)⁻¹ • (a ^ 5 * b) + (48 : ℚ)⁻¹ • (a ^ 4 * b ^ 2) +
    (36 : ℚ)⁻¹ • (a ^ 3 * b ^ 3) + (48 : ℚ)⁻¹ • (a ^ 2 * b ^ 4) + (120 : ℚ)⁻¹ • (a * b ^ 5) +
    (720 : ℚ)⁻¹ • (b ^ 6)

/-- The degree-7 part `T₇` of `y = exp a * exp b - 1`. -/
def bchT7 {𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸] (a b : 𝔸) : 𝔸 :=
  (5040 : ℚ)⁻¹ • (a ^ 7) + (720 : ℚ)⁻¹ • (a ^ 6 * b) + (240 : ℚ)⁻¹ • (a ^ 5 * b ^ 2) +
    (144 : ℚ)⁻¹ • (a ^ 4 * b ^ 3) + (144 : ℚ)⁻¹ • (a ^ 3 * b ^ 4) + (240 : ℚ)⁻¹ • (a ^ 2 * b ^ 5) +
    (720 : ℚ)⁻¹ • (a * b ^ 6) + (5040 : ℚ)⁻¹ • (b ^ 7)

/-- The degree-8 part `T₈` of `y = exp a * exp b - 1`. -/
def bchT8 {𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸] (a b : 𝔸) : 𝔸 :=
  (40320 : ℚ)⁻¹ • a ^ 8 + (5040 : ℚ)⁻¹ • (a ^ 7 * b) +
    (1440 : ℚ)⁻¹ • (a ^ 6 * b ^ 2) + (720 : ℚ)⁻¹ • (a ^ 5 * b ^ 3) +
    (576 : ℚ)⁻¹ • (a ^ 4 * b ^ 4) + (720 : ℚ)⁻¹ • (a ^ 3 * b ^ 5) +
    (1440 : ℚ)⁻¹ • (a ^ 2 * b ^ 6) + (5040 : ℚ)⁻¹ • (a * b ^ 7) +
    (40320 : ℚ)⁻¹ • b ^ 8

/-! ### The table of `y`

A table stores the paper's rational coefficients cleared by `coefficientScale ^ k`,
where `coefficientScale = 210`, so its coefficients are integers. The rational coefficients
`1/2, 1/3, …` of the Dynkin/Ree form are cleared by multiplying the identity by `lcm(1, …, d)`.
The evaluation lemmas below discharge the powers of `coefficientScale`. -/

/-- **The degree-`k` part of `y = exp a * exp b - 1`**, as a table: the words `aⁿb^(k−n)` with
coefficient `coefficientScale ^ k / (n! (k−n)!)`, i.e. the paper's `1/(n!(k−n)!)`
cleared by `coefficientScale ^ k`. The stored degrees are `1` through `8`;
the table is empty outside that range. -/
def bchTTable (k : ℕ) : WordTable.Table (Fin 2) :=
  if 0 < k ∧ k ≤ 8 then
    List.ofFn fun j : Fin (k + 1) ↦
      (List.replicate (k - j) 0 ++ List.replicate j 1, coeff k j)
  else []
where
  /-- The cleared integer coefficient of the word with `j` trailing copies of `b`. -/
  coeff (k j : ℕ) : ℤ := coefficientScale.num ^ k / ((k - j).factorial * j.factorial : ℕ)

private lemma eval_bchTTable_eq_sum {A : Type*} [Semiring A] [Algebra ℚ A] (a b : A) {k : ℕ}
    (hk : 0 < k ∧ k ≤ 8) :
    eval coefficientScale ![a, b] (bchTTable k) = ∑ j ∈ Finset.range (k + 1),
      (((k - j).factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹) • (a ^ (k - j) * b ^ j) := by
  have hcoeff : ∀ n : Fin 9, ∀ j : Fin (n.val + 1),
      (bchTTable.coeff n j : ℚ) / coefficientScale ^ n.val =
        ((n.val - j).factorial : ℚ)⁻¹ * (j.val.factorial : ℚ)⁻¹ := by decide +kernel
  rw [bchTTable, ite_eq_left hk, ← Fin.sum_univ_eq_sum_range]
  simp only [eval, List.map_ofFn, List.sum_ofFn, Function.comp_apply, List.length_append,
    List.length_replicate, List.map_append, List.map_replicate, List.prod_append,
    List.prod_replicate]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt), hcoeff ⟨k, by lia⟩ j]
  rfl

/-- Evaluating a stored degree gives the homogeneous term of the exponential product. -/
lemma eval_bchTTable {A : Type*} [Semiring A] [Algebra ℚ A] (a b : A) {k : ℕ}
    (hk : 0 < k ∧ k ≤ 8) :
    eval coefficientScale ![a, b] (bchTTable k) = expMulTerm a b k := by
  rw [eval_bchTTable_eq_sum a b hk, expMulTerm, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Prod.swap, smul_mul_smul_comm]

/-- **The degree-1 table evaluates to `z = a + b`.** -/
lemma eval_bchTTable_one {𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸] (a b : 𝔸) :
    eval coefficientScale ![a, b] (bchTTable 1) = bchZ a b := by
  rw [eval_bchTTable a b (by decide)]
  exact FQFP.expMulTerm_one a b

/-- **The degree-2 table evaluates to `T₂`.** -/
lemma eval_bchTTable_two {𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸] (a b : 𝔸) :
    eval coefficientScale ![a, b] (bchTTable 2) = bchT2 a b := by
  rw [eval_bchTTable a b (by decide)]
  exact FQFP.expMulTerm_two a b

/-- **The degree-3 table evaluates to `T₃`.** -/
lemma eval_bchTTable_three {𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸] (a b : 𝔸) :
    eval coefficientScale ![a, b] (bchTTable 3) = bchT3 a b := by
  rw [eval_bchTTable_eq_sum a b (by decide)]
  norm_num [Finset.sum_range_succ, Nat.factorial, bchT3]

/-- **The degree-4 table evaluates to `T₄`.** -/
lemma eval_bchTTable_four {𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸] (a b : 𝔸) :
    eval coefficientScale ![a, b] (bchTTable 4) = bchT4 a b := by
  rw [eval_bchTTable_eq_sum a b (by decide)]
  norm_num [Finset.sum_range_succ, Nat.factorial, bchT4]

/-- **The degree-5 table evaluates to `T₅`.** -/
lemma eval_bchTTable_five {𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸] (a b : 𝔸) :
    eval coefficientScale ![a, b] (bchTTable 5) = bchT5 a b := by
  rw [eval_bchTTable_eq_sum a b (by decide)]
  norm_num [Finset.sum_range_succ, Nat.factorial, bchT5]

/-- **The degree-6 table evaluates to `T₆`.** -/
lemma eval_bchTTable_six {𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸] (a b : 𝔸) :
    eval coefficientScale ![a, b] (bchTTable 6) = bchT6 a b := by
  rw [eval_bchTTable_eq_sum a b (by decide)]
  norm_num [Finset.sum_range_succ, Nat.factorial, bchT6]

/-- **The degree-7 table evaluates to `T₇`.** -/
lemma eval_bchTTable_seven {𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸] (a b : 𝔸) :
    eval coefficientScale ![a, b] (bchTTable 7) = bchT7 a b := by
  rw [eval_bchTTable_eq_sum a b (by decide)]
  norm_num [Finset.sum_range_succ, Nat.factorial, bchT7]

/-- The degree-8 table evaluates to `T₈`. -/
lemma eval_bchTTable_eight {𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸] (a b : 𝔸) :
    eval coefficientScale ![a, b] (bchTTable 8) = bchT8 a b := by
  rw [eval_bchTTable_eq_sum a b (by decide)]
  norm_num [Finset.sum_range_succ, Nat.factorial, bchT8]

/-! ### Powers of the homogeneous components -/

/-- The named homogeneous components stored in the BCH exponential-product table. -/
def bchExpComponent {A : Type*} [Semiring A] [Algebra ℚ A] (a b : A) : ℕ → A
  | 1 => bchZ a b
  | 2 => bchT2 a b
  | 3 => bchT3 a b
  | 4 => bchT4 a b
  | 5 => bchT5 a b
  | 6 => bchT6 a b
  | 7 => bchT7 a b
  | 8 => bchT8 a b
  | _ => 0

/-- Fold the written terms from the left so the generated polynomials reduce to
their usual expanded expressions. The empty list contributes the neutral element. -/
def bchPowerComponent.foldTerms {α : Type*} (op : α → α → α) (empty : α) : List α → α
  | [] => empty
  | x :: xs => xs.foldl op x

open bchPowerComponent (foldTerms)

/-- The sum of the ordered products contributing to the degree-`n` part of the `k`th
power of the stored exponential-product components. -/
def bchPowerComponent {A : Type*} [Semiring A] [Algebra ℚ A] (a b : A) (k n : ℕ) : A :=
  foldTerms (· + ·) 0 ((positiveCompositions k n).map fun w ↦
    foldTerms (· * ·) 1 (w.map (bchExpComponent a b)))

private lemma foldTerms_prod {A : Type*} [Monoid A] (l : List A) :
    foldTerms (· * ·) 1 l = l.prod := by
  cases l <;> simp [foldTerms, List.prod_eq_foldl]

private lemma foldTerms_sum {A : Type*} [AddMonoid A] (l : List A) :
    foldTerms (· + ·) 0 l = l.sum := by
  cases l <;> simp [foldTerms, List.sum_eq_foldl]

/-- Concatenate the product tables in the given order of compositions. -/
def bchCompositionTable (parts : List (List ℕ)) : WordTable.Table (Fin 2) :=
  parts.flatMap fun w ↦ foldTerms mul unit (w.map bchTTable)

/-- The word table for a power of the stored homogeneous components, in composition order. -/
def bchPowerTable (k n : ℕ) : WordTable.Table (Fin 2) :=
  bchCompositionTable (positiveCompositions k n)

private lemma eval_bchTTable_eq_component {A : Type*} [Semiring A] [Algebra ℚ A]
    (a b : A) (i : ℕ) :
    eval coefficientScale ![a, b] (bchTTable i) = bchExpComponent a b i := by
  match i with
  | 0 => rfl
  | 1 => exact eval_bchTTable_one a b
  | 2 => exact eval_bchTTable_two a b
  | 3 => exact eval_bchTTable_three a b
  | 4 => exact eval_bchTTable_four a b
  | 5 => exact eval_bchTTable_five a b
  | 6 => exact eval_bchTTable_six a b
  | 7 => exact eval_bchTTable_seven a b
  | 8 => exact eval_bchTTable_eight a b
  | j + 9 => simp [bchTTable, bchExpComponent, eval_nil]

/-- In the stored positive degrees the named component is the exponential-product coefficient. -/
lemma bchExpComponent_eq_expMulTerm {A : Type*} [Semiring A] [Algebra ℚ A] (a b : A) {n : ℕ}
    (hn : 0 < n ∧ n ≤ 8) : bchExpComponent a b n = expMulTerm a b n :=
  (eval_bchTTable_eq_component a b n).symm.trans (eval_bchTTable a b hn)

private lemma eval_foldTerms {A : Type*} [Semiring A] [Algebra ℚ A]
    (s : ℚ) (x : Fin 2 → A) (ts : List (WordTable.Table (Fin 2))) :
    eval s x (foldTerms mul unit ts) = (ts.map (eval s x)).prod := by
  cases ts with
  | nil => exact eval_unit _ _
  | cons t ts =>
    rw [← foldTerms_prod, List.map_cons]
    exact (List.foldl_map_hom (g := eval s x) (f := mul) (a := t) (l := ts)
      (fun _ _ ↦ (eval_mul s x _ _).symm)).symm

/-- Each row product evaluates to the corresponding product of homogeneous components. -/
lemma eval_bchCompositionTable {A : Type*} [Semiring A] [Algebra ℚ A] (a b : A)
    (parts : List (List ℕ)) : eval coefficientScale ![a, b] (bchCompositionTable parts) =
      foldTerms (· + ·) 0 (parts.map fun w ↦
        foldTerms (· * ·) 1 (w.map (bchExpComponent a b))) := by
  rw [bchCompositionTable, eval_eq_coeffWordTable, CoeffWordTable.eval_flatMap]
  simp only [← eval_eq_coeffWordTable, eval_foldTerms, List.map_map, Function.comp_def,
    eval_bchTTable_eq_component, foldTerms_sum, foldTerms_prod]

/-- Evaluation sends the integer power table to the sum of its homogeneous products. -/
lemma eval_bchPowerTable {A : Type*} [Semiring A] [Algebra ℚ A] (a b : A) (k n : ℕ) :
    eval coefficientScale ![a, b] (bchPowerTable k n) = bchPowerComponent a b k n :=
  eval_bchCompositionTable a b (positiveCompositions k n)

/-- Reordering the compositions leaves the evaluated power table unchanged. -/
lemma eval_bchCompositionTable_of_perm {A : Type*} [Semiring A] [Algebra ℚ A] (a b : A)
    {parts : List (List ℕ)} {k n : ℕ} (h : parts.Perm (positiveCompositions k n)) :
    eval coefficientScale ![a, b] (bchCompositionTable parts) = bchPowerComponent a b k n := by
  simp only [eval_bchCompositionTable, bchPowerComponent, foldTerms_sum]
  exact (h.map _).sum_eq

/-- Through degree eight the stored components give the actual exponential power coefficient. -/
lemma bchPowerComponent_eq_positivePowerCoeff {A : Type*} [Semiring A] [Algebra ℚ A]
    (a b : A) (k n : ℕ) (hn : n ≤ 8) :
    bchPowerComponent a b k n = positivePowerCoeff (expMulTerm a b) k n := by
  simp only [bchPowerComponent, foldTerms_sum, foldTerms_prod, sum_positiveCompositions]
  exact positivePowerCoeff_congr _ _ n (fun i hi hin ↦
    bchExpComponent_eq_expMulTerm a b ⟨hi, hin.trans hn⟩) k

/-- The degree-`n` table of `2y - y²` for the stored exponential-product components. -/
def bchWTable (n : ℕ) : WordTable.Table (Fin 2) :=
  smul 2 (bchTTable n) ++ smul (-1) (bchPowerTable 2 n)

/-- Evaluating the degree-`n` table of `2y - y²` separates the linear and quadratic terms. -/
lemma eval_bchWTable {A : Type*} [Ring A] [Algebra ℚ A] (a b : A) (n : ℕ) :
    eval coefficientScale ![a, b] (bchWTable n) =
      2 • bchExpComponent a b n - bchPowerComponent a b 2 n := by
  simp [bchWTable, eval_append, eval_smul, eval_bchPowerTable, eval_bchTTable_eq_component,
    sub_eq_add_neg, two_smul]

/-! ### Degree 4: the cancellation behind `bchQuarticTerm`

Multiplying the degree-four identity by `24` clears its denominators. The resulting
`Nat` scalars let `noncomm_ring` prove the identity over a `Ring`. The table proofs at
higher degrees use `eval`, which requires `[Algebra ℚ 𝔸]`. -/

/-- **The degree-4 pure identity, with the denominators cleared**: 24 times

    Y₄ - ½(Y₁Y₃ + Y₂² + Y₃Y₁) + ⅓(Y₁²Y₂ + Y₁Y₂Y₁ + Y₂Y₁²) - ¼Y₁⁴ + C₄

is zero, where `z = a + b` and `U = 2ab + a² + b² = 2Y₂`. Stated over a bare `Ring` (the scalar is
`Nat`-valued, so no `ℚ` is needed) and proved by `noncomm_ring`. -/
theorem quintic_pure_identity_cleared [Ring 𝔸] (a b : 𝔸) :
    (a ^ 4 + 4 • (a ^ 3 * b) + 6 • (a ^ 2 * b ^ 2) + 4 • (a * b ^ 3) + b ^ 4) -
    2 • ((a + b) * (a ^ 3 + 3 • (a ^ 2 * b) + 3 • (a * b ^ 2) + b ^ 3) +
         (a ^ 3 + 3 • (a ^ 2 * b) + 3 • (a * b ^ 2) + b ^ 3) * (a + b)) -
    3 • ((2 • (a * b) + a ^ 2 + b ^ 2) * (2 • (a * b) + a ^ 2 + b ^ 2)) +
    4 • ((a + b) ^ 2 * (2 • (a * b) + a ^ 2 + b ^ 2) +
         (a + b) * (2 • (a * b) + a ^ 2 + b ^ 2) * (a + b) +
         (2 • (a * b) + a ^ 2 + b ^ 2) * (a + b) ^ 2) -
    6 • (a + b) ^ 4 +
    (b * (a * (a * b - b * a) - (a * b - b * a) * a) -
     (a * (a * b - b * a) - (a * b - b * a) * a) * b) = 0 := by
  noncomm_ring

/-- **The degree-4 pure identity**, with the `ℚ` scalars of the Dynkin/Ree form: the degree-4 part
of `½y² - ⅓y³ + ¼y⁴` written out in `z` and `T₂`, `T₃`, `T₄`, minus `bchQuarticTerm a b`, is zero.

This is the `ℚ`-scaled companion of `quintic_pure_identity_cleared` (multiply by `24`). -/
theorem quintic_pure_identity [Ring 𝔸] [Algebra ℚ 𝔸] (a b : 𝔸) :
    (24 : ℚ)⁻¹ • a ^ 4 + (24 : ℚ)⁻¹ • b ^ 4 +
    (6 : ℚ)⁻¹ • (a * b ^ 3) + (6 : ℚ)⁻¹ • (a ^ 3 * b) +
    (4 : ℚ)⁻¹ • (a ^ 2 * b ^ 2) -
    (2 : ℚ)⁻¹ • ((a + b) * ((6 : ℚ)⁻¹ • a ^ 3 + (6 : ℚ)⁻¹ • b ^ 3 +
        (2 : ℚ)⁻¹ • (a * b ^ 2) + (2 : ℚ)⁻¹ • (a ^ 2 * b)) +
      ((6 : ℚ)⁻¹ • a ^ 3 + (6 : ℚ)⁻¹ • b ^ 3 +
        (2 : ℚ)⁻¹ • (a * b ^ 2) + (2 : ℚ)⁻¹ • (a ^ 2 * b)) * (a + b)) -
    (2 : ℚ)⁻¹ • (a * b + (2 : ℚ)⁻¹ • a ^ 2 + (2 : ℚ)⁻¹ • b ^ 2) ^ 2 +
    (3 : ℚ)⁻¹ • ((a + b) ^ 2 * (a * b + (2 : ℚ)⁻¹ • a ^ 2 + (2 : ℚ)⁻¹ • b ^ 2) +
      (a + b) * (a * b + (2 : ℚ)⁻¹ • a ^ 2 + (2 : ℚ)⁻¹ • b ^ 2) * (a + b) +
      (a * b + (2 : ℚ)⁻¹ • a ^ 2 + (2 : ℚ)⁻¹ • b ^ 2) * (a + b) ^ 2) -
    (4 : ℚ)⁻¹ • (a + b) ^ 4 - bchQuarticTerm a b = 0 := by
  unfold bchQuarticTerm
  simp only [pow_succ, pow_zero, one_mul, ← mul_assoc, mul_add, Algebra.mul_smul_comm, add_mul,
    smul_add, Algebra.smul_mul_assoc, smul_smul, mul_sub, sub_mul, smul_sub, neg_sub]
  module

end FQFP.BCH
