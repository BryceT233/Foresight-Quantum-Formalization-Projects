/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ExponentialConjugation
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Commutator.Basic

/-!
# Commutator expansion of a multi-layer conjugation

The multi-layer commutator formula of arXiv:1912.08854 expands conjugation by a product of
exponentials into a polynomial in time and an operator-valued integral remainder.

## Main definitions

* `TrotterError.multiConj` conjugates an operator by the ordered exponentials.
* `TrotterError.conjCoeff` is a multinomial-weighted coefficient of the expansion.
* `TrotterError.commutatorRemainder` sums the integral remainders from all layers.

## Main results

* `TrotterError.commutatorExpansion_conj` gives the exact expansion through degrees below `p`.
-/

@[expose] public section

open scoped RealScalar

namespace TrotterError

open NormedSpace MeasureTheory Finset
open TrotterError.List
open scoped ContDiff algebraMap

/-! ### Multi-layer conjugation `thm:comm_exp_conj` -/

/-- The multi-layer conjugation `e^{τA_{s-1}}⋯e^{τA₀} B e^{-τA₀}⋯e^{-τA_{s-1}}`, where
`A ⟨0⟩` is innermost (the paper's `A₁`, applied first) and `A ⟨s-1⟩` is outermost (the paper's
`A_s`). -/
noncomputable def multiConj {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {s : ℕ} (A : Fin s → 𝔸) (B : 𝔸) (τ : ℝ) : 𝔸 :=
  (List.ofFn (fun i : Fin s => exp (τ • A i))).reverse.prod * B *
    (List.ofFn (fun i : Fin s => exp (-τ • A i))).prod

/-- The scalar kernel in the remainder integral for multiplicities `q`. -/
noncomputable def commutatorRemainderWeight {j : ℕ} (q : Fin (j + 1) → ℕ) (t u : ℝ) : ℝ :=
  (t - u) ^ (q (Fin.last j) - 1) * t ^ (∑ i : Fin j, q i.castSucc) /
    ((Nat.factorial (q (Fin.last j) - 1) : ℝ) * ∏ i : Fin j, (Nat.factorial (q i.castSucc) : ℝ))

/-- The single `(j, q)` summand of `commutatorRemainder`. -/
@[irreducible]
noncomputable def commutatorRemainderTerm {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {s : ℕ} (A : Fin s → 𝔸) (B : 𝔸) (τ : ℝ) (j : Fin s) (q : Fin (j + 1) → ℕ) : 𝔸 :=
  ((List.ofFn (fun i : Fin s => exp (τ • A i))).drop (j + 1)).reverse.prod *
    (∫ u in 0..τ, commutatorRemainderWeight q τ u •
      expSMulConj (A j) (adSequence (A ∘ Fin.castLE (Nat.succ_le_of_lt j.2)) q B) u) *
    ((List.ofFn (fun i : Fin s => exp (-τ • A i))).drop (j + 1)).prod

/-- The operator-valued remainder `𝒞(τ)` of `thm:comm_exp_conj` (theory.tex:229-235). The outer
sum runs over 0-based layer indices `j : Fin s` with `k := j + 1` the 1-based index of the paper,
so `A j` is `A_k`, the antidiagonal condition `q₁ + ⋯ + q_k = p` is `q ∈ finAntidiagonal (j + 1) p`
with `q (Fin.last j) = q_k`, and `q_k ≠ 0` is `q (Fin.last j) ≠ 0`. The `ad` sequence is
`adSequence (A ∘ Fin.castLE …) q B = ad_{A_k}^{q_k} ⋯ ad_{A₁}^{q₁}(B)`. -/
noncomputable def commutatorRemainder {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {s : ℕ} (A : Fin s → 𝔸) (B : 𝔸) (p : ℕ) (τ : ℝ) : 𝔸 :=
  ∑ j : Fin s, ∑ q ∈ (finAntidiagonal (j + 1) p).filter (fun q => q (Fin.last j) ≠ 0),
    commutatorRemainderTerm A B τ j q

/-- The `τ^j` coefficient of the multi-layer conjugation, as the multinomial-weighted sum
`Σ_{q ∈ finAntidiagonal s j} (∏ i, q_i!⁻¹) • adSequence A q B`. -/
noncomputable def conjCoeff {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]
    {s : ℕ} (A : Fin s → 𝔸) (B : 𝔸) (j : ℕ) : 𝔸 :=
  ∑ q ∈ finAntidiagonal s j,
    ((∏ i : Fin s, (Nat.factorial (q i) : ℝ))⁻¹ : ℝ) • adSequence A q B

/-! ### The expansion theorem `commutatorExpansion_conj` -/

/-- Peeling the outermost layer off `multiConj`:
`multiConj A B τ = e^{τA⟨s⟩} (multiConj (A∘castSucc) B τ) e^{-τA⟨s⟩}`. -/
lemma multiConj_succ {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {s : ℕ}
    (A : Fin (s + 1) → 𝔸) (B : 𝔸) (τ : ℝ) :
    multiConj A B τ =
      expSMulConj (A (Fin.last s)) (multiConj (fun i : Fin s => A i.castSucc) B τ) τ := by
  unfold multiConj expSMulConj
  have hleft : (List.ofFn (fun i : Fin (s + 1) => exp (τ • A i))).reverse.prod =
      exp (τ • A (Fin.last s)) *
        (List.ofFn (fun i : Fin s => exp (τ • A i.castSucc))).reverse.prod := by
    rw [List.ofFn_succ']
    simp only [List.concat_eq_append, List.reverse_concat', List.prod_cons]
  have hright : (List.ofFn (fun i : Fin (s + 1) => exp (-τ • A i))).prod =
      (List.ofFn (fun i : Fin s => exp (-τ • A i.castSucc))).prod *
        exp (-τ • A (Fin.last s)) := by
    rw [List.ofFn_succ']
    simp only [List.concat_eq_append, List.prod_append, List.prod_singleton]
  rw [hleft, hright]
  noncomm_ring

/-- One summand of the `(s+1)`-layer coefficient, rewritten through the outermost `ad` layer. -/
lemma conjCoeff_snoc_summand {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] {s : ℕ}
    (A : Fin (s + 1) → 𝔸) (B : 𝔸) (q : Fin s → ℕ) (j : ℕ) :
    (Nat.factorial j : ℝ)⁻¹ •
        adPow (A (Fin.last s)) j
          ((∏ i : Fin s, (Nat.factorial (q i) : ℝ))⁻¹ •
            adSequence (fun i : Fin s => A i.castSucc) q B) =
      ((∏ i : Fin (s + 1), (Nat.factorial ((Fin.snoc q j : Fin (s + 1) → ℕ) i) : ℝ))⁻¹ : ℝ) •
        adSequence A (Fin.snoc q j) B := by
  rw [(adPow (A (Fin.last s)) j).map_smul, ← mul_smul, adSequence_snoc, factorial_inv_snoc]

/-- The `m`-th coefficient of the `(s+1)`-layer expansion is obtained from the inner `s`-layer
coefficients by one further `ad` layer. -/
lemma conjCoeff_succ {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] {s : ℕ}
    (A : Fin (s + 1) → 𝔸) (B : 𝔸) (m : ℕ) :
    conjCoeff A B m = ∑ j ∈ range (m + 1),
      ((Nat.factorial j : ℝ)⁻¹ : ℝ) •
        adPow (A (Fin.last s)) j (conjCoeff (fun i : Fin s => A i.castSucc) B (m - j)) := by
  rw [conjCoeff, sum_finAntidiagonal_snoc]
  refine sum_congr rfl fun j _ => ?_
  rw [conjCoeff, map_sum, smul_sum]
  exact sum_congr rfl fun q _ => (conjCoeff_snoc_summand A B q j).symm

/-! ### Auxiliary algebra and reindexing lemmas for `commutatorExpansion_conj` -/

/-- Conjugation commutes with right multiplication by a central scalar:
`expSMulConj A (X * (r : 𝔸)) τ = expSMulConj A X τ * (r : 𝔸)`. -/
lemma expSMulConj_mul_cast {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A X : 𝔸) (r : ℝ) (τ : ℝ) :
    expSMulConj A (X * (r : 𝔸)) τ = expSMulConj A X τ * (r : 𝔸) := by
  simp only [← smul_eq_mul_right, expSMulConj_map_smul]

/-- Right multiplication by a central scalar `(c : 𝔸)` commutes with the interval integral. -/
lemma integral_mul_cast {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (F : ℝ → 𝔸) (c : ℝ)
    (τ : ℝ) :
    (∫ u in 0..τ, F u) * (c : 𝔸) = ∫ u in 0..τ, F u * (c : 𝔸) := by
  rw [← smul_eq_mul_right c (∫ u in 0..τ, F u), ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr_uIoo
  intro u _
  exact smul_eq_mul_right c (F u)

/-- The single-layer Taylor remainder term, weighted by `d⁻¹` and `τ^j`, rewritten as the
`commutatorRemainderTerm` integrand `((τ-u)^k * τ^j / (k! * d)) • expSMulConj A X u`. -/
lemma expSMulConj_taylor_remainder_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A X : 𝔸) (k j : ℕ) (d : ℝ) (τ : ℝ) :
    (d⁻¹ • (∫ u in 0..τ, expSMulConj A X (τ - u) * ((u ^ k / (Nat.factorial k : ℝ)) : 𝔸)))
        * (τ ^ j : 𝔸)
      = ∫ u in 0..τ, ((τ - u) ^ k * τ ^ j / ((Nat.factorial k : ℝ) * d)) •
          expSMulConj A X u := by
  have hsub : (∫ u in 0..τ, expSMulConj A X (τ - u) * ((u ^ k / (Nat.factorial k : ℝ)) : 𝔸)) =
        ∫ u in 0..τ, ((τ - u) ^ k / (Nat.factorial k : ℝ)) • expSMulConj A X u :=
    (integral_smul_eq_integral_mul_sub (fun u => expSMulConj A X u) k τ).symm
  rw [hsub, ← intervalIntegral.integral_smul, ← map_pow (algebraMap ℝ 𝔸) τ j,
    integral_mul_cast (fun u => d⁻¹ • (((τ - u) ^ k / (Nat.factorial k : ℝ)) •
      expSMulConj A X u)) (τ ^ j) τ]
  apply intervalIntegral.integral_congr_uIoo
  intro u _
  dsimp
  rw [← mul_smul, smul_mul_cast]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-! ### Structural lemmas for the induction step of `commutatorExpansion_conj` -/

/-- `Fin.castSucc` after `Fin.castLE` at a `Fin s` index agrees with `Fin.castLE` at the lifted
bound: restricting to the first `j + 1` layers coincides whether one first drops to the inner
`Fin s` sequence or works directly on `Fin (s + 1)`. -/
lemma comp_castSucc_castLE {s} {𝔸 : Type*} (A : Fin (s + 1) → 𝔸) (j : Fin s) :
    (fun i : Fin s => A i.castSucc) ∘ Fin.castLE (Nat.succ_le_of_lt j.2)
      = A ∘ Fin.castLE (Nat.succ_le_of_lt j.castSucc.2) := by
  funext i
  simp

/-- Conjugating an inner-layer remainder term by the outermost layer yields the corresponding
outer-layer remainder term at the same (inner) layer index. -/
lemma expSMulConj_commutatorRemainderTerm {s} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A : Fin (s + 1) → 𝔸) (B : 𝔸) (τ : ℝ) (j : Fin s) (q : Fin (j + 1) → ℕ) :
    expSMulConj (A (Fin.last s)) (commutatorRemainderTerm (fun i : Fin s => A i.castSucc) B τ j q) τ
      = commutatorRemainderTerm A B τ j.castSucc q := by
  unfold commutatorRemainderTerm expSMulConj
  let L_inner : 𝔸 :=
    ((List.ofFn (fun i : Fin s => exp (τ • A i.castSucc))).drop (j + 1)).reverse.prod
  let I_inner : 𝔸 := ∫ u in 0..τ, commutatorRemainderWeight q τ u •
    expSMulConj (A j.castSucc)
      (adSequence ((fun i : Fin s => A i.castSucc) ∘ Fin.castLE (Nat.succ_le_of_lt j.2)) q B) u
  let R_inner : 𝔸 := ((List.ofFn (fun i : Fin s => exp (-τ • A i.castSucc))).drop (j + 1)).prod
  let L_outer : 𝔸 :=
    ((List.ofFn (fun i : Fin (s + 1) => exp (τ • A i))).drop (j.castSucc + 1)).reverse.prod
  let I_outer : 𝔸 := ∫ u in 0..τ, commutatorRemainderWeight q τ u •
    expSMulConj (A j.castSucc)
      (adSequence (A ∘ Fin.castLE (Nat.succ_le_of_lt j.castSucc.2)) q B) u
  let R_outer : 𝔸 :=
    ((List.ofFn (fun i : Fin (s + 1) => exp (-τ • A i))).drop (j.castSucc + 1)).prod
  change exp (τ • A (Fin.last s)) * ((L_inner * I_inner) * R_inner) * exp (-τ • A (Fin.last s))
      = (L_outer * I_outer) * R_outer
  have hL : exp (τ • A (Fin.last s)) * L_inner = L_outer := by
    have hk : j + 1 ≤ s := Nat.succ_le_of_lt j.2
    dsimp [L_inner, L_outer]
    simpa using (ofFn_castSucc_drop_reverse_prod
      (f := fun i : Fin (s + 1) => exp (τ • A i)) (k := j + 1) hk)
  have hR : R_inner * exp (-τ • A (Fin.last s)) = R_outer := by
    have hk : j + 1 ≤ s := Nat.succ_le_of_lt j.2
    dsimp [R_inner, R_outer]
    simpa using (ofFn_castSucc_drop_prod (f := fun i : Fin (s + 1) => exp (-τ • A i))
      (k := j + 1) hk)
  have hI : I_inner = I_outer := by
    dsimp [I_inner, I_outer]
    apply intervalIntegral.integral_congr_uIoo
    intro u _
    simp [comp_castSucc_castLE A j]
  calc
    exp (τ • A (Fin.last s)) * ((L_inner * I_inner) * R_inner) * exp (-τ • A (Fin.last s))
        = (exp (τ • A (Fin.last s)) * L_inner) * I_inner *
            (R_inner * exp (-τ • A (Fin.last s))) := by
            noncomm_ring
    _ = (L_outer * I_outer) * R_outer := by rw [hL, hI, hR]

/-- Decomposing `commutatorRemainder` over `s + 1` layers into the inner remainder conjugated by the
outermost layer plus the outermost-layer remainder. -/
lemma commutatorRemainder_succ {s} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A : Fin (s + 1) → 𝔸) (B : 𝔸) (p : ℕ) (τ : ℝ) :
    commutatorRemainder A B p τ =
      expSMulConj (A (Fin.last s)) (commutatorRemainder (fun i : Fin s => A i.castSucc) B p τ) τ
        + ∑ q ∈ (finAntidiagonal (s + 1) p).filter (fun q => q (Fin.last s) ≠ 0),
            commutatorRemainderTerm A B τ (Fin.last s) q := by
  rw [commutatorRemainder, Fin.sum_univ_castSucc]
  congr 1
  · symm
    rw [commutatorRemainder, expSMulConj_map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [expSMulConj_map_sum]
    apply Finset.sum_congr rfl
    intro q hq
    exact expSMulConj_commutatorRemainderTerm A B τ j q

/-! ### Reassembly lemmas for the polynomial and remainder parts -/

/-- The polynomial part of the single-layer Taylor expansion reassembles, after reindexing by the
total degree, into `Σ_{m < p} conjCoeff A B m · τ^m`. -/
lemma conjCoeff_sum_of_taylor {s} {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]
    (A : Fin (s + 1) → 𝔸) (B : 𝔸) (p : ℕ) (τ : ℝ) :
    (∑ j ∈ range p,
        (∑ i ∈ range (p - j), (Nat.factorial i : ℝ)⁻¹ •
          (adPow (A (Fin.last s)) i (conjCoeff (fun i : Fin s => A i.castSucc) B j)) * (τ ^ i : 𝔸))
          * (τ ^ j : 𝔸))
      = ∑ m ∈ range p, conjCoeff A B m * (τ ^ m : 𝔸) := by
  simp_rw [sum_mul, mul_assoc, ← pow_add]
  rw [sum_range_add_antidiagonal p (fun i j =>
    (Nat.factorial i : ℝ)⁻¹ •
      adPow (A (Fin.last s)) i (conjCoeff (fun i : Fin s => A i.castSucc) B j) *
        (τ ^ (i + j) : 𝔸))]
  refine sum_congr rfl fun m _ => ?_
  rw [conjCoeff_succ A B m, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

/-- The outermost-layer (`j = Fin.last s`) remainder term, written as the smul-integral of the
conjugated `adPow A' (k + 1)` applied to the inner `adSequence`. -/
lemma commutatorRemainderTerm_last {s} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A : Fin (s + 1) → 𝔸) (B : 𝔸) (τ : ℝ) (q : Fin s → ℕ) (m : ℕ) :
    commutatorRemainderTerm A B τ (Fin.last s) (Fin.snoc q m) =
      ∫ u in 0..τ, (((τ - u) ^ (m - 1) * τ ^ (∑ i : Fin s, q i) /
          ((Nat.factorial (m - 1) : ℝ) * ∏ i : Fin s, (Nat.factorial (q i) : ℝ)))) •
        expSMulConj (A (Fin.last s))
          (adPow (A (Fin.last s)) m (adSequence (fun i : Fin s => A i.castSucc) q B)) u := by
  have drop_all (f : Fin (s + 1) → 𝔸) : (List.ofFn f).drop (Fin.last s + 1) = [] :=
    List.drop_eq_nil_of_le (by simp)
  rw [commutatorRemainderTerm, drop_all, drop_all]
  simp [commutatorRemainderWeight, adSequence_snoc]

/-- The single `j`-th Taylor remainder of the outermost conjugation, expanded over the
`finAntidiagonal s j` fibers and matched against the outermost-layer `commutatorRemainderTerm`s. -/
lemma expSMulConj_taylor_remainder_conjCoeff {s} {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A : Fin (s + 1) → 𝔸) (B : 𝔸) (p j : ℕ) (τ : ℝ) :
    (∫ u in 0..τ, expSMulConj (A (Fin.last s))
        (adPow (A (Fin.last s)) (p - j) (conjCoeff (fun i : Fin s => A i.castSucc) B j)) (τ - u) *
        ((u ^ (p - j - 1) / (Nat.factorial (p - j - 1) : ℝ)) : 𝔸)) * (τ ^ j : 𝔸)
      = ∑ q ∈ finAntidiagonal s j,
          commutatorRemainderTerm A B τ (Fin.last s) (Fin.snoc q (p - j)) := by
  simp only [conjCoeff, map_sum, map_smul, expSMulConj_map_sum, expSMulConj_map_smul,
    sum_mul, smul_mul_assoc]
  rw [intervalIntegral.integral_finsetSum, sum_mul]
  · refine sum_congr rfl fun q hq => ?_
    rw [intervalIntegral.integral_smul, expSMulConj_taylor_remainder_smul,
      commutatorRemainderTerm_last, mem_finAntidiagonal.mp hq]
  · intro q _
    apply Continuous.intervalIntegrable
    simp only [← smul_eq_mul_right]
    refine continuous_const.smul (Continuous.smul (by fun_prop) ?_)
    exact (continuous_expSMulConj _ _).comp (continuous_const.sub continuous_id)

/-- Summing the single-layer Taylor remainders over `j < p` and reindexing by the antidiagonal
fiber gives the outermost-layer part of `commutatorRemainder`. -/
lemma taylor_remainder_sum {s} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    (A : Fin (s + 1) → 𝔸) (B : 𝔸) (p : ℕ) (τ : ℝ) :
    (∑ j ∈ range p,
        (∫ u in 0..τ, expSMulConj (A (Fin.last s))
          (adPow (A (Fin.last s)) (p - j) (conjCoeff (fun i : Fin s => A i.castSucc) B j)) (τ - u) *
          ((u ^ (p - j - 1) / (Nat.factorial (p - j - 1) : ℝ)) : 𝔸)) * (τ ^ j : 𝔸))
      = ∑ q ∈ (finAntidiagonal (s + 1) p).filter (fun q => q (Fin.last s) ≠ 0),
          commutatorRemainderTerm A B τ (Fin.last s) q := by
  rw [sum_finAntidiagonal_filter_last_ne_zero, ← sum_range_finAntidiagonal_reflect]
  exact sum_congr rfl fun j _ => expSMulConj_taylor_remainder_conjCoeff A B p j τ

/-- The single-layer Taylor expansion of `expSMulConj A' (Σ_{j<p} C_j · τ^j) τ`, split into the
reassembled polynomial `Σ_{m<p} conjCoeff A B m · τ^m` plus the outermost-layer remainder. -/
lemma expSMulConj_taylor_poly {s} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    (A : Fin (s + 1) → 𝔸) (B : 𝔸) (p : ℕ) (τ : ℝ) :
    expSMulConj (A (Fin.last s))
        (∑ j ∈ range p, conjCoeff (fun i : Fin s => A i.castSucc) B j * (τ ^ j : 𝔸)) τ
      = (∑ m ∈ range p, conjCoeff A B m * (τ ^ m : 𝔸))
        + ∑ q ∈ (finAntidiagonal (s + 1) p).filter (fun q => q (Fin.last s) ≠ 0),
            commutatorRemainderTerm A B τ (Fin.last s) q := by
  rw [expSMulConj_map_sum, ← conjCoeff_sum_of_taylor, ← taylor_remainder_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hpj : 1 ≤ p - j := Nat.sub_pos_of_lt (mem_range.mp hj)
  rw [← map_pow (algebraMap ℝ 𝔸) τ j, expSMulConj_mul_cast,
    expSMulConj_taylor _ _ (p - j) τ hpj, add_mul]

/-- `thm:comm_exp_conj` (theory.tex:222-236): the multi-layer conjugation expands as
`multiConj A B τ = Σ_{j < p} conjCoeff A B j · τ^j + commutatorRemainder A B p τ`,
where the `conjCoeff A B j` are the operators `C_j` independent of `τ`. -/
theorem commutatorExpansion_conj {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] {s : ℕ} (A : Fin s → 𝔸) (B : 𝔸)
    (p : ℕ) (τ : ℝ) (hp : 1 ≤ p) :
    multiConj A B τ =
      (∑ j ∈ Finset.range p, conjCoeff A B j * (τ ^ j : 𝔸)) + commutatorRemainder A B p τ := by
  induction s with
  | zero =>
      rw [sum_eq_single_of_mem 0 (mem_range.mpr hp)]
      · simp [multiConj, commutatorRemainder, conjCoeff, finAntidiagonal_zero, adSequence]
      · intro j _ hj
        simp [conjCoeff, finAntidiagonal_zero, hj]
  | succ s ih =>
      rw [multiConj_succ A B τ, ih (fun i : Fin s => A i.castSucc), expSMulConj_map_add,
        expSMulConj_taylor_poly A B p τ, commutatorRemainder_succ A B p τ]
      abel

end TrotterError
