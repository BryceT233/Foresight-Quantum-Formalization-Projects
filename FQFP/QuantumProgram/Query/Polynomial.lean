/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/BitOracleQueryCircuit.lean: bitFlipPerm and bitOracle become
bitPermutation and bitOracle.
AxQM/Concrete/MethodOfPolynomials.lean and AxQM/Postulates/API/BitOracleAmplitudePoly.lean:
polyQueryState and exists_polynomial_queryState_amplitude become amplitude_polynomial
and complex_amplitude_polynomial.
Induction on real linear functionals gives both quadratures and real acceptance polynomials.
We use TauCeti's Boolean cube and multilinearization.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Query.Basic
public import TauCeti.Combinatorics.BooleanFunction.Degree
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Algebra.MvPolynomial.Degrees

/-! # The polynomial method for bit queries (Nielsen and Chuang, §6.7, Eqs. 6.58–6.61) -/

@[expose] public noncomputable section

open Qudit MvPolynomial TauCeti

namespace QuantumProgram.Query

variable {H : Qudit} {ι W : Type} [Fintype ι] [Fintype W]

/-- XOR one input bit into the answer register, leaving the workspace alone. -/
def bitPermutation (W : Type) (x : ι → Bool) : Equiv.Perm (ι × Bool × W) :=
  let f (j : ι × Bool × W) := (j.1, xor j.2.1 (x j.1), j.2.2)
  have h : Function.Involutive f := by
    rintro ⟨i, a, w⟩
    cases a <;> cases e : x i <;> simp [f, e]
  ⟨f, f, h, h⟩

variable (b : OrthonormalBasis (ι × Bool × W) ℂ H.state)

/-- The unitary bit oracle in the chosen address, answer and workspace basis. -/
def bitOracle (x : ι → Bool) : H.state ≃ₗᵢ[ℂ] H.state := b.equiv b (bitPermutation W x)

/-- The oracle acts by the specified reversible Boolean update on each basis vector. -/
theorem bitOracle_basis (x : ι → Bool) (i : ι) (a : Bool) (w : W) :
    bitOracle b x (b (i, a, w)) = b (i, xor a (x i), w) :=
  b.equiv_apply_basis _ _ _

variable (ψ : UnitState H) (U : ℕ → H.state ≃ₗᵢ[ℂ] H.state)

/-- Each real linear component of an amplitude is a polynomial of degree at most k.
The same polynomial works on the entire Boolean cube. -/
theorem amplitude_polynomial (k : ℕ) (j : ι × Bool × W) (L : ℂ →ₗ[ℝ] ℝ) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ k ∧ ∀ x : ι → Bool,
      eval (bit x) p = L (inner ℂ (b j) (run ψ U (bitOracle b x) k).val) := by
  induction k generalizing j L with
  | zero =>
    exact ⟨C (L (inner ℂ (b j) ψ.val)), (totalDegree_C _).le, fun _ => eval_C _⟩
  | succ k ih =>
    let coeff (l : ι × Bool × W) (a : Bool) :=
      inner ℂ (b j) (U k (b (l.1, xor l.2.1 a, l.2.2)))
    choose p hp he using fun (l : ι × Bool × W) (a : Bool) =>
      ih l (L.comp (LinearMap.mul ℝ ℂ (coeff l a)))
    refine ⟨∑ l, (p l false + X l.1 * (p l true - p l false)), ?_, fun x => ?_⟩
    · refine totalDegree_finsetSum_le fun l _ =>
        (totalDegree_add _ _).trans (max_le ((hp l false).trans (Nat.le_succ _))
          ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_X, add_comm]
      exact Nat.add_le_add_right ((totalDegree_sub _ _).trans (max_le (hp l true) (hp l false))) _
    · rw [run_succ, bitOracle, OrthonormalBasis.equiv_apply, map_sum, map_sum, inner_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_add, map_mul, map_sub, eval_X, map_smul, inner_smul_right,
        OrthonormalBasis.repr_apply_apply, mul_comm (inner ℂ (b l) _)]
      rw [show bitPermutation W x l = (l.1, xor l.2.1 (x l.1), l.2.2) from rfl]
      cases e : x l.1 <;> simp [he, e, coeff, bitOracle]

/-- The full complex amplitude has a single degree-k witness on all Boolean inputs.
The real and imaginary parts are obtained from the same real-linear induction. -/
theorem complex_amplitude_polynomial (k : ℕ) (j : ι × Bool × W) :
    ∃ p : MvPolynomial ι ℂ, p.totalDegree ≤ k ∧ ∀ x : ι → Bool,
      eval (fun i => if x i then 1 else 0) p =
        inner ℂ (b j) (run ψ U (bitOracle b x) k).val := by
  obtain ⟨p, hp, ep⟩ := amplitude_polynomial b ψ U k j Complex.reLm
  obtain ⟨q, hq, eq⟩ := amplitude_polynomial b ψ U k j Complex.imLm
  let f := Complex.ofRealHom
  refine ⟨MvPolynomial.map f p + MvPolynomial.map f q * C Complex.I,
    (totalDegree_add _ _).trans (max_le ((totalDegree_map_le _ _).trans hp)
      ((totalDegree_mul _ _).trans ?_)), fun x => ?_⟩
  · rw [totalDegree_C, add_zero]
    exact (totalDegree_map_le _ _).trans hq
  · have hx : (fun i => if x i then (1 : ℂ) else 0) = f ∘ bit x := by
      funext i
      cases h : x i <;> simp [h]
    rw [hx, map_add, map_mul, eval_C, eval_map, eval_map, ← eval₂_comp, ← eval₂_comp, ep, eq]
    exact Complex.re_add_im _

/-- Every event has a real multilinear probability polynomial of degree at most 2k. -/
theorem probability_polynomial (k : ℕ) (A : Finset (ι × Bool × W)) :
    ∃ p ∈ restrictDegree ι ℝ 1, totalDegree p ≤ 2 * k ∧ ∀ x : ι → Bool,
      eval (bit x) p = ∑ j ∈ A, (POVM.ofBasis b).probability
        (Density.pure (run ψ U (bitOracle b x) k)) j := by
  choose p hp ep using fun j => amplitude_polynomial b ψ U k j Complex.reLm
  choose q hq eq using fun j => amplitude_polynomial b ψ U k j Complex.imLm
  obtain ⟨r, hr, hd, he⟩ := exists_mem_restrictDegree_totalDegree_le_eval_bit_eq
    (∑ j ∈ A, (p j ^ 2 + q j ^ 2))
  refine ⟨r, hr, hd.trans ?_, fun x => ?_⟩
  · exact totalDegree_finsetSum_le fun j _ => (totalDegree_add _ _).trans (max_le
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hp j)))
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hq j))))
  · rw [he, map_sum]
    simp only [map_add, map_pow, ep, eq, POVM.probability_ofBasis_pure, Complex.sq_norm,
      Complex.normSq_apply, ← sq]
    rfl

/-- Exact evaluation of a Boolean function needs at least half its exact degree in queries. -/
theorem exactDegree_le_twice_queries (k : ℕ) (A : Finset (ι × Bool × W))
    (f : (ι → Bool) → Bool) (h : ∀ x, (∑ j ∈ A, (POVM.ofBasis b).probability
      (Density.pure (run ψ U (bitOracle b x) k)) j) = if f x then 1 else 0) :
    exactDegree f ≤ 2 * k := by
  obtain ⟨p, _, hp, he⟩ := probability_polynomial b ψ U k A
  exact exactDegree_le_iff.mpr ⟨p, hp, exactlyRepresents_iff.mpr fun x =>
    (he x).trans (h x)⟩

end QuantumProgram.Query
