/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.RandomUnitary

/-!
# Independent paths of a random unitary channel

Labels in a path are indexed in execution order, so its last unitary acts on the left.
-/

@[expose] public section

open scoped BigOperators

namespace Qudit.QuantumChannel

noncomputable section

variable {H : Qudit} {ι : Type*}

/-- The unitary executed along a path indexed in chronological order. -/
def unitaryPath (U : ι → unitary (Operator H)) {n : ℕ} (ω : Fin n → ι) :
    unitary (Operator H) :=
  (List.ofFn fun k => U (ω k)).reverse.prod

/-- The operator of a path is the product of its operators in reverse execution order. -/
lemma coe_unitaryPath (U : ι → unitary (Operator H)) {n : ℕ} (ω : Fin n → ι) :
    (unitaryPath U ω).val = (List.ofFn fun k => (U (ω k)).val).reverse.prod := by
  simp only [unitaryPath, SubmonoidClass.coe_list_prod, List.map_reverse, List.map_ofFn,
    Function.comp_def]

/-- Appending a label multiplies its unitary on the left. -/
lemma unitaryPath_snoc (U : ι → unitary (Operator H)) {n : ℕ} (ω : Fin n → ι) (i : ι) :
    unitaryPath U (Fin.snoc ω i) = U i * unitaryPath U ω := by
  unfold unitaryPath
  rw [List.ofFn_succ', List.concat_eq_append]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.prod_cons]

variable [Fintype ι]

/-- Repeated independent draws expand as a mixture over all ordered paths, with product weights. -/
theorem toSuperoperator_randomUnitaryOfDistribution_pow (p : Convexity.StdSimplex ℝ ι)
    (U : ι → unitary (Operator H)) (n : ℕ) :
    (randomUnitaryOfDistribution p U).toSuperoperator ^ n =
      ∑ ω : Fin n → ι, ((∏ k, p.weights (ω k) : ℝ) : ℂ) •
        (ofUnitary (unitaryPath U ω)).toSuperoperator := by
  classical
  induction n with
  | zero =>
    simp only [pow_zero, Finset.univ_unique, Finset.univ_eq_empty, Finset.prod_empty,
      Complex.ofReal_one, one_smul, Finset.sum_singleton]
    exact (Superoperator.conjugate_id H).symm
  | succ n ih =>
    let paths : Convexity.StdSimplex ℝ (Fin n → ι) := .ofWeights (fun ω => ∏ k, p.weights (ω k))
      (fun ω => Finset.prod_nonneg fun k _ => p.weights_nonneg (ω k))
      (by simp [← Fintype.sum_pow, p.total_of_fintype])
    change _ = ∑ ω, (paths.weights ω : ℂ) • (ofUnitary (unitaryPath U ω)).toSuperoperator at ih
    rw [← toSuperoperator_randomUnitaryOfDistribution paths (unitaryPath U)] at ih
    rw [pow_succ', ih, ← (Fin.snocEquiv (fun _ : Fin (n + 1) => ι)).sum_comp,
      Fintype.sum_prod_type]
    change ((randomUnitaryOfDistribution p U).comp
      (randomUnitaryOfDistribution paths (unitaryPath U))).toSuperoperator = _
    simpa only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      unitaryPath_snoc, paths, Convexity.StdSimplex.weights_ofWeights,
      mul_comm (p.weights _) (∏ _, _)] using
      (toSuperoperator_comp_randomUnitaryOfDistribution paths (unitaryPath U) p U)

/-- Independent paths expressed in terms of normalized weights. -/
theorem toSuperoperator_randomUnitary_pow (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (U : ι → unitary (Operator H)) (n : ℕ) :
    (randomUnitary p hp hs U).toSuperoperator ^ n =
      ∑ ω : Fin n → ι, ((∏ k, p (ω k) : ℝ) : ℂ) •
        (ofUnitary (unitaryPath U ω)).toSuperoperator :=
  toSuperoperator_randomUnitaryOfDistribution_pow (.ofWeights p hp hs) U n

end

end Qudit.QuantumChannel
