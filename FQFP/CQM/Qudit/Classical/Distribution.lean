/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-
leanprover-community/physlib @ 75b21373e4186e9ba004fcd09d7dc6b23001565c
QuantumInfo/ClassicalInfo/Distribution.lean: uniform, binary and product distributions,
point masses, relabeling, and extension by zero to a larger alphabet.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.Geometry.Convex.StdSimplex
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Classical probability distributions

Uniform and independent distributions use real weights. Pushing a distribution forward
along an injection extends it by zero. Along a bijection this gives an equivalence.
-/

@[expose] public noncomputable section

namespace Convexity.StdSimplex

variable {I J : Type*}

/-- Extending an alphabet preserves the weights of its original symbols. -/
theorem weights_map_of_injective (p : StdSimplex ℝ I) {f : I → J} (hf : Function.Injective f)
    (i : I) : (p.map f).weights (f i) = p.weights i :=
  Finsupp.mapDomain_apply_of_injective hf _ _

/-- Symbols outside the image receive zero probability under a pushforward. -/
theorem weights_map_of_notMem_range (p : StdSimplex ℝ I) {f : I → J} {j : J}
    (hj : j ∉ Set.range f) : (p.map f).weights j = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hj

/-- Relabeling the alphabet induces an equivalence on its distributions. -/
def mapEquiv (e : I ≃ J) : StdSimplex ℝ I ≃ StdSimplex ℝ J where
  toFun := map e
  invFun := map e.symm
  left_inv p := by rw [← map_comp, Equiv.symm_comp_self, map_id]
  right_inv q := by rw [← map_comp, Equiv.self_comp_symm, map_id]

/-- The weight of a relabeled symbol is the weight of its preimage. -/
theorem weights_mapEquiv (e : I ≃ J) (p : StdSimplex ℝ I) (j : J) :
    (mapEquiv e p).weights j = p.weights (e.symm j) :=
  Finsupp.mapDomain_equiv_apply _ _

/-- A probability-one outcome determines the entire distribution. -/
theorem eq_single_of_weights_eq_one (p : StdSimplex ℝ I) {i : I}
    (hi : p.weights i = 1) : p = single i := by
  classical
  have hmem : i ∈ p.weights.support := Finsupp.mem_support_iff.mpr (by simp [hi])
  have h := p.total
  rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hmem, hi, add_eq_left] at h
  apply support_weights_eq_singleton.mp
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨hmem, fun j hj => ?_⟩
  by_contra hji
  exact Finsupp.mem_support_iff.mp hj <|
    (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => p.weights_nonneg a)).mp h j
      (Finset.mem_erase.mpr ⟨hji, hj⟩)

/-- The uniform distribution on a nonempty finite alphabet. -/
def uniform (I : Type*) [Fintype I] [Nonempty I] : StdSimplex ℝ I :=
  ofWeights (fun _ => (Fintype.card I : ℝ)⁻¹) (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (by simp [Fintype.card_ne_zero])

/-- Each outcome of a uniform distribution has the reciprocal cardinality as its weight. -/
@[simp] theorem weights_uniform [Fintype I] [Nonempty I] (i : I) :
    (uniform I).weights i = (Fintype.card I : ℝ)⁻¹ := rfl

/-- Binary distribution with probability `t` of symbol zero. -/
def coin (t : Set.Icc (0 : ℝ) 1) : StdSimplex ℝ (Fin 2) :=
  duple 0 1 t.property.1 (sub_nonneg.mpr t.property.2) (add_sub_cancel ..)

@[simp] theorem weights_coin_zero (t : Set.Icc (0 : ℝ) 1) : (coin t).weights 0 = t := by
  simp [coin]

@[simp] theorem weights_coin_one (t : Set.Icc (0 : ℝ) 1) : (coin t).weights 1 = 1 - t := by
  simp [coin]

/-- Every binary distribution is uniquely determined by the probability of zero. -/
theorem coin_eq_iff (t : Set.Icc (0 : ℝ) 1) (p : StdSimplex ℝ (Fin 2)) :
    coin t = p ↔ (t : ℝ) = p.weights 0 := by
  constructor
  · rintro rfl
    exact (weights_coin_zero t).symm
  · intro h
    ext i
    fin_cases i
    · exact (weights_coin_zero t).trans h
    · change (coin t).weights 1 = p.weights 1
      rw [weights_coin_one, h]
      exact sub_eq_iff_eq_add.mpr (by rw [add_comm, p.total_fin_two])

variable [Fintype I] [Fintype J]

/-- Joint distribution of two independent symbols. -/
def prod (p : StdSimplex ℝ I) (q : StdSimplex ℝ J) : StdSimplex ℝ (I × J) :=
  ofWeights (fun x => p.weights x.1 * q.weights x.2)
    (fun x => mul_nonneg (p.weights_nonneg x.1) (q.weights_nonneg x.2))
    (by simp [Fintype.sum_prod_type, ← Finset.mul_sum])

/-- Probabilities multiply for independent symbols. -/
@[simp] theorem weights_prod (p : StdSimplex ℝ I) (q : StdSimplex ℝ J) (x : I × J) :
    (p.prod q).weights x = p.weights x.1 * q.weights x.2 := rfl

/-- The first marginal of an independent pair recovers the first distribution. -/
@[simp] theorem map_fst_prod (p : StdSimplex ℝ I) (q : StdSimplex ℝ J) :
    (p.prod q).map Prod.fst = p := by
  classical
  ext i
  simp [weights_map, Finsupp.mapDomain_apply, Finsupp.sum_fintype, Finsupp.single_apply,
    Fintype.sum_prod_type, ← Finset.mul_sum]

/-- The second marginal of an independent pair recovers the second distribution. -/
@[simp] theorem map_snd_prod (p : StdSimplex ℝ I) (q : StdSimplex ℝ J) :
    (p.prod q).map Prod.snd = q := by
  classical
  ext j
  simp [weights_map, Finsupp.mapDomain_apply, Finsupp.sum_fintype, Finsupp.single_apply,
    Fintype.sum_prod_type, ← Finset.sum_mul]

end Convexity.StdSimplex
