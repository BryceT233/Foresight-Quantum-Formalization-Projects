/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-
leanprover-community/physlib @ 75b21373e4186e9ba004fcd09d7dc6b23001565c
QuantumInfo/ClassicalInfo/Entropy.lean: entropy as an expectation, uniform and binary
distributions, and invariance under equality of the multiset of probabilities.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Entropy.Basic
public import FQFP.CQM.Qudit.Classical.NegLog
public import FQFP.CQM.Qudit.Classical.RandomVariable
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Classical entropy on finite registers

The multiset of outcome probabilities determines Shannon entropy. For a two-symbol
register, the probability of the first outcome alone determines the entropy.
-/

@[expose] public noncomputable section

open scoped ENNReal

namespace Convexity.StdSimplex

/-- Information in nats of observing one symbol, infinite when the symbol has zero weight. -/
def informationContent {I : Type*} (p : StdSimplex ℝ I) (i : I) : ℝ≥0∞ :=
  unitInterval.negLog ⟨p.weights i, p.weights_nonneg i, p.weights_apply_le_one i⟩

/-- Independent observations contribute additively to the information of their joint outcome. -/
theorem informationContent_prod {I J : Type*} [Fintype I] [Fintype J]
    (p : StdSimplex ℝ I) (q : StdSimplex ℝ J) (i : I) (j : J) :
    (p.prod q).informationContent (i, j) = p.informationContent i + q.informationContent j :=
  unitInterval.negLog_mul ⟨p.weights i, p.weights_nonneg i, p.weights_apply_le_one i⟩
    ⟨q.weights j, q.weights_nonneg j, q.weights_apply_le_one j⟩

/-- Shannon entropy is the mean information content. Zero-weight symbols contribute zero
even though their information content is infinite. -/
theorem ofReal_shannonEntropy_eq_sum_informationContent {I : Type*} [Fintype I]
    (p : StdSimplex ℝ I) :
    ENNReal.ofReal p.shannonEntropy =
      ∑ i, ENNReal.ofReal (p.weights i) * p.informationContent i := by
  rw [shannonEntropy, ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    Real.negMulLog_nonneg (p.weights_nonneg i) (p.weights_apply_le_one i))]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p.weights i = 0
  · simp [h]
  · have hp : (⟨p.weights i, p.weights_nonneg i, p.weights_apply_le_one i⟩ : unitInterval) ≠ 0 :=
      fun hz => h (congrArg Subtype.val hz)
    rw [informationContent, unitInterval.negLog_of_ne_zero hp,
      ← ENNReal.ofReal_mul (p.weights_nonneg i)]
    simp [Real.negMulLog]

/-- Shannon entropy is the expected negative logarithm of the observed symbol's probability. -/
theorem shannonEntropy_eq_expectation {I : Type*} [Fintype I] (p : StdSimplex ℝ I) :
    p.shannonEntropy =
      (Qudit.ClassicalRandomVariable.mk p (fun i => -Real.log (p.weights i))).expectation := by
  rw [Qudit.ClassicalRandomVariable.expectation_eq_sum]
  exact p.shannonEntropy_eq_sum_mul_neg_log

/-- Extending an alphabet by zero-probability symbols preserves Shannon entropy. -/
theorem shannonEntropy_map_of_injective {I J : Type*} [Fintype I] [Fintype J]
    (p : StdSimplex ℝ I) {f : I → J} (hf : Function.Injective f) :
    (p.map f).shannonEntropy = p.shannonEntropy := by
  symm
  apply Fintype.sum_of_injective f hf
  · intro j hj
    rw [p.weights_map_of_notMem_range hj, Real.negMulLog_zero]
  · intro i
    rw [p.weights_map_of_injective hf]

/-- Uniform sampling attains the logarithmic alphabet-size bound. -/
theorem shannonEntropy_uniform (I : Type*) [Fintype I] [Nonempty I] :
    (uniform I).shannonEntropy = Real.log (Fintype.card I) :=
  shannonEntropy_eq_log_card_of_uniform _ weights_uniform

/-- Shannon entropy adds for independent symbols, including symbols of zero probability. -/
theorem shannonEntropy_prod {I J : Type*} [Fintype I] [Fintype J]
    (p : StdSimplex ℝ I) (q : StdSimplex ℝ J) :
    (p.prod q).shannonEntropy = p.shannonEntropy + q.shannonEntropy := by
  simp only [shannonEntropy, Fintype.sum_prod_type, weights_prod, Real.negMulLog_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, total_of_fintype, one_mul]

/-- Distributions on different alphabets with the same multiset of weights have equal entropy. -/
theorem shannonEntropy_eq_of_multiset_eq {I J : Type*} [Fintype I] [Fintype J]
    (p : StdSimplex ℝ I) (q : StdSimplex ℝ J)
    (h : Finset.univ.val.map p.weights = Finset.univ.val.map q.weights) :
    p.shannonEntropy = q.shannonEntropy := by
  simpa only [shannonEntropy, Finset.sum, Multiset.map_map, Function.comp_def] using
    congrArg (fun s : Multiset ℝ => (s.map Real.negMulLog).sum) h

/-- The Shannon entropy of any binary distribution is the binary entropy of its first weight. -/
theorem shannonEntropy_fin_two (p : StdSimplex ℝ (Fin 2)) :
    p.shannonEntropy = Real.binEntropy (p.weights 0) := by
  have h := p.total_of_fintype
  rw [Fin.sum_univ_two] at h
  rw [shannonEntropy, Fin.sum_univ_two, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show p.weights 1 = 1 - p.weights 0 by linarith]

end Convexity.StdSimplex

namespace Qudit.Density

/-- A classical mixture of two orthogonal basis states has binary von Neumann entropy. -/
theorem vonNeumannEntropy_mix_ofBasis_fin_two {H : Qudit}
    (b : OrthonormalBasis (Fin 2) ℂ H.state) (p : Convexity.StdSimplex ℝ (Fin 2)) :
    (Ensemble.ofPure p (UnitState.ofBasis b)).mix.vonNeumannEntropy =
      Real.binEntropy (p.weights 0) := by
  rw [vonNeumannEntropy_mix_ofBasis, p.shannonEntropy_fin_two]

end Qudit.Density
