/-
Copyright (c) 2026 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-
Physlib reference for the sandwiched divergence and its trace functional.
leanprover-community/physlib @ adccea9195c7c347a5f8cde1ddf6874f89ea6a9a
QuantumInfo/Entropy/Relative.lean
QuantumInfo/Entropy/DPI.lean
-/

/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg, Leonardo A. Lessa, Rodolfo R. Soldati
-/

/-
leanprover-community/physlib @ 101e93cf91f0304f5ab9bfbfdec6cebcc031f7cd
QuantumInfo/ResourceTheory/HypothesisTesting.lean: the classical Rényi sum used in
the measurement converse, stated here for any common eigenbasis.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Entropy.Relative
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sandwiched Rényi relative entropy

For order `α > 1` put `s = 1 - 1/α`. The sandwich is
`σ^(-s/2) ρ σ^(-s/2)`, with negative powers taken on the support of the reference.
The trace functional sums the `α`-powers of its eigenvalues, including multiplicities.
-/

@[expose] public section

open CategoryTheory DaggerCategory
open scoped BigOperators

namespace Qudit

noncomputable section

variable {H K : Qudit}

namespace Density

/-- The positive operator obtained by sandwiching the source between two spectral powers
of the reference. The exponent on each side is `-s/2`. -/
def renyiSandwich (ρ σ : Density H) (s : ℝ) : Operator H :=
  let A := σ.spectralMap (fun x => x ^ (-s / 2))
  A ∘ₗ ρ.op ∘ₗ A.adjoint

lemma renyiSandwich_positive (ρ σ : Density H) (s : ℝ) : (ρ.renyiSandwich σ s).IsPositive :=
  ρ.positive.conj_adjoint _

/-- The sandwiched trace functional, evaluated by the finite-dimensional spectral theorem. -/
def sandwichedTraceFunctional (ρ σ : Density H) (α : ℝ) : ℝ :=
  let h := ρ.renyiSandwich_positive σ (1 - α⁻¹)
  ∑ i, (h.isSymmetric.eigenvalues rfl i) ^ α

lemma sandwichedTraceFunctional_nonneg (ρ σ : Density H) (α : ℝ) :
    0 ≤ ρ.sandwichedTraceFunctional σ α :=
  Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg ((ρ.renyiSandwich_positive σ _).nonneg_eigenvalues rfl i) α

open Classical in
/-- Sandwiched Rényi relative entropy of order strictly greater than one, in nats. -/
def sandwichedRenyiRelativeEntropy (ρ σ : Density H) (α : Set.Ioi (1 : ℝ)) : ENNReal :=
  if ρ.AbsolutelyContinuous σ then
    ENNReal.ofReal (Real.log (ρ.sandwichedTraceFunctional σ α) / (α.val - 1))
  else ⊤

/-- Infinite divergence is precisely failure of support inclusion. -/
lemma sandwichedRenyiRelativeEntropy_eq_top_iff (ρ σ : Density H) (α : Set.Ioi (1 : ℝ)) :
    ρ.sandwichedRenyiRelativeEntropy σ α = ⊤ ↔ ¬ρ.AbsolutelyContinuous σ := by
  by_cases h : ρ.AbsolutelyContinuous σ <;> simp [sandwichedRenyiRelativeEntropy, h]

/-- Isometric embedding conjugates the sandwich even when the reference has a kernel. -/
lemma renyiSandwich_map_isometry (ρ σ : Density H) {s : ℝ} (hs : s ≠ 0)
    (V : H ⟶ K) [IsIsometry V] :
    (ρ.map V).renyiSandwich (σ.map V) s =
      V.hom ∘ₗ ρ.renyiSandwich σ s ∘ₗ V.hom.adjoint := by
  have hz : (0 : ℝ) ^ (-s / 2) = 0 := Real.zero_rpow (by simpa using hs)
  ext x
  simp only [renyiSandwich, σ.spectralMap_map_isometry (fun x => x ^ (-s / 2)) hz V,
    op_map, LinearMap.adjoint_comp,
    LinearMap.adjoint_adjoint, LinearMap.comp_apply, hom_adjoint_apply_of_isIsometry]

/-- The sandwiched trace functional is unchanged by an isometric embedding at order `α > 1`. -/
lemma sandwichedTraceFunctional_map_isometry (ρ σ : Density H) {α : ℝ} (hα : 1 < α)
    (V : H ⟶ K) [IsIsometry V] :
    (ρ.map V).sandwichedTraceFunctional (σ.map V) α = ρ.sandwichedTraceFunctional σ α := by
  have hs : 0 < 1 - α⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hα)
  exact Operator.sum_eigenvalues_conj (ρ.renyiSandwich_positive σ _).isSymmetric V
    ((ρ.map V).renyiSandwich_positive (σ.map V) _).isSymmetric
    (ρ.renyiSandwich_map_isometry σ hs.ne' V) (fun x => x ^ α)
    (Real.zero_rpow (zero_lt_one.trans hα).ne')

/-- Relative entropy of order `α > 1` is invariant under a common isometric embedding. -/
lemma sandwichedRenyiRelativeEntropy_map_isometry (ρ σ : Density H) (α : Set.Ioi (1 : ℝ))
    (V : H ⟶ K) [IsIsometry V] :
    (ρ.map V).sandwichedRenyiRelativeEntropy (σ.map V) α =
      ρ.sandwichedRenyiRelativeEntropy σ α := by
  classical
  simp only [sandwichedRenyiRelativeEntropy, absolutelyContinuous_map_iff,
    sandwichedTraceFunctional_map_isometry _ _ α.property]

/-- Evaluate the trace functional in an orthonormal eigenbasis of the sandwich. -/
lemma sandwichedTraceFunctional_eq_sum_of_eigenbasis {ι : Type*} [Fintype ι]
    (ρ σ : Density H) (α : ℝ) (b : OrthonormalBasis ι ℂ H.state) (w : ι → ℝ)
    (hw : ∀ i, ρ.renyiSandwich σ (1 - α⁻¹) (b i) = (w i : ℂ) • b i) :
    ρ.sandwichedTraceFunctional σ α = ∑ i, w i ^ α := by
  have he := Operator.eigenvalues_eq_of_eigenbasis
    (ρ.renyiSandwich_positive σ (1 - α⁻¹)).isSymmetric b w hw
  simpa only [sandwichedTraceFunctional, Finset.sum, Multiset.map_map, Function.comp_def] using
    congrArg (fun m : Multiset ℝ => (m.map (fun r => r ^ α)).sum) he

/-- Evaluate the trace functional in any common eigenbasis of the two states. -/
lemma sandwichedTraceFunctional_eq_sum_of_common_eigenbasis {ι : Type*} [Fintype ι]
    (ρ σ : Density H) (α : ℝ) (b : OrthonormalBasis ι ℂ H.state) (p q : ι → ℝ)
    (hp : ∀ i, ρ.op (b i) = (p i : ℂ) • b i) (hq : ∀ i, σ.op (b i) = (q i : ℂ) • b i) :
    ρ.sandwichedTraceFunctional σ α = ∑ i, (q i ^ (-(1 - α⁻¹) / 2) *
      (p i * q i ^ (-(1 - α⁻¹) / 2))) ^ α := by
  let s := 1 - α⁻¹
  let w (i : ι) := q i ^ (-s / 2) * (p i * q i ^ (-s / 2))
  have hw (i) : ρ.renyiSandwich σ s (b i) = (w i : ℂ) • b i := by
    simp only [renyiSandwich, adjoint_spectralMap, LinearMap.comp_apply,
      σ.spectralMap_apply_of_eigenvector _ (hq i), map_smul, hp, smul_smul, w, Complex.ofReal_mul,
      mul_assoc]
  exact ρ.sandwichedTraceFunctional_eq_sum_of_eigenbasis σ α b w hw

/-- On commuting states the sandwiched trace functional is a sum over eigenvalue pairs.
Terms at zero reference eigenvalues vanish by the pseudoinverse convention. -/
lemma sandwichedTraceFunctional_eq_rpow_sum_of_common_eigenbasis {ι : Type*} [Fintype ι]
    (ρ σ : Density H) {α : ℝ} (hα : 1 < α) (b : OrthonormalBasis ι ℂ H.state) (p q : ι → ℝ)
    (hp : ∀ i, ρ.op (b i) = (p i : ℂ) • b i) (hq : ∀ i, σ.op (b i) = (q i : ℂ) • b i)
    (hp₀ : ∀ i, 0 ≤ p i) (hq₀ : ∀ i, 0 ≤ q i) :
    ρ.sandwichedTraceFunctional σ α = ∑ i, p i ^ α * q i ^ (1 - α) := by
  rw [sandwichedTraceFunctional_eq_sum_of_common_eigenbasis ρ σ α b p q hp hq]
  apply Finset.sum_congr rfl
  intro i _
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have he : -(1 - α⁻¹) / 2 * 2 * α = 1 - α := by
    field_simp
    ring
  rw [mul_left_comm, ← sq, ← Real.rpow_two, ← Real.rpow_mul (hq₀ i),
    Real.mul_rpow (hp₀ i) (Real.rpow_nonneg (hq₀ i) _), ← Real.rpow_mul (hq₀ i), he]

/-- Identical densities have unit sandwiched trace functional at every order above one. -/
lemma sandwichedTraceFunctional_self (ρ : Density H) {α : ℝ} (hα : 1 < α) :
    ρ.sandwichedTraceFunctional ρ α = 1 := by
  rw [sandwichedTraceFunctional_eq_rpow_sum_of_common_eigenbasis ρ ρ hα ρ.eigenbasis
    ρ.eigenvalue ρ.eigenvalue ρ.apply_eigenbasis ρ.apply_eigenbasis
    ρ.eigenvalue_nonneg ρ.eigenvalue_nonneg]
  refine Eq.trans ?_ ρ.sum_eigenvalue
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, ← Real.rpow_add' (ρ.eigenvalue_nonneg i) (by simp : 1 - α + α ≠ 0),
    sub_add_cancel, Real.rpow_one]

/-- Identical states have zero sandwiched Rényi relative entropy, including singular states. -/
@[simp]
lemma sandwichedRenyiRelativeEntropy_self (ρ : Density H) (α : Set.Ioi (1 : ℝ)) :
    ρ.sandwichedRenyiRelativeEntropy ρ α = 0 := by
  simp [sandwichedRenyiRelativeEntropy, AbsolutelyContinuous.refl,
    sandwichedTraceFunctional_self ρ α.property]

end Density

end

end Qudit
