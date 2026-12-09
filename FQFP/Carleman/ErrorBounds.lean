/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Carleman.MatrixEvolution
public import FQFP.Analysis.ODE.Gronwall
public import FQFP.Analysis.Normed.Module.DualCoordinates
public import FQFP.Analysis.Matrix.Normed

/-!
# Conditional Carleman truncation error bounds

The residual and generator bounds are explicit hypotheses; no norm is imposed on the
algebraic observable space. State recovery uses finite basis coordinates.

## Main results

* `MvPolynomial.norm_aeval_sub_carlemanLiftedApproximant_le_gronwallBound`: lifted error.
* `MvPolynomial.norm_sub_carlemanApproximant_le_of_basis_contains_X`: coordinate selection.
* `MvPolynomial.abs_sub_carlemanApproximant_le_mul_exp`: coordinate recovery.
* `MvPolynomial.norm_sub_carlemanApproximant_le_mul_exp_of_basis_contains_X`: unit-factor recovery.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace MvPolynomial
variable {σ ι : Type*}

/-- Selecting the coordinate observables from the lifted error vector bounds the state error
in the maximum norm at any time. -/
lemma norm_sub_carlemanApproximant_le_of_basis_contains_X [Fintype σ] [Fintype ι]
    (F : σ → MvPolynomial σ ℝ) (x₀ x : σ → ℝ) (N : ℕ) (hN : 1 ≤ N)
    (B : Module.Basis ι ℝ (truncTotal σ ℝ (N + 1)).range)
    (κ : σ → ι) (hB : ∀ i, (B (κ i) : MvPolynomial σ ℝ) = X i) (t : ℝ) :
    ‖x - carlemanApproximant F x₀ N t‖ ≤
      ‖fun j => aeval x (B j : MvPolynomial σ ℝ) - carlemanLiftedApproximant F x₀ N t (B j)‖ := by
  let E := (aeval x).toLinearMap.comp (truncTotal σ ℝ (N + 1)).range.subtype -
    carlemanLiftedApproximant F x₀ N t
  have hobs (i : σ) : B (κ i) = (truncTotal σ ℝ (N + 1)).rangeRestrict (X i) :=
    Subtype.ext ((hB i).trans (truncTotal_X (N + 1) (by lia) i).symm)
  have hrecover : x - carlemanApproximant F x₀ N t = (fun j ↦ E (B j)) ∘ κ := by
    funext i
    exact (carlemanApproximant_error_eq F x₀ x N hN t i).trans (congrArg E (hobs i).symm)
  rw [hrecover]
  exact pi_norm_comp_le (fun j ↦ E (B j)) κ

variable [Finite σ] [Fintype ι] [DecidableEq ι]

/-- The existing scalar observable error equation assembled in finite basis coordinates. -/
lemma hasDerivAt_aeval_sub_carlemanLiftedApproximant_coordinates
    (F : σ → MvPolynomial σ ℝ) (x₀ : σ → ℝ) (x : ℝ → σ → ℝ) (t : ℝ)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (aeval (x t) (F i)) t)
    (N : ℕ) (B : Module.Basis ι ℝ (truncTotal σ ℝ (N + 1)).range) :
    let D := mkDerivation ℝ F
    let A := (LinearMap.toMatrix B B (compressedDerivation D (N + 1))).transpose
    let E := fun s i => aeval (x s) (B i : MvPolynomial σ ℝ) -
      carlemanLiftedApproximant F x₀ N s (B i)
    let r := fun s i => aeval (x s)
      (D (B i) - truncTotal σ ℝ (N + 1) (D (B i)))
    HasDerivAt E (A.mulVec (E t) + r t) t := by
  let E := fun s ↦ (aeval (x s)).toLinearMap.comp (truncTotal σ ℝ (N + 1)).range.subtype -
    carlemanLiftedApproximant F x₀ N s
  exact (LinearMap.hasDerivAt_dual_coordinates_iff B
    (compressedDerivation (mkDerivation ℝ F) (N + 1)) E t _).2
      fun i ↦ hasDerivAt_aeval_sub_carlemanLiftedApproximant F x₀ x t hx N (B i)

/-- A quantitative lifted error bound in any finite observable basis.
The residual is exactly the evaluation of the discarded high-degree part. -/
lemma norm_aeval_sub_carlemanLiftedApproximant_le_gronwallBound
    (F : σ → MvPolynomial σ ℝ) (x₀ : σ → ℝ) (x : ℝ → σ → ℝ)
    (N : ℕ) (B : Module.Basis ι ℝ (truncTotal σ ℝ (N + 1)).range)
    (a b δ K ε : ℝ)
    (hx : ∀ s ∈ Set.Icc a b, ∀ i, HasDerivAt (fun t => x t i) (aeval (x s) (F i)) s)
    (hinit : ‖fun i => aeval (x a) (B i : MvPolynomial σ ℝ) -
      carlemanLiftedApproximant F x₀ N a (B i)‖ ≤ δ)
    (hK : ‖LinearMap.toContinuousLinearMap
      ((LinearMap.toMatrix B B
        (compressedDerivation (mkDerivation ℝ F) (N + 1))).transpose).mulVecLin‖ ≤ K)
    (hr : ∀ s ∈ Set.Ico a b, ‖fun i => aeval (x s)
      (mkDerivation ℝ F (B i) - truncTotal σ ℝ (N + 1) (mkDerivation ℝ F (B i)))‖ ≤ ε)
    (t : ℝ) (ht : t ∈ Set.Icc a b) :
    ‖fun i => aeval (x t) (B i : MvPolynomial σ ℝ) -
      carlemanLiftedApproximant F x₀ N t (B i)‖ ≤ gronwallBound δ K ε (t - a) := by
  let E := fun s i => aeval (x s) (B i : MvPolynomial σ ℝ) -
    carlemanLiftedApproximant F x₀ N s (B i)
  let r := fun s i => aeval (x s)
    (mkDerivation ℝ F (B i) - truncTotal σ ℝ (N + 1) (mkDerivation ℝ F (B i)))
  let A := LinearMap.toContinuousLinearMap
    ((LinearMap.toMatrix B B (compressedDerivation (mkDerivation ℝ F) (N + 1))).transpose).mulVecLin
  have hderiv (s : ℝ) (hs : s ∈ Set.Icc a b) : HasDerivAt E (A (E s) + r s) s :=
    hasDerivAt_aeval_sub_carlemanLiftedApproximant_coordinates F x₀ x s (hx s hs) N B
  apply A.norm_le_gronwallBound_of_forced E r a b δ K ε
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hderiv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) hinit hK hr t ht

/-- Equal initial states give the bound `ε t exp(Kt)` on `[0,T]`. -/
lemma norm_aeval_sub_carlemanLiftedApproximant_le_mul_exp
    (F : σ → MvPolynomial σ ℝ) (x₀ : σ → ℝ) (x : ℝ → σ → ℝ)
    (N : ℕ) (B : Module.Basis ι ℝ (truncTotal σ ℝ (N + 1)).range)
    (T K ε : ℝ) (hx₀ : x 0 = x₀)
    (hx : ∀ s ∈ Set.Icc 0 T, ∀ i, HasDerivAt (fun t => x t i) (aeval (x s) (F i)) s)
    (hK : ‖LinearMap.toContinuousLinearMap
      ((LinearMap.toMatrix B B
        (compressedDerivation (mkDerivation ℝ F) (N + 1))).transpose).mulVecLin‖ ≤ K)
    (hε : 0 ≤ ε)
    (hr : ∀ s ∈ Set.Ico 0 T, ‖fun i => aeval (x s)
      (mkDerivation ℝ F (B i) - truncTotal σ ℝ (N + 1) (mkDerivation ℝ F (B i)))‖ ≤ ε)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    ‖fun i => aeval (x t) (B i : MvPolynomial σ ℝ) -
      carlemanLiftedApproximant F x₀ N t (B i)‖ ≤ ε * t * Real.exp (K * t) := by
  have hinit : ‖fun i => aeval (x 0) (B i : MvPolynomial σ ℝ) -
      carlemanLiftedApproximant F x₀ N 0 (B i)‖ ≤ 0 := by
    change ‖fun i ↦ ((aeval (x 0)).toLinearMap.comp (truncTotal σ ℝ (N + 1)).range.subtype -
      carlemanLiftedApproximant F x₀ N 0) (B i)‖ ≤ 0
    rw [carlemanLiftedApproximant_error_initial F x₀ x hx₀ N]
    exact (norm_zero (E := ι → ℝ)).le
  have hbound := norm_aeval_sub_carlemanLiftedApproximant_le_gronwallBound
    F x₀ x N B 0 T 0 K ε hx hinit hK hr t ht
  simp only [sub_zero] at hbound
  exact hbound.trans (gronwallBound_zero_le_mul_exp K ε t ((norm_nonneg _).trans hK) hε)

/-- State-coordinate recovery in an arbitrary basis, with its explicit coefficient factor. -/
lemma abs_sub_carlemanApproximant_le_mul_exp
    (F : σ → MvPolynomial σ ℝ) (x₀ : σ → ℝ) (x : ℝ → σ → ℝ)
    (N : ℕ) (hN : 1 ≤ N) (B : Module.Basis ι ℝ (truncTotal σ ℝ (N + 1)).range)
    (T K ε : ℝ) (hx₀ : x 0 = x₀)
    (hx : ∀ s ∈ Set.Icc 0 T, ∀ i, HasDerivAt (fun t => x t i) (aeval (x s) (F i)) s)
    (hK : ‖LinearMap.toContinuousLinearMap
      ((LinearMap.toMatrix B B
        (compressedDerivation (mkDerivation ℝ F) (N + 1))).transpose).mulVecLin‖ ≤ K)
    (hε : 0 ≤ ε)
    (hr : ∀ s ∈ Set.Ico 0 T, ‖fun i => aeval (x s)
      (mkDerivation ℝ F (B i) - truncTotal σ ℝ (N + 1) (mkDerivation ℝ F (B i)))‖ ≤ ε)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) (i : σ) :
    |x t i - carlemanApproximant F x₀ N t i| ≤
      (∑ j, |B.repr ((truncTotal σ ℝ (N + 1)).rangeRestrict (X i)) j|) *
        (ε * t * Real.exp (K * t)) := by
  let ℓ := (aeval (x t)).toLinearMap.comp (truncTotal σ ℝ (N + 1)).range.subtype -
    carlemanLiftedApproximant F x₀ N t
  rw [carlemanApproximant_error_eq F x₀ (x t) N hN t i]
  calc
    _ ≤ (∑ j, |B.repr ((truncTotal σ ℝ (N + 1)).rangeRestrict (X i)) j|) *
        ‖fun j => ℓ (B j)‖ :=
      LinearMap.abs_apply_le_sum_abs_repr_mul_norm_coordinates B ℓ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (norm_aeval_sub_carlemanLiftedApproximant_le_mul_exp F x₀ x N B T K ε
        hx₀ hx hK hε hr t ht) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- If the basis contains all coordinate observables, maximum-norm recovery has constant one. -/
lemma norm_sub_carlemanApproximant_le_mul_exp_of_basis_contains_X [Fintype σ]
    (F : σ → MvPolynomial σ ℝ) (x₀ : σ → ℝ) (x : ℝ → σ → ℝ)
    (N : ℕ) (hN : 1 ≤ N) (B : Module.Basis ι ℝ (truncTotal σ ℝ (N + 1)).range)
    (κ : σ → ι) (hB : ∀ i, (B (κ i) : MvPolynomial σ ℝ) = X i)
    (T K ε : ℝ) (hx₀ : x 0 = x₀)
    (hx : ∀ s ∈ Set.Icc 0 T, ∀ i, HasDerivAt (fun t => x t i) (aeval (x s) (F i)) s)
    (hK : ‖LinearMap.toContinuousLinearMap
      ((LinearMap.toMatrix B B
        (compressedDerivation (mkDerivation ℝ F) (N + 1))).transpose).mulVecLin‖ ≤ K)
    (hε : 0 ≤ ε)
    (hr : ∀ s ∈ Set.Ico 0 T, ‖fun i => aeval (x s)
      (mkDerivation ℝ F (B i) - truncTotal σ ℝ (N + 1) (mkDerivation ℝ F (B i)))‖ ≤ ε)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    ‖x t - carlemanApproximant F x₀ N t‖ ≤ ε * t * Real.exp (K * t) :=
  (norm_sub_carlemanApproximant_le_of_basis_contains_X F x₀ (x t) N hN B κ hB t).trans
    (norm_aeval_sub_carlemanLiftedApproximant_le_mul_exp F x₀ x N B T K ε hx₀ hx hK hε hr t ht)

end MvPolynomial
