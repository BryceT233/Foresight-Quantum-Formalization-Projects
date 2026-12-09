/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Carleman.TwoModeBurgers.Obstruction
public import FQFP.Topology.Algebra.MvPolynomial.Identity
public import FQFP.RingTheory.MvPolynomial.Trunc
import FQFP.RingTheory.MvPolynomial.DerivationCompression

/-!
# Obstruction to local polynomial encoders

The paper's encoder `Φ` and decoder `Ψ` are families of real multivariate
polynomials. Its affine latent vector field is a family of polynomials of
total degree at most one. The local identities are first promoted from a
nonempty open set to polynomial identities, then a finite-dimensional space
of latent polynomials is pulled back along `Φ`.
-/

@[expose] public section

noncomputable section

namespace TwoModeBurgers

open MvPolynomial

/-- A polynomial encoder with a polynomial decoder cannot conjugate the
two-mode system to a polynomial vector field of degree at most one. -/
theorem no_polynomial_linear_encoding (α γ β : ℝ) (hβ : β ≠ 0) {m : ℕ}
    (Φ : Fin m → MvPolynomial (Fin 2) ℝ)
    (Ψ : Fin 2 → MvPolynomial (Fin m) ℝ)
    (G : Fin m → MvPolynomial (Fin m) ℝ)
    (hG : ∀ i, (G i).totalDegree ≤ 1)
    (hΦ : ∀ i, (mkDerivation ℝ (vectorField α γ β)) (Φ i) = aeval Φ (G i))
    (hΨ : ∀ i, aeval Φ (Ψ i) = X i) : False := by
  let d := (Ψ 0).totalDegree
  let W := (truncTotal (Fin m) ℝ (d + 1)).range
  let V := W.map (aeval Φ).toLinearMap
  have hcoord : (X 0 : MvPolynomial (Fin 2) ℝ) ∈ V := by
    rw [← hΨ 0]
    exact Submodule.mem_map_of_mem ((mem_range_truncTotal_succ_iff d (Ψ 0)).2 le_rfl)
  have hW : Set.MapsTo (mkDerivation ℝ G) W W :=
    fun _ hq ↦ mkDerivation_mem_range_truncTotal_of_totalDegree_le_one G hG (d + 1) hq
  have hcomm := semiconj_aeval_mkDerivation Φ G
    (mkDerivation ℝ (vectorField α γ β)) (fun i ↦ (hΦ i).symm)
  exact no_finite_polynomial_closure_first α γ β hβ
    ⟨V, inferInstance, hcoord, fun _ hp ↦ hcomm.mapsTo_image hW hp⟩

/-- The same obstruction holds when the polynomial encoder identities are
assumed only on a nonempty open subset of the original state space. -/
theorem no_local_polynomial_linear_encoding (α γ β : ℝ) (hβ : β ≠ 0) {m : ℕ}
    (Φ : Fin m → MvPolynomial (Fin 2) ℝ)
    (Ψ : Fin 2 → MvPolynomial (Fin m) ℝ)
    (G : Fin m → MvPolynomial (Fin m) ℝ)
    (hG : ∀ i, (G i).totalDegree ≤ 1)
    {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) (hUn : U.Nonempty)
    (hΦ : ∀ x ∈ U, ∀ i,
      eval x ((mkDerivation ℝ (vectorField α γ β)) (Φ i)) =
        eval x (aeval Φ (G i)))
    (hΨ : ∀ x ∈ U, ∀ i, eval x (aeval Φ (Ψ i)) = x i) : False := by
  refine no_polynomial_linear_encoding α γ β hβ Φ Ψ G hG ?_ ?_
  · intro i
    exact eq_of_eval_eq_on_isOpen hU hUn (fun x hx ↦ hΦ x hx i)
  · intro i
    apply eq_of_eval_eq_on_isOpen hU hUn
    intro x hx
    simpa only [eval_X] using hΨ x hx i

/-- There is no polynomial encoder and polynomial state decoder satisfying
the paper's affine latent dynamics on a nonempty open set. -/
theorem no_local_polynomial_affine_encoding (α γ β : ℝ) (hβ : β ≠ 0) {m : ℕ}
    (Φ : Fin m → MvPolynomial (Fin 2) ℝ)
    (Ψ : Fin 2 → MvPolynomial (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ)
    {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) (hUn : U.Nonempty)
    (hDynamics : ∀ x ∈ U, ∀ i,
      eval x ((mkDerivation ℝ (vectorField α γ β)) (Φ i)) =
        (∑ j, A i j * eval x (Φ j)) + c i)
    (hDecode : ∀ x ∈ U, ∀ i,
      eval (fun j => eval x (Φ j)) (Ψ i) = x i) : False := by
  let G (i : Fin m) : MvPolynomial (Fin m) ℝ :=
    ∑ j, C (A i j) * X j + C (c i)
  have hG (i : Fin m) : (G i).totalDegree ≤ 1 := by
    dsimp [G]
    refine (totalDegree_add _ _).trans (max_le (totalDegree_finsetSum_le ?_) ?_)
    · intro j _
      rw [C_mul']
      exact (totalDegree_smul_le (A i j) (X j)).trans_eq (totalDegree_X j)
    · simp
  have hΦ : ∀ x ∈ U, ∀ i,
      eval x ((mkDerivation ℝ (vectorField α γ β)) (Φ i)) =
        eval x (aeval Φ (G i)) := by
    intro x hx i
    rw [hDynamics x hx i]
    simp [G]
  have hΨ : ∀ x ∈ U, ∀ i, eval x (aeval Φ (Ψ i)) = x i := by
    intro x hx i
    change aeval x (aeval Φ (Ψ i)) = x i
    rw [comp_aeval_apply]
    simpa only [aeval_eq_eval] using hDecode x hx i
  exact no_local_polynomial_linear_encoding α γ β hβ Φ Ψ G hG hU hUn hΦ hΨ

end TwoModeBurgers
