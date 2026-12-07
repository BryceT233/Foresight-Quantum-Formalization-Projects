/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Register.HamiltonianLayer
public import FQFP.CQM.Qudit.State.Spectral.LocalConcentration

/-!
# Energy concentration for tensor-product input states
-/

@[expose] public noncomputable section

open Finset Qudit TrotterError
open scoped TensorProduct

namespace QuantumProgram

variable {n : ℕ} (D : Fin n → Qudit) (v : (i : Fin n) → UnitState (D i))

/-- The rank-one projector onto the chosen state at a single site, extended by identities. -/
def siteStateProjection (i : Fin n) : Operator (tensorMemory D) :=
  (Register.site D i).liftOperator (Operator.outer (v i).val (v i).val)

theorem siteStateProjection_mem (i : Fin n) :
    siteStateProjection D v i ∈ (orderedLocalAlgebras D).onSites {i} := by
  let r : Fin 1 ↪ Fin n := ⟨fun _ ↦ i, Function.injective_of_subsingleton _⟩
  let X := Operator.outer (v i).val (v i).val
  exact Algebra.subset_adjoin ⟨1, r, (Register.site (D ∘ r) 0).liftOperator X,
    fun _ ↦ mem_singleton_self _, orderedLift_site D r 0 X⟩

theorem commute_siteStateProjection (i j : Fin n) :
    Commute (siteStateProjection D v i) (siteStateProjection D v j) := by
  rcases eq_or_ne i j with rfl | h
  · exact Commute.refl _
  · exact (Register.disjoint_site D h).commute_liftOperator _ _

private theorem siteStateProjection_fixes (i : Fin n) :
    siteStateProjection D v i (registerProductState D v).val = (registerProductState D v).val := by
  change siteStateProjection D v i (registerVector D _) = registerVector D (fun j => (v j).val)
  rw [siteStateProjection, Register.liftOperator_site]
  refine (registerSiteOp_registerVector D i _ (fun j => (v j).val)).trans ?_
  simp [Operator.outer_apply, Function.update_eq_self]

/-- The product of the site projectors is the pure-state projector on the full register. -/
theorem prod_siteStateProjection :
    (List.ofFn (siteStateProjection D v)).prod =
      Operator.outer (registerProductState D v).val (registerProductState D v).val := by
  induction n with
  | zero =>
    apply LinearMap.ext
    change ∀ x : ℂ, x = inner ℂ (1 : ℂ) x • (1 : ℂ)
    simp [RCLike.inner_apply]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    let F := Operator.oneTensorHom (D 0) (tensorMemory (Fin.tail D))
    have ht : (List.ofFn (fun i ↦ siteStateProjection D v i.succ)).prod =
        F (List.ofFn (siteStateProjection (Fin.tail D) (Fin.tail v))).prod := by
      rw [map_list_prod, List.map_ofFn]
      rfl
    rw [ht, ih (Fin.tail D) (Fin.tail v)]
    have pair {A B : Qudit} (a : A.state) (b : B.state) :
        Operator.tensor (Operator.outer a a) 1 * Operator.tensor 1 (Operator.outer b b) =
          Operator.outer (a ⊗ₜ[ℂ] b) (a ⊗ₜ[ℂ] b) := by
      rw [Operator.tensor_mul_tensor, mul_one, one_mul, Operator.tensor_outer]
    exact pair _ _

/-- A tensor-product vector factors on any two disjoint ordered site algebras. -/
theorem factorsOnDisjoint_registerProductState :
    FactorsOnDisjoint (orderedLocalAlgebras D) (registerProductState D v).val := by
  intro s t A B hst hA hB
  let ψ := (registerProductState D v).val
  let q := siteStateProjection D v
  have move (i) : Commute (q i) A ∨ Commute (q i) B := by
    have mem := siteStateProjection_mem D v i
    by_cases hi : i ∈ s
    · exact Or.inr ((orderedLocalAlgebras D).commute
        (disjoint_singleton_left.mpr (disjoint_left.mp hst hi)) mem hB)
    · exact Or.inl ((orderedLocalAlgebras D).commute (disjoint_singleton_left.mpr hi) mem hA)
  have he (l : List (Fin n)) :
      inner ℂ ψ ((A * (l.map q).prod * B) ψ) = inner ℂ ψ ((A * B) ψ) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons]
      rcases move i with hi | hi
      · rw [← mul_assoc A, ← hi.eq, mul_assoc (q i), mul_assoc (q i), mul_apply_eq_comp]
        have hsym : (q i).IsSymmetric := by
          apply (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr
          change star ((Register.site D i).liftOperator _) = _
          rw [← map_star]
          exact congrArg _ (Operator.adjoint_outer _ _)
        rw [← hsym, siteStateProjection_fixes]
        exact ih
      · have hq := Commute.list_prod_right (l.map q) (q i) (by
          intro X hX
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX
          exact commute_siteStateProjection D v i j)
        rw [hq.eq, ← mul_assoc A, mul_assoc _ (q i), hi.eq, ← mul_assoc,
          mul_apply_eq_comp, siteStateProjection_fixes]
        exact ih
  have h := he (List.finRange n)
  rw [← List.ofFn_eq_map, show (List.ofFn q).prod = Operator.outer ψ ψ from
    prod_siteStateProjection D v] at h
  rw [← h]
  simp [ψ, mul_apply_eq_comp, Operator.outer_apply, inner_smul_right, mul_comm]

/-- From physical supports and local term norms to a high-energy probability on a product input. -/
theorem registerProductState_energy_tail (H : Interaction (orderedLocalAlgebras D))
    {J : ℝ} (hJ : 0 < J) (hn : ∀ i, ‖H.term i‖ ≤ J) {d : ℕ}
    (hd : ∀ i, (overlapNeighborhood H i).card ≤ d) (hn' : 0 < Fintype.card H.Label)
    (hd' : 0 < d) {x : ℝ} (hx : 0 ≤ x)
    (hmin : 8 * (16 * Fintype.card H.Label * d * J ^ 2) ≤ x ^ 2) :
    let ψ := (registerProductState D v).val
    let μ := (inner ℂ ψ (H.total ψ)).re
    let Q := Operator.energyProjection H.total
      ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr H.star_total) (μ + x)
    (inner ℂ ψ ((1 - Q) ψ)).re ≤ Real.exp (-(x ^ 2 /
      (8 * (16 * Fintype.card H.Label * d * J ^ 2)))) :=
  energy_tail_le_gaussian H _ (factorsOnDisjoint_registerProductState D v) hJ hn hd hn' hd' hx hmin

/-- Site-count version of the Gaussian bound. The threshold and exponent use only the
site count, overlap degree and term norm cap, even for an irregular interaction graph. -/
theorem registerProductState_energy_tail_sites (H : Interaction (orderedLocalAlgebras D))
    {J : ℝ} (hJ : 0 < J) (hn : ∀ i, ‖H.term i‖ ≤ J) {d : ℕ}
    (hd : ∀ i, (overlapNeighborhood H i).card ≤ d) (hne : ∀ i, (H.support i).Nonempty)
    (hn' : 0 < Fintype.card H.Label) (hd' : 0 < d) {x : ℝ} (hx : 0 ≤ x)
    (hmin : 128 * n * (d : ℝ) ^ 2 * J ^ 2 ≤ x ^ 2) :
    let ψ := (registerProductState D v).val
    let μ := (inner ℂ ψ (H.total ψ)).re
    let Q := Operator.energyProjection H.total
      ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr H.star_total) (μ + x)
    (inner ℂ ψ ((1 - Q) ψ)).re ≤ Real.exp (-(x ^ 2 / (128 * n * (d : ℝ) ^ 2 * J ^ 2))) := by
  intro ψ μ Q
  have hcard : (Fintype.card H.Label : ℝ) ≤ n * (d : ℝ) := by
    exact_mod_cast card_le_sites_mul_overlap H hne hd
  have hW : 8 * (16 * Fintype.card H.Label * d * J ^ 2) ≤ 128 * n * (d : ℝ) ^ 2 * J ^ 2 := by
    calc
      _ ≤ 8 * (16 * (n * (d : ℝ)) * d * J ^ 2) := by gcongr
      _ = _ := by ring
  apply (registerProductState_energy_tail D v H hJ hn hd hn' hd' hx (hW.trans hmin)).trans
  exact Real.exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) hW))

end QuantumProgram
