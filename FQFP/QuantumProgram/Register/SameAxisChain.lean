/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Register.LowEnergyChain
public import FQFP.QuantumProgram.Register.EnergyConcentration

/-!
# Grouping overlapping same-axis bonds

For qubits, choosing the spin-up vector of a fixed axis gives a positive Ising-type bond
projector. Neighboring bonds share a site and still commute.
-/

@[expose] public noncomputable section

open Finset Qudit TrotterError TrotterError.Interaction NormedSpace

namespace QuantumProgram.OpenChain

variable {n : ℕ} (D : Fin (n + 1) → Qudit) (v : (i : Fin (n + 1)) → UnitState (D i))

/-- The two-site projector onto the specified spin directions on an open-chain bond. -/
def bondProjection (i : Fin n) : selfAdjoint (Operator (tensorMemory (D ∘ edgeSites i))) :=
  let ψ := (registerProductState (D ∘ edgeSites i) (fun j ↦ v (edgeSites i j))).val
  ⟨Operator.outer ψ ψ, Operator.adjoint_outer ..⟩

private theorem bond_term (i : Fin n) :
    (interaction D (bondProjection D v)).term i =
      siteStateProjection D v (edgeSites i 0) * siteStateProjection D v (edgeSites i 1) := by
  let r := edgeSites i
  let u := fun j ↦ v (r j)
  change orderedLift D r (Operator.outer (registerProductState (D ∘ r) u).val _) = _
  rw [← prod_siteStateProjection, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_cons, List.prod_nil, mul_one, map_mul]
  exact congrArg₂ (· * ·) (orderedLift_site D r 0 _) (orderedLift_site D r 1 _)

/-- Pairwise commutation also holds for adjacent bonds. -/
theorem commute_bond_term (i j : Fin n) :
    Commute ((interaction D (bondProjection D v)).term i)
      ((interaction D (bondProjection D v)).term j) := by
  rw [bond_term, bond_term]
  exact ((commute_siteStateProjection ..).mul_right (commute_siteStateProjection ..)).mul_left
    ((commute_siteStateProjection ..).mul_right (commute_siteStateProjection ..))

/-- Adjacent bonds in a three-site chain really have overlapping supports. -/
theorem adjacent_bond_supports_intersect :
    ¬ Disjoint (univ.map (edgeSites (0 : Fin 2))) (univ.map (edgeSites (1 : Fin 2))) := by
  exact not_disjoint_iff.mpr ⟨1, mem_map.mpr ⟨1, mem_univ _, rfl⟩,
    mem_map.mpr ⟨0, mem_univ _, rfl⟩⟩

private theorem lieTrotter_of_commute {S : Qudit} {Γ : ℕ} (A : Fin Γ → Operator S)
    (hc : ∀ i j, Commute (A i) (A j)) (t : ℝ) :
    lieTrotter A t = exp (t • ∑ i, A i) := by
  let : NormedAlgebra ℚ (Operator S) := .restrictScalars ℚ ℂ _
  induction Γ with
  | zero => simp [lieTrotter]
  | succ Γ ih =>
    rw [lieTrotter, ih _ (fun i j ↦ hc i.succ j.succ), Fin.sum_univ_succ, smul_add,
      add_comm (t • A 0),
      exp_add_of_commute]
    exact ((Commute.sum_left _ _ _ (fun i _ ↦ hc i.succ 0)).smul_left t).smul_right t

/-- For any assignment of these atoms to groups, Lie–Trotter is exact in one full step. -/
theorem sameAxis_groupBy_exact {Γ : ℕ} (label : Fin n → Fin Γ) (t E : ℝ) :
    let K := (interaction D (bondProjection D v)).groupBy label
    lowEnergySimulationError (lieTrotterData Γ) K E t 1 = 0 := by
  intro K
  have hc (i j : Fin Γ) : Commute (groupGenerator K i) (groupGenerator K j) := by
    apply Commute.smul_right
    apply Commute.smul_left
    apply Commute.sum_left
    intro a _
    apply Commute.sum_right
    intro b _
    exact commute_bond_term D v a.val b.val
  simp only [lowEnergySimulationError, Nat.cast_one, div_one, pow_one, ← lieTrotter_eq_eval,
    lieTrotter_of_commute _ hc, sub_self, zero_mul, norm_zero]

end QuantumProgram.OpenChain
