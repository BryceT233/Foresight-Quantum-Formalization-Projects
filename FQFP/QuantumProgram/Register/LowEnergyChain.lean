/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Register.HamiltonianLayer
public import FQFP.CQM.Qudit.Error.LowEnergySimulation
public import FQFP.Analysis.Normed.Algebra.ProductFormula.LowOrder

/-!
# Low-energy Lie–Trotter simulation on an open chain
-/

@[expose] public noncomputable section

open Finset Qudit TrotterError TrotterError.Interaction

namespace QuantumProgram.OpenChain

variable {n : ℕ}

/-- The two sites of edge `i` in a chain with `n + 1` sites. -/
def edgeSites (i : Fin n) : Fin 2 ↪ Fin (n + 1) where
  toFun j := ⟨i.val + j.val, by lia⟩
  inj' a b h := Fin.ext (by have := Fin.mk.inj h; lia)

/-- Even and odd edges form the two Lie–Trotter groups. -/
def edgeParity (i : Fin n) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

private theorem eq_of_incident_of_parity {i j : Fin n} {a : Fin (n + 1)}
    (hi : a ∈ univ.map (edgeSites i)) (hj : a ∈ univ.map (edgeSites j))
    (he : edgeParity i = edgeParity j) : i = j := by
  obtain ⟨x, _, hx⟩ := mem_map.mp hi
  obtain ⟨y, _, hy⟩ := mem_map.mp hj
  have h := congrArg Fin.val (hx.trans hy.symm)
  change i.val + x.val = j.val + y.val at h
  have hp := congrArg Fin.val he
  change i.val % 2 = j.val % 2 at hp
  exact Fin.ext (by lia)

/-- Distinct edges of the same parity can execute on disjoint registers. -/
theorem disjoint_edgeSites {i j : Fin n} (hne : i ≠ j) (he : edgeParity i = edgeParity j) :
    Disjoint (univ.map (edgeSites i)) (univ.map (edgeSites j)) :=
  disjoint_left.mpr fun _ hi hj ↦ hne (eq_of_incident_of_parity hi hj he)

variable (D : Fin (n + 1) → Qudit)
variable (X : (i : Fin n) → selfAdjoint (Operator (tensorMemory (D ∘ edgeSites i))))

/-- Local edge Hamiltonians embedded in the ordered tensor memory. -/
def interaction : Interaction (orderedLocalAlgebras D) where
  Label := Fin n
  support i := univ.map (edgeSites i)
  term i := orderedLift D (edgeSites i) (X i).val
  supported i := Algebra.subset_adjoin ⟨_, _, _, fun j ↦ mem_map.mpr ⟨j, mem_univ _, rfl⟩, rfl⟩
  hermitian i := by rw [← map_star, (X i).prop.star_eq]

/-- At most two edges contribute to the strength of any site, including the endpoints. -/
theorem bounded {J : ℝ} (hJ : 0 ≤ J) (hX : ∀ i, ‖(X i).val‖ ≤ J) :
    (interaction D X).Bounded 2 (2 * J) := by
  classical
  refine ⟨fun i ↦ by simp [interaction], fun a ↦ ?_⟩
  let s := univ.filter (fun i : Fin n ↦ a ∈ univ.map (edgeSites i))
  have hs : s.card ≤ 2 := by
    have h := Fintype.card_le_of_injective (fun i : s ↦ edgeParity i.val) (by
      intro i j he
      exact Subtype.ext (eq_of_incident_of_parity (mem_filter.mp i.property).2
        (mem_filter.mp j.property).2 he))
    simpa using h
  change (∑ i : Fin n, if a ∈ univ.map (edgeSites i) then
    ‖orderedLift D (edgeSites i) (X i).val‖ else 0) ≤ _
  rw [← sum_filter]
  calc
    _ ≤ ∑ _i ∈ s, J := sum_le_sum fun i _ ↦
      (NonUnitalStarAlgHom.norm_apply_le (orderedLift D (edgeSites i)) _).trans (hX i)
    _ = s.card * J := by simp
    _ ≤ 2 * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hJ

/-- End-to-end accuracy for positive nearest-neighbor terms. The prescribed positive
step count uses only the norm cap, site count, energy, total time and precision. -/
theorem lieTrotter_accuracy {J E ε : ℝ} (t : ℝ) (hJ : 0 < J)
    (hX : ∀ i, ‖(X i).val‖ ≤ J) (hpos : ∀ i, 0 ≤ (X i).val)
    (hE : 0 ≤ E) (hε : 0 < ε) (hε' : ε ≤ 1) :
    let K := (interaction D X).groupBy edgeParity
    let s := (2 * J) * |t|
    let z := stepEnvelope 1 2 2 (n + 1) s (E * |t|) ε
    let r := simulationSteps false 1 2 2 s (E * |t|) ε z
    0 < r ∧ lowEnergySimulationError (lieTrotterData 2) K E t r ≤ ε := by
  intro K s z r
  refine ⟨lowEnergyStepCount_pos .., ?_⟩
  have hpositive (i : (pooled K).Label) : ((pooled K).term i).IsPositive :=
    LinearMap.nonneg_iff_isPositive.mp
      (map_nonneg (orderedLift D (edgeSites i.2.val)) (hpos i.2.val))
  have hsupp (i : (pooled K).Label) : ((pooled K).support i).Nonempty :=
    ⟨_, mem_map.mpr ⟨(0 : Fin 2), mem_univ _, rfl⟩⟩
  have hz : stepEnvelope 1 (if false then (1 : ℝ) else (1 : ℝ) * 2) 2
      ((n + 1 : ℕ) : ℝ) s (E * |t|) ε ≤ z := by simp [z]
  have h := lowEnergySimulationError_simulationSteps (lieTrotterData 2) K false
    (k := 2) (p := 1) (g := 2 * J) (t := t) (z := z) (by decide) (by positivity) (by lia)
    (bounded_pooled_groupBy _ _ (bounded D X hJ.le hX)) hpositive hsupp (by decide)
    (lieTrotterData_coeffAbsLeOne _) (by decide) (isOrderOf_lieTrotterData _) hE hε hε'
    (by simpa only [Bool.false_eq_true, ite_false, Nat.cast_one, Nat.cast_ofNat] using hz)
  simpa only [Bool.false_eq_true, ite_false, Nat.cast_one, Nat.cast_ofNat, one_mul] using h

end QuantumProgram.OpenChain
