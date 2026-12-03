/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Circuit.LocalPolygon

/-!
# Acceptance checks for parallel local simulation

Two one-site gates can share a time layer. Signed times survive native emission.
An empty tensor memory has no nonempty native gate supports.
-/

noncomputable section

open QuantumProgram Qudit TrotterError NormedSpace

private abbrev twoSites := fun _ : Fin 2 ↦ Qubit
private abbrev oneSite := tensorMemory (fun _ : Fin 1 ↦ Qubit)

private def siteTerm (i : Fin 2) (h : selfAdjoint (Operator oneSite)) (hh : ‖h.val‖ ≤ 1) :
    LocalHamiltonianTerm twoSites 1 where
  arity := 1
  arity_pos := by decide
  arity_le := le_rfl
  sites := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim ..⟩
  op := h
  norm_le := hh

private theorem support_siteTerm (i : Fin 2) (h : selfAdjoint (Operator oneSite)) (hh) :
    (siteTerm i h hh).support = {i} := by
  ext j
  constructor
  · intro hj
    obtain ⟨a, _, he⟩ := Finset.mem_map.mp hj
    exact Finset.mem_singleton.mpr he.symm
  · intro hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact Finset.mem_map.mpr ⟨(0 : Fin 1), Finset.mem_univ _, rfl⟩

private def twoGateLayer (h : Fin 2 → selfAdjoint (Operator oneSite)) (hh : ∀ i, ‖(h i).val‖ ≤ 1) :
    LocalHamiltonianLayer twoSites 1 where
  count := 2
  term i := siteTerm i (h i) (hh i)
  disjoint := by intro i j hij; simpa only [support_siteTerm, Finset.disjoint_singleton] using hij

example (h : Fin 2 → selfAdjoint (Operator oneSite)) (hh : ∀ i, ‖(h i).val‖ ≤ 1) (s : ℝ) :
    let L := twoGateLayer h hh
    (L.emit (-s)).gates = [(siteTerm 1 (h 1) (hh 1), -s), (siteTerm 0 (h 0) (hh 0), -s)] ∧
      (L.emit (-s)).program.toOperator =
        (hamiltonianGate ⟨L.interaction.total, L.interaction.star_total⟩ (-s)).toOperator :=
  ⟨rfl, (twoGateLayer h hh).toOperator_emit _⟩

example {k : ℕ} {D : Fin 0 → Qudit} (ls : List (ParallelLocalGates D k)) :
    (ls.flatMap ParallelLocalGates.gates).length = 0 := by
  simpa using length_flatMap_localGates_le ls

example {N k m : ℕ} {D : Fin N → Qudit} (L : Fin m → LocalHamiltonianLayer D k)
    {t ε : ℝ} (ht : 1 ≤ t) (hε : 0 < ε) :
    let layers := localPolygonLayers L t ε
    let ℓ := max 2 (Real.log (N * t / ε))
    ((layers.flatMap ParallelLocalGates.gates).length : ℝ) ≤
      N * (localPolygonCostConstant m k * t * ℓ ^ 2 * Real.log ℓ ^ 2) := by
  obtain ⟨_, hd, hg⟩ := localPolygonLayers_error_depth_gates L ht hε
  apply (Nat.cast_le.mpr hg).trans
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)

#print axioms Interaction.bounded_bracket
#print axioms Interaction.norm_lie_le
#print axioms commutatorGrowth_le_of_local
#print axioms Interaction.pairCommutatorNormSum_le_of_layers
#print axioms LocalHamiltonianLayer.toOperator_emit
#print axioms localPolygonLayers_error_depth_gates
