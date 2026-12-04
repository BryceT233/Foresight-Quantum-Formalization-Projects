/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.LocalPolygonCost
public import FQFP.QuantumProgram.Register.HamiltonianLayer
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Local.Growth

/-!
# Parallel local implementation of polygon simulation

The output is a list of time layers. Each entry contains a list of signed local
exponentials, physical site embeddings and a proof that their supports are disjoint.
Flattening those layers counts the native gates of this same implementation.
-/

@[expose] public noncomputable section

namespace QuantumProgram

open Finset NormedSpace Qudit TrotterError

variable {N k m : ℕ} {D : Fin N → Qudit}

/-- A physical layer of exponentials, each with its local Hamiltonian, sites and signed time. -/
structure ParallelLocalGates (D : Fin N → Qudit) (k : ℕ) where
  /-- Native instructions in execution order. -/
  gates : List (LocalHamiltonianTerm D k × ℝ)
  /-- Distinct instructions in this time layer have disjoint support. -/
  disjoint : gates.Pairwise fun g h ↦ Disjoint g.1.support h.1.support

/-- Disjoint nonempty supports give at most one gate per physical site. -/
theorem ParallelLocalGates.length_le (L : ParallelLocalGates D k) : L.gates.length ≤ N := by
  let layer : LocalHamiltonianLayer D k :=
    { count := L.gates.length
      term := fun i ↦ (L.gates.get i).1
      disjoint := by
        intro i j hij
        rcases lt_or_gt_of_ne hij with h | h
        · exact (List.pairwise_iff_get.mp L.disjoint) i j h
        · exact ((List.pairwise_iff_get.mp L.disjoint) j i h).symm }
  exact layer.count_le

/-- Execute the listed native gates. Their support certificate permits parallel execution. -/
def ParallelLocalGates.program (L : ParallelLocalGates D k) : UnitaryProgram (tensorMemory D) :=
  StraightLine.program (fun g ↦ g.1.gate g.2) L.gates

/-- Emit one signed exponential per local term of the Hamiltonian layer. -/
def LocalHamiltonianLayer.emit (L : LocalHamiltonianLayer D k) (s : ℝ) : ParallelLocalGates D k :=
  { gates := (List.ofFn fun i ↦ (L.term i, s)).reverse
    disjoint := by
      rw [List.pairwise_reverse, List.pairwise_ofFn]
      exact fun _ _ h ↦ (L.disjoint h.ne).symm }

/-- The product of native gates is exactly the layer exponential, including negative times. -/
theorem LocalHamiltonianLayer.toOperator_emit (L : LocalHamiltonianLayer D k) (s : ℝ) :
    (L.emit s).program.toOperator =
      (hamiltonianGate ⟨L.interaction.total, L.interaction.star_total⟩ s).toOperator := by
  let : NormedAlgebra ℚ (Operator (tensorMemory D)) := .restrictScalars ℚ ℂ _
  let a := (-Complex.I) * (s : ℂ)
  let X (i : Fin L.count) := a • (L.term i).lifted
  have hc (i j : Fin L.count) : Commute (X i) (X j) := by
    rcases eq_or_ne i j with rfl | hij
    · exact Commute.refl _
    · exact (((orderedLocalAlgebras D).commute (L.disjoint hij)
        (L.interaction.supported i) (L.interaction.supported j)).smul_left a).smul_right a
  have he (l : List (Fin L.count)) : (l.map (fun i ↦ exp (X i))).prod = exp (l.map X).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hh := Commute.list_sum_right (X i) (l.map X) (fun y hy ↦ by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
        exact hc i j)
      simp [ih, exp_add_of_commute hh]
  rw [ParallelLocalGates.program, StraightLine.program, UnitaryProgram.toOperator_sequence,
    ← List.map_reverse, List.map_map]
  simp only [emit, List.reverse_reverse, List.map_ofFn, Function.comp_def,
    LocalHamiltonianTerm.toOperator_gate]
  change (List.ofFn fun i ↦ exp (X i)).prod = exp (s • ((-Complex.I) • L.interaction.total))
  rw [← Complex.coe_smul, smul_smul, mul_comm (s : ℂ), Interaction.total, Finset.smul_sum]
  change (List.ofFn fun i ↦ exp (X i)).prod = exp (∑ i : Fin L.count, X i)
  simpa only [← List.ofFn_eq_map, List.sum_ofFn] using he (List.finRange L.count)

/-- Expand every layer exponential of the compressed circuit, retaining parallel boundaries. -/
def localPolygonLayers (L : Fin m → LocalHamiltonianLayer D k) (t ε : ℝ) :
    List (ParallelLocalGates D k) :=
  ((localPolygonCircuit m k N t ε).expand fun g ↦ [g]).map (fun g ↦ (L g.1).emit g.2)

/-- Execute a certified parallel schedule on the tensor memory. -/
def localLayersProgram (ls : List (ParallelLocalGates D k)) : UnitaryProgram (tensorMemory D) :=
  StraightLine.program ParallelLocalGates.program ls

/-- A layer of the compressed polygon gives one layer in the native schedule. -/
theorem length_localPolygonLayers (L : Fin m → LocalHamiltonianLayer D k) (t ε : ℝ) :
    (localPolygonLayers L t ε).length = exponentialCount (localPolygonCircuit m k N t ε) := by
  simp [localPolygonLayers, length_expand_exponentialGates]

/-- At most one native gate per site per time layer. -/
theorem length_flatMap_localGates_le (ls : List (ParallelLocalGates D k)) :
    (ls.flatMap ParallelLocalGates.gates).length ≤ N * ls.length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    exact (Nat.add_le_add l.length_le ih).trans_eq (Nat.add_comm ..)

/-- The native schedule and the compressed polygon have the same operator. -/
theorem toOperator_localPolygonLayers (L : Fin m → LocalHamiltonianLayer D k) (t ε : ℝ) :
    (localLayersProgram (localPolygonLayers L t ε)).toOperator =
      hamiltonianCircuitOperator (fun i ↦ (L i).interaction.total)
        (fun i ↦ (L i).interaction.star_total) (localPolygonCircuit m k N t ε) := by
  let H (i : Fin m) : selfAdjoint (Operator (tensorMemory D)) :=
    ⟨(L i).interaction.total, (L i).interaction.star_total⟩
  apply Eq.trans _ (toOperator_exponentialProgram_eq_hamiltonianCircuitOperator H _)
  simp only [localLayersProgram, localPolygonLayers, exponentialProgram, StraightLine.program,
    UnitaryProgram.toOperator_sequence, ← List.map_reverse, List.map_map, Function.comp_def,
    LocalHamiltonianLayer.toOperator_emit, H]

/-- Theorem 1(b). On `N` sites the same native schedule approximates the full evolution,
uses at most `C(m,k) t ℓ² log² ℓ` parallel layers and at most `N` gates per layer. -/
theorem localPolygonLayers_error_depth_gates (L : Fin m → LocalHamiltonianLayer D k)
    {t ε : ℝ} (ht : 1 ≤ t) (hε : 0 < ε) :
    let layers := localPolygonLayers L t ε
    let H := fun i ↦ (L i).interaction.total
    let ℓ := max 2 (Real.log (N * t / ε))
    ‖(localLayersProgram layers).toOperator - hamiltonianEvolution H t‖ ≤ ε ∧
      (layers.length : ℝ) ≤ localPolygonCostConstant m k * t * ℓ ^ 2 * Real.log ℓ ^ 2 ∧
      (layers.flatMap ParallelLocalGates.gates).length ≤ N * layers.length := by
  let P := fun i ↦ (L i).interaction
  have hJ := commutatorGrowth_le_of_local P zero_le_one (fun i ↦ (L i).bounded)
  have ha := Interaction.pairCommutatorNormSum_le_of_layers P (fun i ↦ (L i).bounded.1)
    (fun i ↦ (L i).norm_term_le) (fun i ↦ (L i).support_nonempty) (fun i ↦ (L i).disjoint)
  obtain ⟨he, hc⟩ := localPolygonCircuit_error_cost (fun i ↦ (P i).total)
    (fun i ↦ (P i).star_total) k N (by simpa using hJ) (by linarith only [ha]) ht hε
  dsimp only
  rw [toOperator_localPolygonLayers, length_localPolygonLayers]
  exact ⟨he, hc, (length_flatMap_localGates_le _).trans_eq
    (congrArg (N * ·) (length_localPolygonLayers L t ε))⟩

end QuantumProgram
