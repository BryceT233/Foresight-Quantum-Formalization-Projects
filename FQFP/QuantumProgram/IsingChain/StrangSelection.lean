/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.IsingChain.StrangError

/-!
# Choosing the cheaper certified Ising splitting

Each orientation receives its own step count from the same tolerance. Structured objectives
compare candidates without emitting native instructions, breaking ties in favor of the field.
The default objective is the CNOT count. List-based objectives remain a compatibility interface.
-/

@[expose] public section

open Qudit NormedSpace

namespace QuantumProgram.IsingChain

noncomputable section

variable {e : ℕ}

/-- Positive number of steps prescribed by the second-order coefficient bound. -/
def strangSteps (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t ε : ℝ) : ℕ :=
  max 1 ⌈Real.sqrt (|t| ^ 3 * strangConstant L h J / ε)⌉₊

/-- The certified template always emits at least one step. -/
theorem strangSteps_pos (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t ε : ℝ) :
    0 < strangSteps L h J t ε := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)

/-- Structured candidate for a given outer layer and tolerance. -/
def strangCandidatePlan (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ)
    (t ε : ℝ) : LayerCircuit := strangPlan L t (strangSteps L h J t ε)

/-- Physical circuit for a given outer layer and tolerance. -/
def strangCandidate (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t ε : ℝ) : List (Gate e) :=
  strangCircuit L h J t (strangSteps L h J t ε)

/-- Explicit emission recovers the existing native candidate. -/
theorem emit_strangCandidatePlan (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ)
    (t ε : ℝ) : (strangCandidatePlan L h J t ε).emit h J = strangCandidate L h J t ε :=
  emit_strangPlan L h J t _

/-- Either candidate realizes the target up to the requested positive tolerance. -/
theorem strangCandidatePlan_error_le (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖(strangCandidatePlan L h J t ε).toOperator h J -
      exp (((-Complex.I) * (t : ℂ)) • (fieldHamiltonian h + interactionHamiltonian J))‖ ≤ ε := by
  let r := strangSteps L h J t ε
  have hr : 0 < (r : ℝ) := Nat.cast_pos.mpr (strangSteps_pos ..)
  apply (strangPlan_error_le L h J t (strangSteps_pos L h J t ε)).trans
  have hceil : Real.sqrt (|t| ^ 3 * strangConstant L h J / ε) ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  exact (div_le_iff₀ (sq_pos_of_pos hr)).mpr
    (((div_le_iff₀ hε).mp (Real.sqrt_le_iff.mp hceil).2).trans_eq (mul_comm ..))

/-- The emitted candidate inherits its tolerance certificate from the structured plan. -/
theorem strangCandidate_error_le (L : Layer) (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖(program (strangCandidate L h J t ε)).toOperator -
      exp (((-Complex.I) * (t : ℂ)) • (fieldHamiltonian h + interactionHamiltonian J))‖ ≤ ε := by
  rw [← emit_strangCandidatePlan, LayerCircuit.toOperator_emit]
  exact strangCandidatePlan_error_le L h J t hε

/-- Compare structured candidates without emitting either list; ties select the field layer. -/
def selectedPlanLayerBy {R : Type*} [LinearOrder R] (cost : LayerCircuit → R)
    (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t ε : ℝ) : Layer :=
  minOn (fun L => cost (strangCandidatePlan L h J t ε)) .field .interaction

/-- Structured selection preserves the tolerance and minimizes the chosen candidate objective. -/
theorem selectedPlanBy_spec {R : Type*} [LinearOrder R] (cost : LayerCircuit → R)
    (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let c := strangCandidatePlan (selectedPlanLayerBy cost h J t ε) h J t ε
    ‖c.toOperator h J -
      exp (((-Complex.I) * (t : ℂ)) • (fieldHamiltonian h + interactionHamiltonian J))‖ ≤ ε ∧
      cost c = min (cost (strangCandidatePlan .field h J t ε))
        (cost (strangCandidatePlan .interaction h J t ε)) :=
  ⟨strangCandidatePlan_error_le _ h J t hε,
    (min_apply (f := fun L => cost (strangCandidatePlan L h J t ε))).symm⟩

/-- Choose between the two certified splittings using an objective on their emitted circuits.
On a tie the field layer is outermost. -/
def selectedLayerBy {R : Type*} [LinearOrder R] (cost : List (Gate e) → R)
    (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t ε : ℝ) : Layer :=
  minOn (fun L => cost (strangCandidate L h J t ε)) .field .interaction

/-- A certified structural objective selects the same orientation as its list counterpart. -/
theorem selectedPlanLayerBy_eq_selectedLayerBy {R : Type*} [LinearOrder R]
    (cost : LayerCircuit → R) (nativeCost : List (Gate e) → R)
    (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t ε : ℝ)
    (hcost : ∀ L, cost (strangCandidatePlan L h J t ε) =
      nativeCost (strangCandidate L h J t ε)) :
    selectedPlanLayerBy cost h J t ε = selectedLayerBy nativeCost h J t ε := by
  unfold selectedPlanLayerBy selectedLayerBy
  simp only [hcost]

/-- The chosen circuit satisfies the tolerance and minimizes the objective over both candidates. -/
theorem selectedCircuitBy_spec {R : Type*} [LinearOrder R] (cost : List (Gate e) → R)
    (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let gs := strangCandidate (selectedLayerBy cost h J t ε) h J t ε
    ‖(program gs).toOperator -
      exp (((-Complex.I) * (t : ℂ)) • (fieldHamiltonian h + interactionHamiltonian J))‖ ≤ ε ∧
      cost gs = min (cost (strangCandidate .field h J t ε))
        (cost (strangCandidate .interaction h J t ε)) :=
  ⟨strangCandidate_error_le _ h J t hε,
    (min_apply (f := fun L => cost (strangCandidate L h J t ε))).symm⟩

/-- Select the outer layer by the CNOT costs of the two certified candidates. -/
def selectedLayer (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t ε : ℝ) : Layer :=
  selectedPlanLayerBy (LayerCircuit.cnotCount e) h J t ε

/-- Default structured selection agrees with the previous native CNOT objective. -/
theorem selectedLayer_eq_selectedLayerBy (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t ε : ℝ) :
    selectedLayer h J t ε = selectedLayerBy cnotCount h J t ε := by
  apply selectedPlanLayerBy_eq_selectedLayerBy
  intro L
  rw [← emit_strangCandidatePlan, LayerCircuit.cnotCount_emit]

/-- The default result retains its repeated body instead of emitting the native gate list. -/
def selectedPlan (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t ε : ℝ) : LayerCircuit :=
  strangCandidatePlan (selectedLayer h J t ε) h J t ε

/-- The selected structured plan meets the tolerance and minimizes the two CNOT budgets. -/
theorem selectedPlan_spec (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    let c := selectedPlan h J t ε
    ‖c.toOperator h J -
      exp (((-Complex.I) * (t : ℂ)) • (fieldHamiltonian h + interactionHamiltonian J))‖ ≤ ε ∧
      c.cnotCount e = min ((strangCandidatePlan .field h J t ε).cnotCount e)
        ((strangCandidatePlan .interaction h J t ε).cnotCount e) :=
  selectedPlanBy_spec (LayerCircuit.cnotCount e) h J t hε

/-- Explicit emission of the chosen structured plan recovers the selected native circuit. -/
theorem emit_selectedPlan (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t ε : ℝ) :
    (selectedPlan h J t ε).emit h J =
      strangCandidate (selectedLayer h J t ε) h J t ε := emit_strangCandidatePlan _ h J t ε

/-- The selected list meets the operator tolerance and attains the smaller certified CNOT cost. -/
theorem selectedCircuit_spec (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    let gs := strangCandidate (selectedLayer h J t ε) h J t ε
    ‖(program gs).toOperator -
      exp (((-Complex.I) * (t : ℂ)) • (fieldHamiltonian h + interactionHamiltonian J))‖ ≤ ε ∧
      cnotCount gs = min (cnotCount (strangCandidate .field h J t ε))
        (cnotCount (strangCandidate .interaction h J t ε)) := by
  rw [selectedLayer_eq_selectedLayerBy]
  exact selectedCircuitBy_spec cnotCount h J t hε

/-- Every finite POVM outcome on any input density state has probability error at most `ε`. -/
theorem selectedCircuit_probability_error_le {ι : Type*} [Fintype ι]
    (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t : ℝ) {ε : ℝ} (hε : 0 < ε)
    (M : POVM (tensorCopies Qubit (e + 1)) ι) (ρ : Density (tensorCopies Qubit (e + 1))) (i : ι) :
    let gs := strangCandidate (selectedLayer h J t ε) h J t ε
    |M.probability (ρ.map (program gs).denoteHom) i -
      M.probability (ρ.map (exactEvolution h J t).denoteHom) i| ≤ ε := by
  apply M.abs_probability_map_sub_le
  change ‖(program _).toOperator - (exactEvolution h J t).toOperator‖ ≤ _
  rw [toOperator_exactEvolution]
  exact (selectedCircuit_spec h J t hε).1

/-- The operational post-expectation of each outcome in the selected native command
approximates its probability under the exact evolution on an arbitrary input density. -/
theorem abs_postH_selectedCircuit_sub_probability_le {Store ι : Type*} [Fintype ι]
    (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t : ℝ) {ε : ℝ} (hε : 0 < ε)
    (M : POVM (tensorCopies Qubit (e + 1)) ι) (ρ : Density (tensorCopies Qubit (e + 1)))
    (i : ι) (σ : Store) :
    let gs := strangCandidate (selectedLayer h J t ε) h J t ε
    let c := Configuration.mk (some (command gs)) ⟨σ, ρ.op, ρ.positive⟩
    |(c.PostH ⟨fun _ => M.op i, fun _ => M.positive i⟩).toReal -
      M.probability (ρ.map (exactEvolution h J t).denoteHom) i|
      ≤ ε := by
  dsimp only
  rw [postH_command_probability _ M ρ i σ]
  exact selectedCircuit_probability_error_le h J t hε M ρ i

end

end QuantumProgram.IsingChain
