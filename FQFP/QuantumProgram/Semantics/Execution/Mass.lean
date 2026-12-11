/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for step mass and the terminating and nonterminating traces.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Program/Spec.lean
Qhl/History/Denotation.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Command.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import FQFP.Algebra.BigOperators.Group.List.Fin

/-!
# Mass bounds for small-step execution

Following `Qhl/Program/Spec.lean`, the mass carried by a configuration is the trace of its
positive operator. A valid measurement redistributes this mass among its branches. A blocked
or terminal configuration contributes no successors to the next exact-depth frontier.
-/

@[expose] public section

open Qudit
open scoped NNReal ENNReal ComplexOrder

namespace QuantumProgram

variable {Store Cell : Type*} {H K : Qudit}

/-- The nonnegative trace of a weighted classical–quantum state. -/
noncomputable def CQState.mass (s : CQState Store H) : ℝ≥0 :=
  ⟨s.op.trace.re, (Complex.nonneg_iff.mp s.positive.trace_nonneg).1⟩

/-- Channels preserve the mass of an unnormalized state. -/
theorem CQState.mass_map (s : CQState Store H) (Φ : QuantumChannel H K) :
    (s.map Φ).mass = s.mass := NNReal.eq (congrArg Complex.re (Φ.tracePreserving s.op))

/-- The weights of all valid measurement successors sum to the initial weight. -/
theorem sum_mass_measurementSuccessors {m k : ℕ} (r : Store → Fin k → Cell)
    (inst : ∀ σ, Function.Injective (r σ) → Instrument H H (Fin m))
    (upd : Fin m → Store → Store) (s : CQState Store H) (h : Function.Injective (r s.store)) :
    ((measurementSuccessors r inst upd s).map CQState.mass).sum = s.mass := by
  rw [measurementSuccessors, dite_eq_left h, List.map_ofFn, List.sum_ofFn]
  apply NNReal.eq
  rw [NNReal.coe_sum]
  exact (Complex.re_sum ..).symm.trans
    (congrArg Complex.re ((inst s.store h).sum_trace_branch s.op))

/-- The total successor mass of any running command is bounded by the input mass. -/
theorem Command.sum_mass_step_le (p : Command Store Cell H) (s : CQState Store H) :
    ((p.step s).map (fun c => c.state.mass)).sum ≤ s.mass := by
  induction p with
  | skip => simp
  | assign =>
    simp only [step_assign, List.map_cons, List.map_nil, List.sum_singleton]
    rfl
  | channel => simp [CQState.mass_map]
  | checkedGlobalUnitary r gate =>
    by_cases h : Function.Injective (r s.store) <;> simp [h, CQState.mass_map]
  | checkedGlobalMeasure r inst upd =>
    by_cases h : Function.Injective (r s.store)
    · simpa [List.map_map, Function.comp_def] using
        (sum_mass_measurementSuccessors r inst upd s h).le
    · simp [measurementSuccessors_of_not_injective r inst upd s h]
  | seq p q ih _ => simpa [List.map_map, Function.comp_def, Configuration.seqWith] using ih
  | ite => simp
  | whileDo b body _ => cases h : b s.store <;> simp [h]

/-- Including terminal configurations, one step never increases the total branch mass. -/
theorem Configuration.sum_mass_next_le (c : Configuration Store Cell H) :
    (c.next.map (fun d => d.state.mass)).sum ≤ c.state.mass := by
  obtain ⟨_ | p, s⟩ := c
  · simp [next]
  · exact p.sum_mass_step_le s

namespace Configuration

/-- Mass of branches that terminate at exactly depth `n`. -/
noncomputable def terminalMassAt (c : Configuration Store Cell H) (n : ℕ) : ℝ≥0 :=
  (((c.frontier n).filter (·.control.isNone)).map (·.state.mass)).sum

/-- Mass of branches whose address check first fails at depth `n`. -/
noncomputable def addressFaultMassAt (c : Configuration Store Cell H) (n : ℕ) : ℝ≥0 :=
  (((c.frontier n).filter (fun d => d.exitReason == some .addressFault)).map (·.state.mass)).sum

private theorem sum_exits_add_frontier_le (c : Configuration Store Cell H)
    (exit : Configuration Store Cell H → Bool) (hExit : ∀ d, exit d → d.next = []) (n : ℕ) :
    (∑ k ∈ Finset.range n, (((c.frontier k).filter exit).map (·.state.mass)).sum) +
      ((c.frontier n).map (·.state.mass)).sum ≤ c.state.mass := by
  induction n with
  | zero => simp [frontier]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    refine (add_le_add le_rfl ?_).trans ih
    have nextSum := c.sum_filter_frontier_add n 1 (fun _ => true) (·.state.mass)
    simp only [List.filter_true, frontier_one] at nextSum
    rw [TrotterError.List.sum_map_filter_eq_sum_map_ite, nextSum, ← List.sum_map_add]
    refine List.sum_le_sum fun d _ => ?_
    by_cases hd : exit d
    · simp [hd, hExit d hd]
    · simpa only [ite_eq_right hd, zero_add] using d.sum_mass_next_le

/-- Branches that have already terminated and the current frontier together fit within the
initial mass. A successfully terminated branch is counted at only one depth. -/
theorem sum_terminalMassAt_add_frontier_le (c : Configuration Store Cell H) (n : ℕ) :
    ∑ k ∈ Finset.range n, c.terminalMassAt k + ((c.frontier n).map (·.state.mass)).sum ≤
      c.state.mass :=
  c.sum_exits_add_frontier_le (·.control.isNone) (fun d h => by
    obtain ⟨_ | _, _⟩ := d
    · rfl
    · contradiction) n

/-- At every depth, the sum over all branch occurrences is bounded by the root's mass. -/
theorem sum_mass_frontier_le (c : Configuration Store Cell H) (n : ℕ) :
    ((c.frontier n).map (fun d => d.state.mass)).sum ≤ c.state.mass :=
  (le_add_of_nonneg_left zero_le).trans (c.sum_terminalMassAt_add_frontier_le n)

private theorem tsum_massAt_le (c : Configuration Store Cell H) {massAt : ℕ → ℝ≥0}
    (h : ∀ n, (∑ k ∈ Finset.range n, massAt k) +
      ((c.frontier n).map (·.state.mass)).sum ≤ c.state.mass) :
    (∑' n, (massAt n : ℝ≥0∞)) ≤ c.state.mass := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe]
  exact (le_add_of_nonneg_right zero_le).trans (h n)

/-- The total terminating trace over all finite depths (QHL⁺ equation (7)). -/
noncomputable def terminatingMass (c : Configuration Store Cell H) : ℝ≥0∞ :=
  ∑' n, (c.terminalMassAt n : ℝ≥0∞)

/-- The mass of all terminating histories is bounded by the input trace. -/
theorem terminatingMass_le (c : Configuration Store Cell H) :
    c.terminatingMass ≤ c.state.mass :=
  c.tsum_massAt_le c.sum_terminalMassAt_add_frontier_le

/-- The total terminating mass is finite even when infinitely many depths contribute. -/
theorem terminatingMass_lt_top (c : Configuration Store Cell H) : c.terminatingMass < ∞ :=
  c.terminatingMass_le.trans_lt ENNReal.coe_lt_top

/-- The nontermination quantity of QHL⁺ equation (8), including blocked mass. -/
noncomputable def nonterminatingMass (c : Configuration Store Cell H) : ℝ≥0∞ :=
  (c.state.mass : ℝ≥0∞) - c.terminatingMass

/-- The residual mass vanishes exactly when terminating histories return the full input trace. -/
theorem nonterminatingMass_eq_zero_iff (c : Configuration Store Cell H) :
    c.nonterminatingMass = 0 ↔ c.terminatingMass = c.state.mass := by
  rw [nonterminatingMass, tsub_eq_zero_iff_le]
  exact ⟨le_antisymm c.terminatingMass_le, Eq.ge⟩

/-- Terminating mass and the residual mass sum to the original unnormalized trace. -/
theorem terminatingMass_add_nonterminatingMass (c : Configuration Store Cell H) :
    c.terminatingMass + c.nonterminatingMass = c.state.mass :=
  add_tsub_cancel_of_le c.terminatingMass_le

/-- Total trace of branches stopped by a duplicate address. -/
noncomputable def addressFaultMass (c : Configuration Store Cell H) : ℝ≥0∞ :=
  ∑' n, (c.addressFaultMassAt n : ℝ≥0∞)

/-- An immediately faulting branch contributes its entire input trace to the fault mass. -/
theorem addressFaultMass_eq_of_exitReason {c : Configuration Store Cell H}
    (h : c.exitReason = some .addressFault) : c.addressFaultMass = c.state.mass := by
  have hstep := c.next_eq_nil_of_exitReason (by simp [h])
  rw [addressFaultMass, tsum_eq_single 0]
  · simp [addressFaultMassAt, frontier, h]
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => simp [addressFaultMassAt, frontier_succ, hstep]

private theorem sum_exitMassAt (c : Configuration Store Cell H) (n : ℕ) :
    c.terminalMassAt n + c.addressFaultMassAt n =
      (((c.frontier n).filter (·.exitReason.isSome)).map (·.state.mass)).sum := by
  simp only [terminalMassAt, addressFaultMassAt, ← exitReason_eq_success,
    TrotterError.List.sum_map_filter_eq_sum_map_ite, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
  cases d.exitReason with
  | none => simp
  | some reason => cases reason <;> simp

/-- Successful exits and address faults together consume at most the initial mass. -/
theorem terminatingMass_add_addressFaultMass_le (c : Configuration Store Cell H) :
    c.terminatingMass + c.addressFaultMass ≤ c.state.mass := by
  rw [terminatingMass, addressFaultMass, ← tsum_add]
  simp_rw [← ENNReal.coe_add]
  apply c.tsum_massAt_le
  intro n
  simp_rw [c.sum_exitMassAt]
  exact c.sum_exits_add_frontier_le (·.exitReason.isSome) (fun _ => next_eq_nil_of_exitReason) n

/-- The mass lost to address faults is bounded by the total mass that fails to terminate. -/
theorem addressFaultMass_le_nonterminatingMass (c : Configuration Store Cell H) :
    c.addressFaultMass ≤ c.nonterminatingMass :=
  ENNReal.le_sub_of_add_le_left c.terminatingMass_lt_top.ne
    c.terminatingMass_add_addressFaultMass_le

/-- Mass that remains after accounting for both successful exits and address faults. -/
noncomputable def divergingMass (c : Configuration Store Cell H) : ℝ≥0∞ :=
  (c.state.mass : ℝ≥0∞) - (c.terminatingMass + c.addressFaultMass)

/-- Successful exit, an address fault, and divergence partition the initial mass. -/
theorem terminatingMass_add_addressFaultMass_add_divergingMass (c : Configuration Store Cell H) :
    c.terminatingMass + c.addressFaultMass + c.divergingMass = c.state.mass :=
  add_tsub_cancel_of_le c.terminatingMass_add_addressFaultMass_le

/-- A single terminal frontier carrying the whole input mass accounts for all terminating mass. -/
theorem terminatingMass_eq_of_frontier {c : Configuration Store Cell H} {n : ℕ}
    {s : CQState Store H} (h : c.frontier n = [⟨none, s⟩]) (hm : s.mass = c.state.mass) :
    c.terminatingMass = c.state.mass := by
  apply le_antisymm c.terminatingMass_le
  have hn : c.terminalMassAt n = c.state.mass := by simp [terminalMassAt, h, hm]
  exact (congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hn).symm.le.trans
    (le_tsum (fun k => (c.terminalMassAt k : ℝ≥0∞)) n)

end Configuration

end QuantumProgram
