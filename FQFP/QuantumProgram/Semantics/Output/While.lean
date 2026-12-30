/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Semantics.Output.Seq
public import FQFP.QuantumProgram.Semantics.Precondition.While
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Terminal output of a guarded loop

A true guard runs the whole body and hands its output at each intermediate store back to
the loop. Finite unrollings count outer guard tests, including the final false test.
At each final store the remaining output is positive, so its trace bounds the norm error.

Output bounds are ordered pointwise in the Löwner order. A bound can be any positive family
with bounded total trace. This larger domain supports loop invariants and upper bounds.
Iterating the guard step from zero gives the finite guard unrollings.
-/

@[expose] public section

open Filter Qudit
open scoped ENNReal ComplexOrder Topology

namespace QuantumProgram

/-! ## Output bounds and guard unfolding -/

/-- A positive output at each final store, with total output trace bounded by the input mass. -/
abbrev OutputBound (Store : Type*) (H : Qudit) :=
  {F : CQState Store H → Store → Operator H // ∀ s, (∀ τ, 0 ≤ F s τ) ∧
    (∑' τ, ENNReal.ofReal (F s τ).trace.re) ≤ s.mass}

variable {Store Cell : Type*} {H : Qudit}

instance : OrderBot (OutputBound Store H) where
  bot := ⟨0, fun s => by simp [Operator.trace]⟩
  bot_le F s := (F.property s).1

variable [DecidableEq Store]

private theorem Configuration.terminalOp_bounds (c : Configuration Store Cell H) :
    (∀ τ, 0 ≤ c.terminalOp τ) ∧
      (∑' τ, ENNReal.ofReal (c.terminalOp τ).trace.re) ≤ c.state.mass :=
  ⟨fun τ => LinearMap.nonneg_iff_isPositive.mpr (c.isPositive_terminalOp τ),
    c.terminatingMass_eq_tsum_trace_terminalOp ▸ c.terminatingMass_le⟩

/-- The pointwise positive-input view of a command, in the order used for loop bounds. -/
noncomputable def Command.outputBound (p : Command Store Cell H) : OutputBound Store H :=
  ⟨fun s => (Configuration.mk (some p) s).terminalOp, by
    intro s
    exact (Configuration.mk (some p) s).terminalOp_bounds⟩

namespace OutputBound

variable (F : OutputBound Store H) (c : Configuration Store Cell H)

private theorem sum_trace_le :
    (∑' σ, ∑' τ, ENNReal.ofReal (F.val (c.terminalState σ) τ).trace.re) ≤ c.state.mass := by
  calc
    _ ≤ ∑' σ, (↑(c.terminalState σ).mass : ℝ≥0∞) := tsum_le_tsum fun σ => (F.property _).2
    _ = c.terminatingMass := by
      rw [c.terminatingMass_eq_tsum_trace_terminalOp]
      exact tsum_congr fun σ => ENNReal.ofReal_coe_nnreal.symm
    _ ≤ _ := c.terminatingMass_le

/-- At a fixed final store, the continuation outputs on all intermediate stores are summable. -/
theorem summable_terminalState (τ : Store) : Summable fun σ => F.val (c.terminalState σ) τ := by
  let w (σ : Store) := (F.val (c.terminalState σ) τ).trace.re
  have hp σ := LinearMap.nonneg_iff_isPositive.mp ((F.property (c.terminalState σ)).1 τ)
  have h : (∑' σ, ENNReal.ofReal (w σ)) ≤ c.state.mass :=
    (tsum_le_tsum fun σ => le_tsum (fun t =>
      ENNReal.ofReal (F.val (c.terminalState σ) t).trace.re) τ).trans (F.sum_trace_le c)
  exact (Operator.summable_norm_of_tsum_ofReal_trace_ne_top hp
    (h.trans_lt ENNReal.coe_lt_top).ne).of_norm

private theorem trace_tsum_terminalState (τ : Store) :
    ENNReal.ofReal (∑' σ, F.val (c.terminalState σ) τ).trace.re =
      ∑' σ, ENNReal.ofReal (F.val (c.terminalState σ) τ).trace.re :=
  Operator.ofReal_trace_eq_tsum_of_nonneg (F.summable_terminalState c τ).hasSum fun σ =>
    (F.property (c.terminalState σ)).1 τ

end OutputBound

variable (b : Store → Bool) (p : Command Store Cell H)

/-- Unfold the loop once at its input store, summing the residual loop over the body's outputs. -/
theorem Configuration.terminalOp_whileDo (s : CQState Store H) (τ : Store) :
    (Configuration.mk (some (.whileDo b p)) s).terminalOp τ = if b s.store then
      ∑' σ, (Configuration.mk (some (.whileDo b p))
        ((Configuration.mk (some p) s).terminalState σ)).terminalOp τ
    else if s.store = τ then s.op else 0 := by
  cases hb : b s.store with
  | false =>
    exact (terminalOp_singleton (next_whileDo_of_false p hb) τ).trans (terminalOp_terminal s τ)
  | true =>
    exact (terminalOp_singleton (next_whileDo_of_true p hb) τ).trans
      (terminalOp_seq p (.whileDo b p) s τ)

/-- Output at `τ` from executions allowed at most `n` outer guard tests. -/
noncomputable def whileOpApprox : ℕ → CQState Store H → Store → Operator H
  | 0, _, _ => 0
  | n + 1, s, τ => if b s.store then
      ∑' σ, whileOpApprox n ((Configuration.mk (some p) s).terminalState σ) τ
    else if s.store = τ then s.op else 0

/-- One guard test, running the body and then the given continuation when the guard holds. -/
noncomputable def whileOpStep : OutputBound Store H →o OutputBound Store H where
  toFun F := ⟨fun s τ => if b s.store then
      ∑' σ, F.val ((Configuration.mk (some p) s).terminalState σ) τ
    else if s.store = τ then s.op else 0, by
      intro s
      let c := Configuration.mk (some p) s
      dsimp only
      cases hb : b s.store with
      | false =>
        simpa only [Bool.false_eq_true, ite_false, Configuration.terminalOp_terminal] using
          (Configuration.mk (Cell := Cell) none s).terminalOp_bounds
      | true =>
        refine ⟨fun τ => tsum_nonneg fun σ => (F.property _).1 τ, ?_⟩
        change (∑' τ, ENNReal.ofReal (∑' σ, F.val (c.terminalState σ) τ).trace.re) ≤ _
        simp_rw [F.trace_tsum_terminalState c]
        rw [tsum_comm]
        exact F.sum_trace_le c⟩
  monotone' := by
    intro F G h s τ
    dsimp only
    cases hb : b s.store with
    | false => exact le_rfl
    | true =>
      exact (F.summable_terminalState _ τ).tsum_le_tsum (fun σ => h _ τ)
        (G.summable_terminalState _ τ)

/-- Evaluating one unfolding either sums the continuation or returns the initial state. -/
theorem whileOpStep_apply (F : OutputBound Store H) (s : CQState Store H) (τ : Store) :
    (whileOpStep b p F).val s τ = if b s.store then
      ∑' σ, F.val ((Configuration.mk (some p) s).terminalState σ) τ
    else if s.store = τ then s.op else 0 := rfl

/-- Starting the unfolding operator at zero counts exactly the allowed outer guard tests. -/
theorem iterate_whileOpStep_bot (n : ℕ) :
    ((whileOpStep b p)^[n] ⊥).val = whileOpApprox b p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    funext s τ
    rw [whileOpStep_apply, ih, whileOpApprox]

/-- Increasing the guard budget increases the output in the pointwise Löwner order. -/
theorem monotone_whileOpApprox : Monotone (whileOpApprox b p) := by
  intro m n h
  rw [← iterate_whileOpStep_bot, ← iterate_whileOpStep_bot]
  exact (whileOpStep b p).monotone.monotone_iterate_of_le_map (bot_le : ⊥ ≤ whileOpStep b p ⊥) h

/-- The terminal-output kernel of a loop is fixed by one guard unfolding. -/
theorem isFixedPt_whileOpStep :
    Function.IsFixedPt (whileOpStep b p) (Command.whileDo b p).outputBound :=
  Subtype.ext (funext fun s => funext fun τ => (Configuration.terminalOp_whileDo b p s τ).symm)

private theorem whileOpApprox_le_of_step_le {F : OutputBound Store H}
    (hF : whileOpStep b p F ≤ F) (n : ℕ) : whileOpApprox b p n ≤ F.val := by
  rw [← iterate_whileOpStep_bot]
  change (whileOpStep b p)^[n] ⊥ ≤ F
  exact Function.Iterate.rec (· ≤ F) bot_le
    (fun _ h => ((whileOpStep b p).monotone h).trans hF) n

/-! ## Convergence of finite unrollings -/

/-- Every guard-bounded output is positive and lies below the full output in Löwner order. -/
theorem whileOpApprox_mem_Icc (n : ℕ) (s : CQState Store H) (τ : Store) :
    whileOpApprox b p n s τ ∈
      Set.Icc 0 ((Configuration.mk (some (.whileDo b p)) s).terminalOp τ) := by
  refine ⟨?_, whileOpApprox_le_of_step_le b p (isFixedPt_whileOpStep b p).le n s τ⟩
  rw [← iterate_whileOpStep_bot]
  exact (((whileOpStep b p)^[n] ⊥).property s).1 τ

/-- The mass of the finite output at a store agrees with the guard-bounded weakest
precondition testing for termination at that store. -/
theorem ofReal_trace_whileOpApprox (n : ℕ) (s : CQState Store H) (τ : Store) :
    ENNReal.ofReal (whileOpApprox b p n s τ).trace.re = ENNReal.ofReal
      (s.expectation (whileWpApprox b p (Assertion.identity.mask (· = τ)) n s.store)) := by
  let B : Assertion Store H := Assertion.identity.mask (· = τ)
  induction n generalizing s with
  | zero => simp [whileOpApprox, whileWpApprox, Assertion.zero, CQState.expectation_zero,
      Operator.trace]
  | succ n ih =>
    cases hb : b s.store with
    | false =>
      simp only [whileOpApprox, whileWpApprox_succ_apply, hb, Bool.false_eq_true, ite_false]
      by_cases he : s.store = τ <;>
        simp [he, Assertion.mask, Assertion.identity, CQState.expectation, Operator.trace]
    | true =>
      let c := Configuration.mk (some p) s
      simp only [whileOpApprox, whileWpApprox_succ_apply, hb, ite_true]
      rw [← iterate_whileOpStep_bot b p n, OutputBound.trace_tsum_terminalState,
        iterate_whileOpStep_bot, expectation_wp,
        c.PostH_eq_tsum_trace_mul_terminalOp (whileWpApprox b p B n).isPositive]
      exact tsum_congr fun σ => ih (c.terminalState σ)

/-- At a fixed final store the uncollected trace bounds the error in operator norm. -/
theorem norm_whileOpApprox_sub_terminalOp_le (n : ℕ) (s : CQState Store H) (τ : Store) :
    let A := (Configuration.mk (some (.whileDo b p)) s).terminalOp τ
    ‖whileOpApprox b p n s τ - A‖ ≤ A.trace.re - (whileOpApprox b p n s τ).trace.re := by
  dsimp only
  rw [norm_sub_rev]
  simpa only [Operator.trace, map_sub, Complex.sub_re] using Operator.norm_le_re_trace_of_isPositive
    (LinearMap.le_def.mp (whileOpApprox_mem_Icc b p n s τ).2)

/-- At every final store the finite guard unrollings converge in operator norm to the
terminal output of the loop. -/
theorem tendsto_whileOpApprox (s : CQState Store H) (τ : Store) :
    Tendsto (fun n => whileOpApprox b p n s τ) atTop
      (𝓝 ((Configuration.mk (some (.whileDo b p)) s).terminalOp τ)) := by
  let c := Configuration.mk (some (.whileDo b p)) s
  let f := fun n => whileOpApprox b p n s τ
  have h : Tendsto (fun n => ENNReal.ofReal (f n).trace.re) atTop
      (𝓝 (ENNReal.ofReal (c.terminalOp τ).trace.re)) := by
    simpa only [f, c, ofReal_trace_whileOpApprox, Configuration.PostH_mask_singleton,
      Assertion.identity, one_mul] using
      tendsto_expectation_whileWpApprox b p (Assertion.identity.mask (· = τ)) s
  have hf (n) := whileOpApprox_mem_Icc b p n s τ
  have ht : Tendsto (fun n => (f n).trace.re) atTop (𝓝 (c.terminalOp τ).trace.re) := by
    have hn (n) : 0 ≤ (f n).trace.re :=
      (LinearMap.nonneg_iff_isPositive.mp (hf n).1).re_trace_nonneg
    have hlimit : 0 ≤ (c.terminalOp τ).trace.re := (c.isPositive_terminalOp τ).re_trace_nonneg
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (hn _), ENNReal.toReal_ofReal hlimit] using
      (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => norm_whileOpApprox_sub_terminalOp_le b p n s τ)
  simpa only [sub_self] using (tendsto_const_nhds (x := (c.terminalOp τ).trace.re)).sub ht

/-! ## The least fixed point of loop output unfolding -/

/-- At each input and final store the loop output is the least upper bound of the finite outputs. -/
theorem isLUB_whileOpApprox_apply (s : CQState Store H) (τ : Store) :
    IsLUB (Set.range fun n => whileOpApprox b p n s τ)
      ((Configuration.mk (some (.whileDo b p)) s).terminalOp τ) :=
  isLUB_of_tendsto_atTop (fun _ _ h => monotone_whileOpApprox b p h s τ)
    (tendsto_whileOpApprox b p s τ)

/-- In the pointwise order on output families, the unrollings have the loop kernel as their
least upper bound. -/
theorem isLUB_whileOpApprox :
    IsLUB (Set.range (whileOpApprox b p)) (Command.whileDo b p).outputBound.val := by
  simp only [isLUB_pi, ← Set.range_comp]
  exact isLUB_whileOpApprox_apply b p

/-- Any output kernel closed under one unfolding bounds the operational loop output. -/
theorem outputBound_whileDo_le {F : OutputBound Store H} (hF : whileOpStep b p F ≤ F) :
    (Command.whileDo b p).outputBound ≤ F :=
  (isLUB_whileOpApprox b p).2 (Set.forall_mem_range.mpr (whileOpApprox_le_of_step_le b p hF))

/-- The operational loop output is the least fixed point of the monotone guard step. -/
theorem isLeast_fixedPoints_whileOpStep :
    IsLeast (Function.fixedPoints (whileOpStep b p)) (Command.whileDo b p).outputBound :=
  ⟨isFixedPt_whileOpStep b p, fun _ h => outputBound_whileDo_le b p h.le⟩

end QuantumProgram
