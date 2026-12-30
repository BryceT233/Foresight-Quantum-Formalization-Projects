/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Semantics.Output.Terminal
import FQFP.QuantumProgram.Semantics.Precondition.Weakest
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Sequential composition of terminal output operators

Each intermediate classical store supplies one unnormalized input for the continuation.
Testing a final output with an effect at a single store reduces composition to the
weakest-precondition identity. The identity effect controls convergence, and the weights of all
effects determine the resulting positive operator.
-/

@[expose] public section

open Qudit
open scoped ENNReal ComplexOrder

namespace QuantumProgram.Configuration

variable {Store Cell : Type*} {H : Qudit} [DecidableEq Store]
variable (c : Configuration Store Cell H) (q : Command Store Cell H)

/-- Run the continuation on the aggregated input from each store and sum its post-expectations. -/
theorem PostH_seqWith_eq_tsum_terminalState (B : Assertion Store H) :
    (c.seqWith q).PostH B.toPositive =
      ∑' σ, (Configuration.mk (some q) (c.terminalState σ)).PostH B.toPositive := by
  calc
    (c.seqWith q).PostH B.toPositive = c.PostH (wp q B).toPositive :=
      c.PostH_seqWith_wp q B
    _ = _ := by
      rw [c.PostH_eq_tsum_trace_mul_terminalOp (wp q B).isPositive]
      exact tsum_congr fun σ => expectation_wp q B (c.terminalState σ)

/-- Summing the continuation outputs over all intermediate stores gives the sequential output
at the chosen final store, with unconditional convergence in operator norm. -/
theorem hasSum_terminalOp_seqWith (τ : Store) :
    HasSum (fun σ => (Configuration.mk (some q) (c.terminalState σ)).terminalOp τ)
      ((c.seqWith q).terminalOp τ) := by
  let f (σ : Store) := (Configuration.mk (some q) (c.terminalState σ)).terminalOp τ
  have hf (σ : Store) : (f σ).IsPositive := isPositive_terminalOp _ _
  have hw (E : Set.Icc (0 : Operator H) 1) :
      ENNReal.ofReal (E.val * (c.seqWith q).terminalOp τ).trace.re =
        ∑' σ, ENNReal.ofReal (E.val * f σ).trace.re := by
    let B : Assertion Store H := fun _ => E
    simpa only [PostH_mask_singleton] using c.PostH_seqWith_eq_tsum_terminalState q (B.mask (· = τ))
  have hs : Summable f := by
    apply Summable.of_norm
    apply Operator.summable_norm_of_tsum_ofReal_trace_ne_top hf
    simpa only [Assertion.identity, one_mul] using
      (hw (Assertion.identity (H := H) τ)).symm.trans_ne ENNReal.ofReal_ne_top
  suffices (c.seqWith q).terminalOp τ = ∑' σ, f σ by exact this ▸ hs.hasSum
  have hp : (∑' σ, f σ).IsPositive :=
    LinearMap.nonneg_iff_isPositive.mp
      (tsum_nonneg fun σ => LinearMap.nonneg_iff_isPositive.mpr (hf σ))
  have he (E : Set.Icc (0 : Operator H) 1) :
      ENNReal.ofReal (E.val * (c.seqWith q).terminalOp τ).trace.re =
        ENNReal.ofReal (E.val * ∑' σ, f σ).trace.re :=
    (hw E).trans (Operator.ofReal_trace_eq_tsum (hs.hasSum.mul_left E.val) fun σ =>
      (LinearMap.nonneg_iff_isPositive.mp E.property.1).re_trace_mul_nonneg (hf σ)).symm
  have ht := (c.seqWith q).isPositive_terminalOp τ
  exact le_antisymm ((operator_le_iff_forall_effect ht hp).mpr fun E => (he E).le)
    ((operator_le_iff_forall_effect hp ht).mpr fun E => (he E).ge)

/-- The output of `p.seq q` is the sum of the outputs of `q` on the store-indexed outputs of `p`. -/
theorem terminalOp_seq (p q : Command Store Cell H) (s : CQState Store H) (τ : Store) :
    (Configuration.mk (some (p.seq q)) s).terminalOp τ =
      ∑' σ, (Configuration.mk (some q)
        ((Configuration.mk (some p) s).terminalState σ)).terminalOp τ :=
  ((Configuration.mk (some p) s).hasSum_terminalOp_seqWith q τ).tsum_eq.symm

end QuantumProgram.Configuration
