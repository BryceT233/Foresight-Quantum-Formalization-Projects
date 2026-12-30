/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.OperatorNorm
public import FQFP.QuantumProgram.Semantics.Approximation
import FQFP.Algebra.BigOperators.Group.List.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Quantum output at each terminal classical store

The exact-depth outputs at a fixed store form an absolutely summable series of positive
operators. Its sum is the unnormalized quantum output at that store. Pairing these outputs
with store-dependent positive observables recovers the sum over terminating histories,
including when different histories reach the same store.
-/

@[expose] public section

open Filter Qudit
open scoped ENNReal Topology ComplexOrder

namespace QuantumProgram.Configuration

variable {Store Cell : Type*} {H : Qudit} [DecidableEq Store] (c : Configuration Store Cell H)

/-- Pairing an exact-depth output with an observable selects exactly the histories at its store. -/
theorem ofReal_trace_mul_terminalOpAt (n : ℕ) (σ : Store) {A : Operator H} (hA : A.IsPositive) :
    ENNReal.ofReal (A * c.terminalOpAt n σ).trace.re = c.terminalWeightAt n
      (fun s => if s.store = σ then ENNReal.ofReal (s.expectation A) else 0) := by
  let B (τ : Store) : Operator H := if τ = σ then A else 0
  have hB (τ) : (B τ).IsPositive := by
    by_cases h : τ = σ <;> simp [B, h, hA, LinearMap.isPositive_zero]
  have htrace : c.postAt n B = (A * c.terminalOpAt n σ).trace.re := by
    let pairing := Complex.reAddGroupHom.comp
      (((LinearMap.trace ℂ H.state).comp (LinearMap.mulLeft ℂ A)).toAddMonoidHom)
    rw [c.terminalOpAt_eq_sum_terminalHistories]
    change ((c.terminalHistories n).map _).sum = pairing (_ : List (Operator H)).sum
    rw [map_list_sum, List.map_map, TrotterError.List.sum_map_filter_eq_sum_map_ite]
    refine congrArg List.sum (List.map_congr_left fun h _ => ?_)
    by_cases hs : h.1.state.store = σ <;> simp [hs, B, pairing, CQState.expectation, Operator.trace]
  rw [← htrace, ← c.postAtE_eq_ofReal_postAt n hB]
  apply congrArg (c.terminalWeightAt n)
  funext s
  by_cases hs : s.store = σ <;> simp [B, hs, CQState.expectation_zero]

/-- The sum over depths of the norms of the output at a given store is finite. -/
theorem summable_norm_terminalOpAt (σ : Store) : Summable fun n => ‖c.terminalOpAt n σ‖ := by
  apply Operator.summable_norm_of_tsum_ofReal_trace_ne_top (fun n => c.isPositive_terminalOpAt n σ)
  have htrace (n : ℕ) : ENNReal.ofReal (c.terminalOpAt n σ).trace.re ≤ c.terminalMassAt n := by
    rw [← c.terminalWeightAt_mass, ← one_mul (c.terminalOpAt n σ),
      c.ofReal_trace_mul_terminalOpAt n σ LinearMap.isPositive_one]
    apply c.terminalWeightAt_mono
    intro s
    split <;> simp [CQState.expectation_one]
  exact ((tsum_le_tsum htrace).trans_lt c.terminatingMass_lt_top).ne

/-- The unnormalized output at a classical store, summed over all terminating depths. -/
noncomputable def terminalOp (σ : Store) : Operator H := ∑' n, c.terminalOpAt n σ

/-- Summing the endpoints of the terminating histories counts each path to the store once. -/
theorem terminalOp_eq_tsum_terminalHistories (σ : Store) :
    c.terminalOp σ = ∑' n, (((c.terminalHistories n).filter
      (fun h => decide (h.1.state.store = σ))).map (fun h => h.1.state.op)).sum :=
  tsum_congr fun n => c.terminalOpAt_eq_sum_terminalHistories n σ

/-- The exact-depth outputs sum unconditionally to the output operator. -/
theorem hasSum_terminalOpAt (σ : Store) : HasSum (fun n => c.terminalOpAt n σ) (c.terminalOp σ) :=
  (c.summable_norm_terminalOpAt σ).of_norm.hasSum

/-- A terminal configuration contributes its input operator exactly at its own store. -/
theorem terminalOp_terminal (s : CQState Store H) (τ : Store) :
    (Configuration.mk (Cell := Cell) none s).terminalOp τ = if s.store = τ then s.op else 0 := by
  rw [terminalOp, tsum_eq_single 0]
  · by_cases h : s.store = τ <;> simp [terminalOpAt, frontier, h]
  · rintro (_ | n) hn
    · exact (hn rfl).elim
    · simp [terminalOpAt, frontier_succ_terminal]

/-- The output of a running command is the sum of its successors' outputs.
Each occurrence in the successor list contributes separately. -/
theorem terminalOp_eq_sum_next {p : Command Store Cell H} (s : CQState Store H) (τ : Store) :
    (Configuration.mk (some p) s).terminalOp τ =
      ((Configuration.mk (some p) s).next.map (·.terminalOp τ)).sum := by
  let c := Configuration.mk (some p) s
  rw [terminalOp, (c.hasSum_terminalOpAt τ).summable.tsum_eq_zero_add]
  have hz : c.terminalOpAt 0 τ = 0 := by simp [c, terminalOpAt, frontier]
  simp only [hz, zero_add, terminalOpAt_succ, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  exact Summable.tsum_finsetSum fun i _ => (c.next[i].hasSum_terminalOpAt τ).summable

/-- A running configuration with a single successor has the same output as that successor. -/
theorem terminalOp_singleton {p : Command Store Cell H} {s : CQState Store H}
    {d : Configuration Store Cell H} (h : (Configuration.mk (some p) s).next = [d]) (τ : Store) :
    (Configuration.mk (some p) s).terminalOp τ = d.terminalOp τ := by
  rw [terminalOp_eq_sum_next, h]
  simp

/-- Increasing finite horizons recover the output in operator norm. -/
theorem tendsto_terminalOpUpTo (σ : Store) :
    Tendsto (fun N => c.terminalOpUpTo N σ) atTop (𝓝 (c.terminalOp σ)) :=
  (c.hasSum_terminalOpAt σ).tendsto_sum_nat

/-- The all-depth output is positive at every final store. -/
theorem isPositive_terminalOp (σ : Store) : (c.terminalOp σ).IsPositive :=
  LinearMap.nonneg_iff_isPositive.mp (tsum_nonneg fun n =>
    LinearMap.nonneg_iff_isPositive.mpr (c.isPositive_terminalOpAt n σ))

/-- The unnormalized output at a given store, bundled as input for a subsequent command. -/
noncomputable def terminalState (σ : Store) : CQState Store H :=
  ⟨σ, c.terminalOp σ, c.isPositive_terminalOp σ⟩

/-- The output at a given store represents the expectation from all histories ending there. -/
theorem ofReal_trace_mul_terminalOp (σ : Store) {A : Operator H} (hA : A.IsPositive) :
    ENNReal.ofReal (A * c.terminalOp σ).trace.re = ∑' n, c.terminalWeightAt n
      (fun s => if s.store = σ then ENNReal.ofReal (s.expectation A) else 0) := by
  rw [Operator.ofReal_trace_eq_tsum ((c.hasSum_terminalOpAt σ).mul_left A) (fun n =>
    hA.re_trace_mul_nonneg (c.isPositive_terminalOpAt n σ))]
  exact tsum_congr fun n => c.ofReal_trace_mul_terminalOpAt n σ hA

/-- Pairing the output at each store with its positive post-observable gives the history-based
post-expectation. The classical store type may be infinite. -/
theorem PostH_eq_tsum_trace_mul_terminalOp {A : Store → Operator H} (hA : ∀ σ, (A σ).IsPositive) :
    c.PostH ⟨A, hA⟩ = ∑' σ, ENNReal.ofReal (A σ * c.terminalOp σ).trace.re := by
  simp_rw [c.ofReal_trace_mul_terminalOp _ (hA _)]
  rw [tsum_comm, c.PostH_eq_tsum_terminalWeightAt hA]
  apply tsum_congr
  intro n
  rw [← c.terminalWeightAt_tsum]
  apply congrArg (c.terminalWeightAt n)
  funext s
  rw [tsum_ite_eq']

/-- The signed terminal expectation is the unconditional real sum of the trace pairings.
A witness includes convergence even when the classical store is infinite. -/
def HasPostExpectation (A : Store → Operator H) (x : ℝ) : Prop :=
  HasSum (fun σ => (A σ * c.terminalOp σ).trace.re) x

/-- Negating an integrable observable negates its terminal expectation. -/
theorem HasPostExpectation.neg {c : Configuration Store Cell H} {A : Store → Operator H} {x : ℝ}
    (h : c.HasPostExpectation A x) :
    c.HasPostExpectation (fun σ => -A σ) (-x) := by
  unfold HasPostExpectation at h ⊢
  simpa only [neg_mul, Operator.trace, map_neg, Complex.neg_re] using h.neg

/-- Two integrable observables can be added before or after taking terminal expectations. -/
theorem HasPostExpectation.add {c : Configuration Store Cell H} {A B : Store → Operator H}
    {x y : ℝ} (hA : c.HasPostExpectation A x) (hB : c.HasPostExpectation B y) :
    c.HasPostExpectation (fun σ => A σ + B σ) (x + y) := by
  unfold HasPostExpectation at *
  simpa only [add_mul, Operator.trace, map_add, Complex.add_re] using hA.add hB

/-- A terminal configuration retains the sign of every observable's expectation. -/
theorem hasPostExpectation_terminal (s : CQState Store H) (A : Store → Operator H) :
    (Configuration.mk (Cell := Cell) none s).HasPostExpectation A (s.expectation (A s.store)) := by
  unfold HasPostExpectation
  convert hasSum_ite_eq' s.store (s.expectation (A s.store)) using 1
  funext τ
  by_cases h : s.store = τ
  · subst τ
    simp [terminalOp_terminal, CQState.expectation]
  · simp [terminalOp_terminal, h, Operator.trace]

/-- A finite positive post-expectation agrees with the signed real expectation. -/
theorem hasPostExpectation_of_PostH_ne_top (A : PositiveObservable Store H)
    (h : c.PostH A ≠ ⊤) : c.HasPostExpectation A.val (c.PostH A).toReal := by
  obtain ⟨A, hA⟩ := A
  rw [c.PostH_eq_tsum_trace_mul_terminalOp hA] at h ⊢
  have hn (σ : Store) : 0 ≤ (A σ * c.terminalOp σ).trace.re :=
    (hA σ).re_trace_mul_nonneg (c.isPositive_terminalOp σ)
  simpa only [HasPostExpectation, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (hn _)] using (ENNReal.summable_toReal h).hasSum

/-- The sum of the output traces over all final stores is exactly the terminating mass. -/
theorem terminatingMass_eq_tsum_trace_terminalOp :
    c.terminatingMass = ∑' σ, ENNReal.ofReal (c.terminalOp σ).trace.re := by
  simpa only [PostH_one, one_mul] using
    c.PostH_eq_tsum_trace_mul_terminalOp (A := fun _ => 1) (fun _ => LinearMap.isPositive_one)

/-- An assertion supported at a single store tests precisely the output at that store. -/
theorem PostH_mask_singleton (B : Assertion Store H) (σ : Store) :
    c.PostH (B.mask (· = σ)).toPositive = ENNReal.ofReal ((B σ : Operator H) *
      c.terminalOp σ).trace.re := by
  rw [c.PostH_eq_tsum_trace_mul_terminalOp (B.mask (· = σ)).isPositive, tsum_eq_single σ]
  · rw [B.mask_of_pos (φ := (· = σ)) rfl]
  · intro τ hτ
    simp [B.mask_of_neg (φ := (· = σ)) hτ, Operator.trace]

end QuantumProgram.Configuration

namespace QuantumProgram

/-- Effects detect the Löwner order on unnormalized positive outputs, including zero outputs.
The weights use the same extended nonnegative trace pairing as `Configuration.PostH`. -/
theorem operator_le_iff_forall_effect {H : Qudit} {A B : Operator H}
    (hA : A.IsPositive) (hB : B.IsPositive) :
    A ≤ B ↔ ∀ E : Set.Icc (0 : Operator H) 1,
      ENNReal.ofReal (E.val * A).trace.re ≤ ENNReal.ofReal (E.val * B).trace.re := by
  refine ⟨fun h E => ENNReal.ofReal_le_ofReal (Complex.re_le_re
    ((LinearMap.nonneg_iff_isPositive.mp E.property.1).trace_mul_le_trace_mul_left h)), fun h => ?_⟩
  apply LinearMap.le_def.mpr
  refine ⟨hB.isSymmetric.sub hA.isSymmetric, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  let v : UnitState H := ⟨NormedSpace.normalize x,
    inner_self_eq_one_of_norm_eq_one (NormedSpace.norm_normalize hx)⟩
  have he : ((pureEffect v).val * A).trace.re ≤ ((pureEffect v).val * B).trace.re :=
    (ENNReal.ofReal_le_ofReal_iff ((Density.pure v).positive.re_trace_mul_nonneg hB)).mp
      (h (pureEffect v))
  have htrace (T : Operator H) : ((pureEffect v).val * T).trace = inner ℂ v.val (T v.val) :=
    (LinearMap.trace_mul_comm ℂ _ _).trans (Density.expectationComplex_pure v T)
  simp only [htrace] at he
  have hv : (‖x‖ : ℂ) • v.val = x := by
    simpa only [Complex.coe_smul] using NormedSpace.norm_smul_normalize x
  rw [inner_re_symm]
  change 0 ≤ (inner ℂ x ((B - A) x)).re
  rw [← hv, map_smul, inner_smul_left, inner_smul_right]
  simp only [Complex.conj_ofReal, Complex.re_ofReal_mul]
  apply mul_nonneg (norm_nonneg x) (mul_nonneg (norm_nonneg x) ?_)
  rwa [LinearMap.sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg]

end QuantumProgram
