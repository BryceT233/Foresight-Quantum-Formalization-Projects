/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Semantics.Output.Terminal
public import FQFP.CQM.Qudit.Channel.Process.Semiadditive
import FQFP.QuantumProgram.Semantics.Output.Seq
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-!
# Completely positive terminal semantics

Symbolic steps record the classical successor and its completely positive map. Summing
successful executions gives a trace-nonincreasing family of processes indexed by the initial
and final stores. This semantics supports amplification by an arbitrary quantum reference.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Filter Qudit
open scoped ENNReal Topology

namespace QuantumProgram

noncomputable section

variable {Store Cell : Type*} {H : Qudit}

variable [DecidableEq Store]

private def terminalProcessAt (τ : Store) :
    ℕ → Option (Command Store Cell H) → Store → CPMap H H
  | 0, none, σ => if σ = τ then CPMap.id H else 0
  | 0, some _, _ | _ + 1, none, _ => 0
  | n + 1, some p, σ => (((p.transitions σ).getD []).map fun t =>
      (terminalProcessAt τ n t.control t.store).comp t.process).sum

private theorem apply_terminalProcessAt (c : Configuration Store Cell H) (n : ℕ) (τ : Store) :
    (terminalProcessAt τ n c.control c.state.store).toSuperoperator c.state.op =
      c.terminalOpAt n τ := by
  induction n generalizing c with
  | zero =>
    obtain ⟨_ | p, s⟩ := c
    · by_cases h : s.store = τ
      · simp [terminalProcessAt, Configuration.terminalOpAt, Configuration.frontier, h,
          CPMap.id]
      · simp only [terminalProcessAt, Configuration.terminalOpAt,
          Configuration.frontier, List.filter_cons, Option.isNone, h, decide_false, Bool.and_false,
          List.filter_nil]
        rfl
    · rfl
  | succ n ih =>
    rw [c.terminalOpAt_succ]
    obtain ⟨_ | p, s⟩ := c
    · rfl
    let eval := (LinearMap.evalAddMonoidHom s.op).comp
      (CPMap.toSuperoperatorHom (H := H) (K := H))
    change eval ((_ : List (CPMap H H)).sum) = ((p.step s).map _).sum
    rw [map_list_sum, Command.step, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun t _ => ih (t.apply s))

private theorem summable_norm_choi_terminalProcessAt (p : Command Store Cell H) (σ τ : Store) :
    Summable fun n =>
      ‖Superoperator.choi (stdOrthonormalBasis ℂ H.state)
        (terminalProcessAt τ n (some p) σ).toSuperoperator‖ := by
  let c : Configuration Store Cell H := ⟨some p, ⟨σ, 1, LinearMap.isPositive_one⟩⟩
  have h (n : ℕ) : (terminalProcessAt τ n (some p) σ).toSuperoperator 1 =
      c.terminalOpAt n τ := apply_terminalProcessAt c n τ
  apply Operator.summable_norm_of_summable_re_trace
    (fun n => (terminalProcessAt τ n (some p) σ).completelyPositive.choi_positive _)
  simpa only [Superoperator.trace_choi, h] using
    (Operator.hasSum_re_trace (c.hasSum_terminalOpAt τ)).summable

private def terminalProcessAtCLM (p : Command Store Cell H) (σ τ : Store) (n : ℕ) :
    Operator H →L[ℂ] Operator H :=
  (terminalProcessAt τ n (some p) σ).toSuperoperator.toContinuousLinearMap

private def choiCLM (H : Qudit) :
    (Operator H →L[ℂ] Operator H) →L[ℂ] Operator (H ⊗ H) :=
  ((Superoperator.choi (stdOrthonormalBasis ℂ H.state)).comp
    (ContinuousLinearMap.coeLM ℂ : (Operator H →L[ℂ] Operator H) →ₗ[ℂ]
      Superoperator H H)).toContinuousLinearMap

private theorem summable_terminalProcessAtCLM (p : Command Store Cell H) (σ τ : Store) :
    Summable (terminalProcessAtCLM p σ τ) := by
  have hinj : Function.Injective (choiCLM H) :=
    (Superoperator.choi_injective _).comp ContinuousLinearMap.coe_injective
  obtain ⟨K, _, hK⟩ := (choiCLM H).toLinearMap.injective_iff_antilipschitz.mp hinj
  refine ((summable_norm_choi_terminalProcessAt p σ τ).mul_left (K : ℝ)).of_norm_bounded
    fun n => hK.le_mul_norm (map_zero _) _

/-- The successful process from input store `σ` to final store `τ`, acting linearly on operators. -/
@[no_expose] def Command.outputProcess (p : Command Store Cell H) (σ τ : Store) : CPMap H H := by
  let F := ∑' n, terminalProcessAtCLM p σ τ n
  refine ⟨F.toLinearMap, ?_⟩
  rw [Superoperator.isCompletelyPositive_iff_choi_positive (stdOrthonormalBasis ℂ H.state)]
  apply LinearMap.nonneg_iff_isPositive.mp
  change 0 ≤ choiCLM H F
  rw [(choiCLM H).map_tsum (summable_terminalProcessAtCLM p σ τ)]
  exact tsum_nonneg fun n => LinearMap.nonneg_iff_isPositive.mpr
    ((terminalProcessAt τ n (some p) σ).completelyPositive.choi_positive _)

/-- On every positive input, the CP semantics gives the same output as the small-step semantics. -/
theorem Command.outputProcess_apply (p : Command Store Cell H) (s : CQState Store H) (τ : Store) :
    (p.outputProcess s.store τ).toSuperoperator s.op =
      (Configuration.mk (some p) s).terminalOp τ := by
  change (∑' n, terminalProcessAtCLM p s.store τ n) s.op = _
  have hsum := (ContinuousLinearMap.apply ℂ (Operator H) s.op).hasSum
    (summable_terminalProcessAtCLM p s.store τ).hasSum
  refine HasSum.unique hsum ?_
  let c := Configuration.mk (some p) s
  have h (n : ℕ) : terminalProcessAtCLM p s.store τ n s.op = c.terminalOpAt n τ :=
    apply_terminalProcessAt c n τ
  simpa only [ContinuousLinearMap.apply_apply, h] using c.hasSum_terminalOpAt τ

/-- To identify a process on all operators, it suffices to check terminal outputs on
positive inputs at the specified initial store. No normalization is required. -/
theorem Command.outputProcess_eq_iff {p : Command Store Cell H} {σ τ : Store}
    {F : Superoperator H H} :
    (p.outputProcess σ τ).toSuperoperator = F ↔
      ∀ s : CQState Store H, s.store = σ → (Configuration.mk (some p) s).terminalOp τ = F s.op := by
  constructor
  · intro h s hs
    rw [← p.outputProcess_apply, hs, h]
  · intro h
    apply LinearMap.ext_on CStarAlgebra.span_nonneg
    intro A hA
    let s : CQState Store H := ⟨σ, A, LinearMap.nonneg_iff_isPositive.mp hA⟩
    exact (p.outputProcess_apply s τ).trans (h s rfl)

/-- If the first command returns only at `μ`, the sequential process is ordinary composition
through that store. The first process may lose trace and the store type may be infinite. -/
theorem Command.outputProcess_seq_of_single {p : Command Store Cell H} {σ μ : Store}
    {F : Superoperator H H} (q : Command Store Cell H) (τ : Store)
    (h : ∀ i, (p.outputProcess σ i).toSuperoperator = if i = μ then F else 0) :
    ((p.seq q).outputProcess σ τ).toSuperoperator = (q.outputProcess μ τ).toSuperoperator ∘ₗ F := by
  apply outputProcess_eq_iff.mpr
  intro s hs
  let c := Configuration.mk (some p) s
  have handover (i : Store) : c.terminalOp i = (if i = μ then F else 0) s.op :=
    outputProcess_eq_iff.mp (h i) s hs
  rw [Configuration.terminalOp_seq]
  simp_rw [← q.outputProcess_apply]
  change (∑' i, (q.outputProcess i τ).toSuperoperator (c.terminalOp i)) = _
  rw [tsum_eq_single μ]
  · rw [handover, ite_eq_left rfl]
    rfl
  · intro i hi
    rw [handover, ite_eq_right hi, LinearMap.zero_apply, map_zero]

/-- Summing the successful processes over final stores consumes at most the initial trace. -/
theorem Command.outputProcess_trace_le (p : Command Store Cell H) (s : CQState Store H) :
    (∑' τ, ENNReal.ofReal ((p.outputProcess s.store τ).toSuperoperator s.op).trace.re) ≤
      s.mass := by
  let c := Configuration.mk (some p) s
  simp_rw [p.outputProcess_apply]
  change (∑' τ, ENNReal.ofReal (c.terminalOp τ).trace.re) ≤ _
  rw [← c.terminatingMass_eq_tsum_trace_terminalOp]
  exact c.terminatingMass_le

/-- A classical–quantum kernel with completely positive transitions and a total trace bound. -/
@[ext]
structure OutputKernel (Store : Type*) (H : Qudit) where
  /-- The completely positive map from the given input store to the given output store. -/
  process : Store → Store → CPMap H H
  /-- The total output trace never exceeds the input trace. -/
  trace_le (s : CQState Store H) :
    (∑' τ, ENNReal.ofReal ((process s.store τ).toSuperoperator s.op).trace.re) ≤ s.mass

/-- Extend a kernel by the identity on a reference system, with the same total trace bound
on joint inputs, including entangled ones. -/
def OutputKernel.withReference (K : OutputKernel Store H) (R : Qudit) :
    OutputKernel Store (H ⊗ R) where
  process σ τ := (K.process σ τ).tensor (CPMap.id R)
  trace_le s := by
    let t : CQState Store H := ⟨s.store, Operator.partialTraceRight s.op,
      s.positive.partialTraceRight⟩
    have ht : t.mass = s.mass :=
      NNReal.eq (congrArg Complex.re (LinearMap.trace_partialTraceRight s.op))
    rw [← ht]
    refine le_trans (le_of_eq ?_) (K.trace_le t)
    apply tsum_congr
    intro τ
    let f := (K.process s.store τ).toSuperoperator
    apply congrArg (fun z : ℂ => ENNReal.ofReal z.re)
    refine (LinearMap.trace_partialTraceRight (Superoperator.tensor f LinearMap.id s.op)).symm.trans
      ?_
    exact congrArg Operator.trace (LinearMap.congr_fun (f.partialTraceRight_tensor_id R) s.op)

/-- The completely positive output kernel of a command, including unbounded loops. -/
def Command.outputKernel (p : Command Store Cell H) : OutputKernel Store H where
  process := p.outputProcess
  trace_le := p.outputProcess_trace_le

end

end QuantumProgram
