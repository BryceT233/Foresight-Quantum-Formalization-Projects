/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Semantics.Output.Terminal
public import FQFP.CQM.Qudit.Channel.Process.Semiadditive
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension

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

private def identityProcess (H : Qudit) : CPMap H H := (QuantumChannel.id H).toCPMap

private def compProcess (f g : CPMap H H) : CPMap H H :=
  ⟨g.toSuperoperator ∘ₗ f.toSuperoperator, g.completelyPositive.comp f.completelyPositive⟩

variable [DecidableEq Store]

private def terminalProcessAt (τ : Store) :
    ℕ → Option (Command Store Cell H) → Store → CPMap H H
  | 0, none, σ => if σ = τ then identityProcess H else 0
  | 0, some _, _ | _ + 1, none, _ => 0
  | n + 1, some p, σ => (((p.transitions σ).getD []).map fun t =>
      compProcess t.process (terminalProcessAt τ n t.control t.store)).sum

private theorem terminalOpAt_succ (c : Configuration Store Cell H) (n : ℕ) (τ : Store) :
    c.terminalOpAt (n + 1) τ = (c.next.map (·.terminalOpAt n τ)).sum := by
  rw [Configuration.terminalOpAt, Configuration.frontier_succ, List.filter_flatMap,
    List.map_flatMap, List.flatMap_def, List.sum_flatten]
  simp only [List.map_map, Function.comp_def, Configuration.terminalOpAt]

private theorem apply_terminalProcessAt (c : Configuration Store Cell H) (n : ℕ) (τ : Store) :
    (terminalProcessAt τ n c.control c.state.store).toSuperoperator c.state.op =
      c.terminalOpAt n τ := by
  induction n generalizing c with
  | zero =>
    obtain ⟨_ | p, s⟩ := c
    · by_cases h : s.store = τ
      · simp [terminalProcessAt, Configuration.terminalOpAt, Configuration.frontier, h,
          identityProcess, QuantumChannel.toCPMap, QuantumChannel.id]
      · simp only [terminalProcessAt, Configuration.terminalOpAt,
          Configuration.frontier, List.filter_cons, Option.isNone, h, decide_false, Bool.and_false,
          List.filter_nil]
        rfl
    · rfl
  | succ n ih =>
    rw [terminalOpAt_succ]
    obtain ⟨_ | p, s⟩ := c
    · rfl
    change _ = ((p.step s).map _).sum
    rw [Command.step, List.map_map]
    simp only [terminalProcessAt]
    induction (p.transitions s.store).getD [] with
    | nil => rfl
    | cons t ts hts =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply] at hts ⊢
      change (terminalProcessAt τ n t.control t.store).toSuperoperator
        (t.process.toSuperoperator s.op) + _ = _
      rw [← ih (t.apply s), ← hts]
      rfl

private theorem summable_trace_terminalProcessAt (p : Command Store Cell H) (σ τ : Store)
    (A : Operator H) (hA : A.IsPositive) :
    Summable fun n => ((terminalProcessAt τ n (some p) σ).toSuperoperator A).trace.re := by
  let c : Configuration Store Cell H := ⟨some p, ⟨σ, A, hA⟩⟩
  simp_rw [show ∀ n, (terminalProcessAt τ n (some p) σ).toSuperoperator A =
    c.terminalOpAt n τ from fun n => apply_terminalProcessAt c n τ]
  exact (Complex.reCLM.hasSum ((LinearMap.trace ℂ H.state).toContinuousLinearMap.hasSum
    (c.hasSum_terminalOpAt τ))).summable

private theorem summable_norm_choi_terminalProcessAt (p : Command Store Cell H) (σ τ : Store) :
    Summable fun n =>
      ‖Superoperator.choi (stdOrthonormalBasis ℂ H.state)
        (terminalProcessAt τ n (some p) σ).toSuperoperator‖ := by
  let b := stdOrthonormalBasis ℂ H.state
  let F (n : ℕ) := (terminalProcessAt τ n (some p) σ).toSuperoperator
  have htrace (n : ℕ) : (Superoperator.choi b (F n)).trace.re =
      ∑ i, (F n (Operator.outer (b i) (b i))).trace.re := by
    have htr : (Operator.partialTraceLeft (Superoperator.choi b (F n))).trace =
        (Superoperator.choi b (F n)).trace := LinearMap.trace_partialTraceLeft _
    rw [← htr]
    change (LinearMap.trace ℂ _ _).re = _
    rw [LinearMap.trace_eq_sum_inner _ b]
    simp only [Superoperator.inner_partialTraceLeft_choi, Complex.re_sum]
  have hs : Summable fun n => ∑ i, (F n (Operator.outer (b i) (b i))).trace.re :=
    summable_sum fun i _ =>
      summable_trace_terminalProcessAt p σ τ _ (Operator.isPositive_outer (b i))
  refine hs.of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← htrace]
  exact Operator.norm_le_re_trace_of_isPositive
    ((terminalProcessAt τ n (some p) σ).completelyPositive.choi_positive b)

private def terminalProcessAtCLM (p : Command Store Cell H) (σ τ : Store) (n : ℕ) :
    Operator H →L[ℂ] Operator H :=
  (terminalProcessAt τ n (some p) σ).toSuperoperator.toContinuousLinearMap

private theorem summable_terminalProcessAtCLM (p : Command Store Cell H) (σ τ : Store) :
    Summable (terminalProcessAtCLM p σ τ) := by
  let b := stdOrthonormalBasis ℂ H.state
  let toChoi := (Superoperator.choi (K := H) b).comp
    (ContinuousLinearMap.coeLM ℂ : (Operator H →L[ℂ] Operator H) →ₗ[ℂ] Superoperator H H)
  have hinj : Function.Injective toChoi := fun f g h =>
    ContinuousLinearMap.ext fun x => LinearMap.congr_fun ((Superoperator.choi_injective b) h) x
  obtain ⟨K, _, hK⟩ := toChoi.injective_iff_antilipschitz.mp hinj
  refine ((summable_norm_choi_terminalProcessAt p σ τ).mul_left (K : ℝ)).of_norm_bounded
    fun n => hK.le_mul_norm (map_zero toChoi) _

/-- The successful process from input store `σ` to final store `τ`, acting linearly on operators. -/
@[no_expose] def Command.outputProcess (p : Command Store Cell H) (σ τ : Store) : CPMap H H := by
  let F := ∑' n, terminalProcessAtCLM p σ τ n
  refine ⟨F.toLinearMap, ?_⟩
  let b := stdOrthonormalBasis ℂ H.state
  rw [Superoperator.isCompletelyPositive_iff_choi_positive b]
  let choi := ((Superoperator.choi (K := H) b).comp
    (ContinuousLinearMap.coeLM ℂ : (Operator H →L[ℂ] Operator H) →ₗ[ℂ]
      Superoperator H H)).toContinuousLinearMap
  have hsum := choi.hasSum (summable_terminalProcessAtCLM p σ τ).hasSum
  apply LinearMap.nonneg_iff_isPositive.mp
  exact isClosed_Ici.mem_of_tendsto hsum (Eventually.of_forall fun s => by
    rw [Set.mem_Ici]
    apply Finset.sum_nonneg
    intro n _
    exact LinearMap.nonneg_iff_isPositive.mpr
      ((terminalProcessAt τ n (some p) σ).completelyPositive.choi_positive b))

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
  process σ τ := ⟨Superoperator.tensor (K.process σ τ).toSuperoperator LinearMap.id,
    (K.process σ τ).completelyPositive.tensor_id R⟩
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
