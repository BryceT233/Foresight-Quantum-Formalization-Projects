/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.ProjectiveRecovery
public import FQFP.CQM.Qudit.ErrorCorrection.Channel

/-!
# Exact correction with the syndrome retained

On a correctable channel each complete syndrome branch is a fixed nonnegative
multiple of the encoding. Thus the classical record is independent of the logical
input and uncorrelated with the corrected state. This includes impossible outcomes.
-/

public section

open CategoryTheory MonoidalCategory DaggerCategory Qudit

namespace QuantumProgram.ProjectiveRecovery

variable {H L : Qudit} {m : ℕ} (p : ProjectiveRecovery H m) {V : L ⟶ H}
  [IsIsometry V] {ι : Type*} [Fintype ι] {E : ι → Operator H}

/-- Correctness of the recovery program after discarding the syndrome is
equivalent to a scalar equation for each syndrome and error. -/
theorem corrects_iff (V : L ⟶ H) [IsIsometry V]
    (hE : ∑ i, (E i).adjoint ∘ₗ E i = 1) :
    ((QuantumChannel.partialTraceRight H (std m)).comp p.toProgram.recordedChannel).Corrects V
      (.ofKraus E hE) ↔ CorrectsErrors V E p.branchOperator := by
  rw [p.forget_record]
  exact (correctsErrors_iff_corrects hE p.normalized).symm

/-- Each observed branch gives the same corrected channel up to a nonnegative
weight, which is independent of the logical state. -/
theorem exists_branch_weight {N : QuantumChannel H H} (h : p.toChannel.Corrects V N)
    (k : Fin m) :
    ∃ w : ℝ, 0 ≤ w ∧
      p.toInstrument.branch k ∘ₗ N.toSuperoperator ∘ₗ Superoperator.conjugate V.hom =
        (w : ℂ) • Superoperator.conjugate V.hom := by
  obtain ⟨n, F, hf, hF⟩ := N.exists_kraus
  have he : N = .ofKraus F hF := QuantumChannel.ext hf
  rw [he] at h
  have hc := (correctsErrors_iff_corrects hF p.normalized).mpr h
  rw [p.toInstrument_branch, hf, Superoperator.kraus_comp_conjugate]
  have hb : Superoperator.conjugate (p.branchOperator k) ∘ₗ
      Superoperator.kraus (fun i => F i ∘ₗ V.hom) =
      Superoperator.kraus (fun i => p.branchOperator k ∘ₗ F i ∘ₗ V.hom) := by
    apply LinearMap.ext
    intro A
    simp only [Superoperator.kraus, Superoperator.conjugate_comp, LinearMap.comp_apply,
      LinearMap.sum_apply, map_sum]
  rw [hb]
  exact Superoperator.exists_nonneg_smul_of_forall_smul (hc k)

/-- The joint output factors into the recovered state and a classical register
whose distribution can be obtained using any other logical input. -/
theorem recorded_eq_tensor {N : QuantumChannel H H} (h : p.toChannel.Corrects V N)
    (ρ σ : Density L) :
    let run := fun τ : Density L => p.toProgram.recordedChannel.map (N.map (τ.map V))
    run ρ = (ρ.map V).tensor (run σ).partialTraceLeft := by
  intro run
  unfold run
  rw [p.recordedChannel_eq_record, Instrument.partialTraceLeft_record]
  apply Density.ext
  rw [QuantumChannel.op_map, Instrument.record_apply, Density.op_tensor,
    Instrument.op_outcomeState, Operator.tensor_sum_right]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨w, _, hw⟩ := p.exists_branch_weight h i
  have hb (τ : Density L) :
      p.toInstrument.branch i (N.map (τ.map V)).op = (w : ℂ) • (τ.map V).op :=
    LinearMap.congr_fun hw τ.op
  rw [hb, Instrument.probability, hb, Density.trace_smul_op, Complex.ofReal_re,
    Operator.tensor_smul_left, Operator.tensor_smul_right]

end QuantumProgram.ProjectiveRecovery
