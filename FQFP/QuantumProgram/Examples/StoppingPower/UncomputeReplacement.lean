/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.StoppingPower.TemporaryAnd
public import FQFP.QuantumProgram.Semantics.ConditionalReplacement

/-!
# Measurement-assisted replacement of inverse AND computation

The measured implementation can replace the unitary inverse on the AND encoding when
the continuation forgets the overwritten integer cell. All quantum effects are observable.
-/

@[expose] public section

open Qudit

namespace QuantumProgram.StoppingPower.TemporaryAnd

open CliffordT

/-- Operators supported on the span of the given states, including mixed inputs. -/
noncomputable def outerSpan {ι : Type*} (state : ι → (qubitMemory 3).state) :
    Submodule ℂ (Operator (qubitMemory 3)) :=
  Submodule.span ℂ {ρ | ∃ c d, ρ = Operator.outer (state c) (state d)}

private theorem trace_wp_gates (gs : List (Instruction 3)) (A : Assertion ℤ (qubitMemory 3))
    (σ : ℤ) (ρ : Operator (qubitMemory 3)) :
    ((wp (Circuit.compile (.ofList gs)) A σ).val * ρ).trace =
      ((A σ).val * Superoperator.conjugate (denote gs) ρ).trace := by
  rw [wp_compile_ofList]
  exact (program gs).toChannel.toCPMap.trace_dual _ _

private theorem trace_wp_erase (A : Assertion ℤ (qubitMemory 3)) (σ : ℤ)
    (ρ : Operator (qubitMemory 3)) :
    ((wp uncompute.compile A σ).val * ρ).trace =
      ∑ i : Fin 2, ((A (i.val : ℤ)).val * Superoperator.conjugate (uncomputeKraus i) ρ).trace := by
  rw [wp_uncompute]
  simp only [QuantumChannel.pullbackEffect, instrumentEffect, CPMap.trace_dual, Finset.sum_mul,
    Operator.trace, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have branch := DFunLike.congr_fun (uncompute_branch i) ρ
  by_cases hi : i = 1
  · simp only [hi, ite_true, CPMap.trace_dual, LinearMap.comp_apply] at branch ⊢
    rw [← branch]
    rfl
  · simp only [hi, ite_false, LinearMap.comp_apply] at branch ⊢
    rw [show (1 : Operator (qubitMemory 3)) = LinearMap.id from rfl,
      Superoperator.conjugate_id, LinearMap.id_apply] at branch
    rw [← branch]
    rfl

/-- On encoded inputs, measured erasure implements the inverse gate list for observations
that forget the classical readout. -/
def uncomputeReplacement : ConditionalReplacement Circuit.compile
    (fun _ ρ => ρ ∈ outerSpan encodedState) (fun A => ∀ σ τ, A σ = A τ)
    (.ofList (inverseBlock computeGates) : Circuit 3) where
  circuit := uncompute
  sound A visible := by
    apply Assertion.AgreeOn.span
    rintro σ _ ⟨c, d, rfl⟩
    rw [trace_wp_erase, trace_wp_gates]
    conv_lhs => enter [2, i]; rw [visible (i.val : ℤ) σ]
    have inv (v) : denote (inverseBlock computeGates) (encodedState v) = cleanState v := by
      rw [← compute_cleanState, ← mul_apply_eq_comp, inverseBlock_mul, one_apply_eq_self]
    rw [Superoperator.conjugate_outer (denote (inverseBlock computeGates)), inv, inv,
      ← uncompute_outer_sum c d]
    simp only [Finset.mul_sum, Operator.trace, map_sum]

/-- The native compute prefix establishes the encoded input condition from a clean target. -/
theorem agreeOn_compute {A B : Assertion ℤ (qubitMemory 3)}
    (h : Assertion.AgreeOn (fun _ ρ => ρ ∈ outerSpan encodedState) A B) :
    Assertion.AgreeOn (fun _ ρ => ρ ∈ outerSpan cleanState)
      (wp compute.compile A) (wp compute.compile B) := by
  apply Assertion.AgreeOn.span
  rintro σ _ ⟨c, d, rfl⟩
  simp only [compute, trace_wp_gates, compute_outer]
  exact h σ _ (Submodule.subset_span ⟨c, d, rfl⟩)

/-- The compute prefix and any readout-insensitive continuation admit measured erasure. -/
theorem replace_inverse_after_compute (post : Command ℤ (Fin 3) (qubitMemory 3))
    (B : Assertion ℤ (qubitMemory 3)) (h : ∀ σ τ, wp post B σ = wp post B τ) :
    Assertion.AgreeOn (fun _ ρ => ρ ∈ outerSpan cleanState)
      (wp (compute.compile.seq (uncompute.compile.seq post)) B)
      (wp (compute.compile.seq ((Circuit.compile (.ofList (inverseBlock computeGates))).seq post))
        B) :=
  uncomputeReplacement.inContext compute.compile post B (fun _ _ => agreeOn_compute) h

end QuantumProgram.StoppingPower.TemporaryAnd
