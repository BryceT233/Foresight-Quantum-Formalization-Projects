/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.BornLaw
public import FQFP.Probability.Branch
public import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Sigma

/-!
# Independent preparations under a shared experimental choice

Index individual shots by any finite type, for example `Σ g, Fin (shots g)`.
Each shot may have its own system and outcome space. Each outcome is kept intact,
so readouts using different bits of one outcome need no independence hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace Qudit.POVM

variable {I : Type*} [Fintype I] {H : I → Qudit} {α : I → Type*}
  [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
  (M : ∀ i, POVM (H i) (α i)) (ρ : ∀ i, Density (H i))

/-- The full record of measurements on independently prepared states. -/
def productBorn : Measure (∀ i, α i) :=
  Measure.pi fun i => ((M i).bornPMF (ρ i)).toMeasure

instance : IsProbabilityMeasure (productBorn M ρ) := by
  unfold productBorn
  infer_instance

/-- Each coordinate has its prescribed Born law. -/
theorem measurePreserving_productBorn (i : I) :
    MeasurePreserving (Function.eval i) (productBorn M ρ) ((M i).bornPMF (ρ i)).toMeasure :=
  measurePreserving_eval (fun j => ((M j).bornPMF (ρ j)).toMeasure) i

theorem iIndepFun_productBorn :
    iIndepFun (fun i (x : ∀ j, α j) => x i) (productBorn M ρ) :=
  iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

theorem productBorn_singleton [∀ i, MeasurableSingletonClass (α i)] (x : ∀ i, α i) :
    productBorn M ρ {x} = ∏ i, ENNReal.ofReal ((M i).probability (ρ i) (x i)) := by
  rw [productBorn, Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ =>
    ((M i).bornPMF (ρ i)).toMeasure_apply_singleton _ (measurableSet_singleton _)

section Branch

variable {B : Type*} {S : B → Type*} [∀ b, Fintype (S b)]
  {K : ∀ b, S b → Qudit} {A : ∀ b, S b → Type*}
  [∀ b i, Fintype (A b i)] [∀ b i, MeasurableSpace (A b i)]
  (p : PMF B) (P : ∀ b i, POVM (K b i) (A b i)) (σ : ∀ b i, Density (K b i))

/-- Draw one branch for all shots. Both the shot indices and their outcome types
may depend on that draw. -/
abbrev branchedBorn : Measure (Σ b, ∀ i, A b i) :=
  p.branchMeasure fun b => productBorn (P b) (σ b)

/-- An arbitrary event on a finite record, including tests of several estimates
computed from the same observations. -/
theorem branchedBorn_apply [∀ b i, MeasurableSingletonClass (A b i)]
    (s : Set (Σ b, ∀ i, A b i)) :
    branchedBorn p P σ s =
      ∑' b, p b * productBorn (P b) (σ b) {x | ⟨b, x⟩ ∈ s} :=
  p.branchMeasure_apply _ (TauCeti.measurableSet_sigma_iff.mpr fun _ =>
    Set.toFinite _ |>.measurableSet)

end Branch

end Qudit.POVM
