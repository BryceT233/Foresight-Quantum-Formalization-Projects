/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Syndrome
public import FQFP.CQM.Qudit.Measurement.Commuting

/-! # Recovery by a finite family of commuting binary checks

Record the sign string, then invert the error representative indexed by it.
The branch law tests the checks directly on corrupted code vectors.
-/

@[expose] public noncomputable section

open scoped TauCeti.DaggerCategory
open CategoryTheory DaggerCategory Qudit

namespace QuantumProgram.ProjectiveRecovery

variable {H L : Qudit} {m r : ℕ} (A : Fin m → Observable H)

/-- Decode the joint sign string and apply the inverse of the indicated unitary. -/
def ofChecks (hs : ∀ i, (A i).val * (A i).val = 1)
    (hc : ∀ i j, Commute (A i).val (A j).val) (labels : Fin r ≃ (Fin m → Bool))
    (E : Fin r → UnitaryProgram H) : ProjectiveRecovery H r where
  syndrome i := Observable.jointProjector A (labels i)
  isStarProjection_syndrome i := Observable.isStarProjection_jointProjector A (labels i) hs hc
  sum_syndrome := (Equiv.sum_comp labels (Observable.jointProjector A)).trans
    (Observable.sum_jointProjector A)
  correction i := .gateHom .whole (E i).denoteHom†

variable (hs : ∀ i, (A i).val * (A i).val = 1) (hc : ∀ i j, Commute (A i).val (A j).val)
  (labels : Fin r ≃ (Fin m → Bool)) (E : Fin r → UnitaryProgram H)

/-- The measured record contains the entire joint syndrome, up to relabeling. -/
theorem ofChecks_measure :
    (ofChecks A hs hc labels E).toProgram.measure =
      (Observable.jointInstrument A hs hc).reindex labels := by
  apply Instrument.ext
  funext i
  apply CPMap.ext
  exact (Observable.jointInstrument_branch A (labels i) hs hc).symm

/-- Each matching branch restores the encoded amplitude. Other branches vanish. -/
theorem ofChecks_corrects (V : L ⟶ H)
    (h : ∀ j v k, (A k).val ((E j).toOperator (V.hom v)) =
      (if labels j k then -1 else 1 : ℂ) • (E j).toOperator (V.hom v))
    (i j : Fin r) :
    (ofChecks A hs hc labels E).branchOperator i ∘ₗ (E j).toOperator ∘ₗ V.hom =
      (if i = j then 1 else 0 : ℂ) • V.hom := by
  apply LinearMap.ext
  intro v
  change (E i).toOperator.adjoint
    (Observable.jointProjector A (labels i) ((E j).toOperator (V.hom v))) =
      (if i = j then 1 else 0 : ℂ) • V.hom v
  rw [Observable.jointProjector_apply_of_eigen _ _ (h j v)]
  simp only [labels.injective.eq_iff]
  split
  · subst j
    rw [one_smul]
    exact hom_adjoint_apply_of_isIsometry (E i).denoteHom _
  · rw [map_zero, zero_smul]

end QuantumProgram.ProjectiveRecovery
