/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StabilizerRecovery

/-! # Two commuting stabilizers and four unitary error representatives

The syndrome bits select the inverse of the matching error. It suffices to check
the eigenvalues on the corrupted code, without expanding the recovery channel.
-/

@[expose] public noncomputable section

open scoped TauCeti.DaggerCategory
open CategoryTheory DaggerCategory Qudit

namespace QuantumProgram

/-- Two commuting binary observables, measured in the given order. -/
structure StabilizerPair (H : Qudit) where
  /-- First check. -/
  first : Observable H
  /-- Second check. -/
  second : Observable H
  /-- The first check is an involution. -/
  first_sq : first.val * first.val = 1
  /-- The second check is an involution. -/
  second_sq : second.val * second.val = 1
  /-- The two measurements are compatible. -/
  commute : Commute first.val second.val

namespace StabilizerPair

variable {H L : Qudit} (s : StabilizerPair H) (labels : Fin 4 ≃ Bool × Bool)
  (E : Fin 4 → UnitaryProgram H)

/-- Joint eigenspace projector in measurement order. -/
def projector (b : Bool × Bool) : Operator H :=
  s.second.signProjector b.2 * s.first.signProjector b.1

/-- The two checks in execution order. -/
def family : Fin 2 → Observable H := ![s.first, s.second]

/-- Compatibility with the general ordered family, keeping the pair of labels. -/
theorem projector_eq_joint (b : Bool × Bool) :
    s.projector b = Observable.jointProjector s.family ((finTwoArrowEquiv Bool).symm b) := by
  simp only [Observable.jointProjector, one_mul]
  rfl

lemma family_sq (i : Fin 2) : (s.family i).val * (s.family i).val = 1 := by
  fin_cases i
  · exact s.first_sq
  · exact s.second_sq

lemma family_commute (i j : Fin 2) : Commute (s.family i).val (s.family j).val := by
  fin_cases i <;> fin_cases j
  · exact Commute.refl _
  · exact s.commute
  · exact s.commute.symm
  · exact Commute.refl _

/-- The product is projective because the two checks commute. -/
theorem isStarProjection_projector (b : Bool × Bool) : IsStarProjection (s.projector b) := by
  rw [projector_eq_joint]
  exact Observable.isStarProjection_jointProjector _ _ s.family_sq s.family_commute

/-- The four joint outcomes exhaust the input space. -/
theorem sum_projector : ∑ b, s.projector b = 1 := by
  simp only [projector_eq_joint, Equiv.sum_comp, Observable.sum_jointProjector]

/-- Joint syndrome measurement followed by the inverse of the indicated error. -/
def recovery : ProjectiveRecovery H 4 where
  syndrome i := s.projector (labels i)
  isStarProjection_syndrome _ := s.isStarProjection_projector _
  sum_syndrome := (Equiv.sum_comp labels s.projector).trans s.sum_projector
  correction i := .gateHom .whole (E i).denoteHom†

/-- The pair interface and the general construction yield the same recovery,
including the correction chosen for each retained outcome. -/
theorem recovery_eq_ofChecks :
    s.recovery labels E = ProjectiveRecovery.ofChecks s.family s.family_sq s.family_commute
      (labels.trans (finTwoArrowEquiv Bool).symm) E := by
  simp only [recovery, ProjectiveRecovery.ofChecks, projector_eq_joint, Equiv.trans_apply]

/-- The projective instrument implements both binary measurements, including state updates. -/
theorem measure_eq_bind :
    (s.recovery labels E).toProgram.measure =
      ((s.first.signInstrument s.first_sq).bind fun _ =>
        s.second.signInstrument s.second_sq).reindex labels :=
  Observable.ofOperators_eq_bind_sign s.first s.second s.first_sq s.second_sq labels
    (s.recovery labels E).syndrome_normalized (fun _ => rfl)

/-- Each matching branch restores the encoded amplitude. All other branches vanish. -/
theorem corrects (V : L ⟶ H)
    (h₁ : ∀ j v, s.first.val ((E j).toOperator (V.hom v)) =
      (if (labels j).1 then -1 else 1 : ℂ) • (E j).toOperator (V.hom v))
    (h₂ : ∀ j v, s.second.val ((E j).toOperator (V.hom v)) =
      (if (labels j).2 then -1 else 1 : ℂ) • (E j).toOperator (V.hom v))
    (i j : Fin 4) :
    (s.recovery labels E).branchOperator i ∘ₗ (E j).toOperator ∘ₗ V.hom =
      (if i = j then 1 else 0 : ℂ) • V.hom := by
  have he (k : Fin 4) (v : L.state) (a : Fin 2) :
      (s.family a).val ((E k).toOperator (V.hom v)) =
        (if (finTwoArrowEquiv Bool).symm (labels k) a then -1 else 1 : ℂ) •
          (E k).toOperator (V.hom v) := by
    fin_cases a
    · exact h₁ k v
    · exact h₂ k v
  rw [recovery_eq_ofChecks]
  exact ProjectiveRecovery.ofChecks_corrects s.family s.family_sq s.family_commute
    (labels.trans (finTwoArrowEquiv Bool).symm) E V he i j

end StabilizerPair

end QuantumProgram
