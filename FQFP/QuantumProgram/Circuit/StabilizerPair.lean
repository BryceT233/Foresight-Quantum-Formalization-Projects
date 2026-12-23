/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Syndrome
public import FQFP.CQM.Qudit.Measurement.Involution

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

/-- The product is projective because the two checks commute. -/
theorem isStarProjection_projector (b : Bool × Bool) : IsStarProjection (s.projector b) := by
  apply (s.second.isStarProjection_signProjector s.second_sq b.2).mul
    (s.first.isStarProjection_signProjector s.first_sq b.1)
  unfold Observable.signProjector
  exact (((Commute.one_left _).add_left (((Commute.one_right _).add_right
    (s.commute.symm.smul_right _)).smul_left _)).smul_left _).smul_right _

/-- The four joint outcomes exhaust the input space. -/
theorem sum_projector : ∑ b, s.projector b = 1 := by
  have sum (A : Observable H) : ∑ b, A.signProjector b = 1 := by
    rw [Fintype.sum_bool, Observable.signProjector, Observable.signProjector,
      ← smul_add, add_add_add_comm]
    simp [← two_smul ℂ]
  simp only [Fintype.sum_prod_type, projector, ← Finset.sum_mul, sum, one_mul]

/-- Joint syndrome measurement followed by the inverse of the indicated error. -/
def recovery : ProjectiveRecovery H 4 where
  syndrome i := s.projector (labels i)
  isStarProjection_syndrome _ := s.isStarProjection_projector _
  sum_syndrome := (Equiv.sum_comp labels s.projector).trans s.sum_projector
  correction i := .gateHom .whole (E i).denoteHom†

/-- The projective instrument implements both binary measurements, including state updates. -/
theorem measure_eq_bind :
    (s.recovery labels E).toProgram.measure =
      ((s.first.signInstrument s.first_sq).bind fun _ =>
        s.second.signInstrument s.second_sq).reindex labels := by
  apply Instrument.ext
  funext i
  apply CPMap.ext
  change Superoperator.conjugate (s.projector (labels i)) =
    (s.second.signInstrument s.second_sq).branch (labels i).2 ∘ₗ
      (s.first.signInstrument s.first_sq).branch (labels i).1
  rw [Observable.signInstrument_branch, Observable.signInstrument_branch,
    ← Superoperator.conjugate_comp]
  rfl

private theorem select (A : Observable H) (b c : Bool) (x : H.state)
    (h : A.val x = (if c then -1 else 1 : ℂ) • x) :
    A.signProjector b x = if b = c then x else 0 := by
  rw [Observable.signProjector, LinearMap.smul_apply, LinearMap.add_apply,
    one_apply_eq_self, LinearMap.smul_apply, h, smul_smul]
  cases b <;> cases c <;> simp [← two_smul ℂ, inv_smul_smul₀]

/-- Each matching branch restores the encoded amplitude. All other branches vanish. -/
theorem corrects (V : L ⟶ H)
    (h₁ : ∀ j v, s.first.val ((E j).toOperator (V.hom v)) =
      (if (labels j).1 then -1 else 1 : ℂ) • (E j).toOperator (V.hom v))
    (h₂ : ∀ j v, s.second.val ((E j).toOperator (V.hom v)) =
      (if (labels j).2 then -1 else 1 : ℂ) • (E j).toOperator (V.hom v))
    (i j : Fin 4) :
    (s.recovery labels E).branchOperator i ∘ₗ (E j).toOperator ∘ₗ V.hom =
      (if i = j then 1 else 0 : ℂ) • V.hom := by
  apply LinearMap.ext
  intro v
  change (E i).toOperator.adjoint (s.projector (labels i) ((E j).toOperator (V.hom v))) =
    (if i = j then 1 else 0 : ℂ) • V.hom v
  rw [projector, mul_apply_eq_comp, select _ _ _ _ (h₁ j v)]
  split
  · rename_i h
    rw [select _ _ _ _ (h₂ j v)]
    split
    · rename_i h'
      obtain rfl := labels.injective (Prod.ext h h')
      rw [ite_eq_left rfl, one_smul]
      exact hom_adjoint_apply_of_isIsometry (E i).denoteHom _
    · rename_i h'
      have hn : i ≠ j := by rintro rfl; exact h' rfl
      simp [hn]
  · rename_i h
    have hn : i ≠ j := by rintro rfl; exact h rfl
    simp [hn]

end StabilizerPair

end QuantumProgram
