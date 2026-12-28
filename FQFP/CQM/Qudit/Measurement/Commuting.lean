/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.Involution
public import FQFP.CQM.Qudit.Measurement.Deferred

/-!
# Joint sign measurements

For commuting self-adjoint involutions, the ordered product of sign projections
is the joint eigenspace projector. Its Lüders instrument implements the sequential
experiment, including zero branches and the empty family. See Nielsen and Chuang,
§10.5.3 for stabilizer measurements.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Qudit.Observable

variable {H : Qudit} {m : ℕ}

/-- The first measurement acts first, hence its projection is on the right. -/
def jointProjector : {k : ℕ} → (Fin k → Observable H) → (Fin k → Bool) → Operator H
  | 0, _, _ => 1
  | _ + 1, A, b => jointProjector (Fin.tail A) (Fin.tail b) * (A 0).signProjector (b 0)

variable (A : Fin m → Observable H) (b : Fin m → Bool)

/-- An operator compatible with all the checks commutes with every branch. -/
theorem commute_jointProjector {X : Operator H} (h : ∀ i, Commute X (A i).val) :
    Commute X (jointProjector A b) := by
  induction m with
  | zero => exact Commute.one_right _
  | succ m ih =>
    rw [jointProjector]
    exact (ih (Fin.tail A) (Fin.tail b) (fun i => h i.succ)).mul_right
      (((Commute.one_right _).add_right ((h 0).smul_right _)).smul_right _)

/-- The ordered branches sum to the identity even before imposing compatibility. -/
theorem sum_jointProjector : ∑ c, jointProjector A c = 1 := by
  induction m with
  | zero => simp [jointProjector]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, jointProjector, Fin.tail_cons, Fin.cons_zero,
      ← Finset.sum_mul, ih, one_mul]
    rw [Fintype.sum_bool, signProjector, signProjector, ← smul_add, add_add_add_comm]
    simp [← two_smul ℂ]

variable (hs : ∀ i, (A i).val * (A i).val = 1)
  (hc : ∀ i j, Commute (A i).val (A j).val)

include hs hc in
/-- Commuting checks yield an orthogonal projector on each branch. -/
theorem isStarProjection_jointProjector : IsStarProjection (jointProjector A b) := by
  induction m with
  | zero => exact IsStarProjection.one (Operator H)
  | succ m ih =>
    rw [jointProjector]
    apply (ih (Fin.tail A) (Fin.tail b) (fun i => hs i.succ)
      (fun i j => hc i.succ j.succ)).mul ((A 0).isStarProjection_signProjector (hs 0) _)
    exact (commute_jointProjector _ _ fun i =>
      ((Commute.one_left _).add_left ((hc 0 i.succ).smul_left _)).smul_left _).symm

include hs hc in
/-- Each check has its recorded eigenvalue on the entire projected subspace. -/
theorem mul_jointProjector (i : Fin m) :
    (A i).val * jointProjector A b = (if b i then -1 else 1 : ℂ) • jointProjector A b := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [jointProjector, ← mul_assoc]
    cases i using Fin.cases with
    | zero =>
      rw [(commute_jointProjector (Fin.tail A) (Fin.tail b) (fun j => hc 0 j.succ)).eq,
        mul_assoc, mul_signProjector _ (hs 0), mul_smul_comm]
    | succ i =>
      have he := ih (Fin.tail A) (Fin.tail b) (fun j => hs j.succ)
        (fun j k => hc j.succ k.succ) i
      exact (congrArg (· * (A 0).signProjector (b 0)) he).trans (smul_mul_assoc ..)

/-- On a simultaneous eigenvector, only the matching sign string survives. -/
theorem jointProjector_apply_of_eigen {c : Fin m → Bool} {v : H.state}
    (h : ∀ i, (A i).val v = (if c i then -1 else 1 : ℂ) • v) :
    jointProjector A b v = if b = c then v else 0 := by
  induction m with
  | zero => simp [jointProjector, Subsingleton.elim b c]
  | succ m ih =>
    have e : (A 0).signProjector (b 0) v = if b 0 = c 0 then v else 0 := by
      rw [signProjector, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self,
        LinearMap.smul_apply, h, smul_smul]
      cases b 0 <;> cases c 0 <;> simp [← two_smul ℂ, inv_smul_smul₀]
    have eq : b = c ↔ b 0 = c 0 ∧ Fin.tail b = Fin.tail c :=
      ((Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).symm.injective.eq_iff).symm.trans
        Prod.ext_iff
    rw [jointProjector, mul_apply_eq_comp, e]
    simp only [eq]
    split
    · rename_i he
      simpa only [he, eq_self, true_and] using
        ih (Fin.tail A) (Fin.tail b) (c := Fin.tail c) (fun i => h i.succ)
    · rename_i he
      simp [he]

include hs hc in
/-- The branch range is precisely the simultaneous eigenspace with the given signs. -/
theorem mem_range_jointProjector_iff (v : H.state) :
    v ∈ LinearMap.range (jointProjector A b) ↔
      ∀ i, (A i).val v = (if b i then -1 else 1 : ℂ) • v := by
  constructor
  · rintro ⟨x, rfl⟩ i
    exact LinearMap.congr_fun (mul_jointProjector A b hs hc i) x
  · intro h
    exact ⟨v, (jointProjector_apply_of_eigen A b (c := b) h).trans (ite_eq_left rfl)⟩

/-- Joint spectral resolution with all sign strings retained as labels. -/
def jointResolution (hs : ∀ i, (A i).val * (A i).val = 1)
    (hc : ∀ i j, Commute (A i).val (A j).val) : OrthogonalResolution H (Fin m → Bool) where
  op c := .of (ofHom (jointProjector A c))
  isStarProjection c := (isStarProjection_iff_hom _).mpr (isStarProjection_jointProjector A c hs hc)
  orthogonal := by
    intro c d h
    apply hom_ext
    apply LinearMap.ext
    intro v
    change jointProjector A d (jointProjector A c v) = 0
    rw [jointProjector_apply_of_eigen A d (c := c) (fun i =>
      LinearMap.congr_fun (mul_jointProjector A c hs hc i) v), ite_eq_right h.symm]
  sum_proj := by
    apply hom_ext
    rw [hom_sum]
    exact sum_jointProjector A

/-- Projective readout of the whole family, preserving coherence inside each sector. -/
def jointInstrument (hs : ∀ i, (A i).val * (A i).val = 1)
    (hc : ∀ i j, Commute (A i).val (A j).val) : Instrument H H (Fin m → Bool) :=
  (POVM.ofOrthogonalResolution (jointResolution A hs hc)).luders

/-- The branch operation includes its probability weight. -/
theorem jointInstrument_branch :
    (jointInstrument A hs hc).branch b = Superoperator.conjugate (jointProjector A b) := by
  apply LinearMap.ext
  intro X
  rw [jointInstrument, POVM.luders_branch_ofOrthogonalResolution]
  change jointProjector A b * X * jointProjector A b =
    jointProjector A b * X * (jointProjector A b).adjoint
  rw [show (jointProjector A b).adjoint = _ from
    (isStarProjection_jointProjector A b hs hc).isSelfAdjoint]

/-- Split off the first binary measurement without discarding its record or state update. -/
theorem jointInstrument_succ (B : Fin (m + 1) → Observable H)
    (hB : ∀ i, (B i).val * (B i).val = 1) (h : ∀ i j, Commute (B i).val (B j).val) :
    jointInstrument B hB h =
      ((B 0).signInstrument (hB 0) |>.bind fun _ =>
        jointInstrument (Fin.tail B) (fun i => hB i.succ) (fun i j => h i.succ j.succ)).reindex
          (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).symm := by
  apply Instrument.ext
  funext c
  apply CPMap.ext
  change (jointInstrument B hB h).branch c =
    (jointInstrument (Fin.tail B) _ _).branch (Fin.tail c) ∘ₗ
      ((B 0).signInstrument (hB 0)).branch (c 0)
  rw [jointInstrument_branch, jointInstrument_branch (Fin.tail B) (Fin.tail c)
    (fun i => hB i.succ) (fun i j => h i.succ j.succ), signInstrument_branch,
    ← Superoperator.conjugate_comp, jointProjector]
  rfl

/-- Two sequential sign measurements realize any Kraus family with the same
ordered products. This also applies when the checks fail to commute. -/
theorem ofOperators_eq_bind_sign {ι : Type*} [Fintype ι]
    (B C : Observable H) (hB : B.val * B.val = 1) (hC : C.val * C.val = 1)
    (e : ι ≃ Bool × Bool) {P : ι → Operator H}
    (hn : ∑ i, (P i).adjoint ∘ₗ P i = 1)
    (hp : ∀ i, P i = C.signProjector (e i).2 * B.signProjector (e i).1) :
    Instrument.ofOperators P hn =
      ((B.signInstrument hB).bind fun _ => C.signInstrument hC).reindex e := by
  apply Instrument.ext
  funext i
  apply CPMap.ext
  change Superoperator.conjugate (P i) =
    (C.signInstrument hC).branch (e i).2 ∘ₗ (B.signInstrument hB).branch (e i).1
  rw [hp, signInstrument_branch, signInstrument_branch, ← Superoperator.conjugate_comp]
  rfl

end Qudit.Observable
