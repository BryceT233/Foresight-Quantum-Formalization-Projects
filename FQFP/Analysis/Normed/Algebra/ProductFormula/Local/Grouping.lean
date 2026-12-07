/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Local.Interaction

/-!
# Partitions of labelled interactions
-/

@[expose] public noncomputable section

open Finset
namespace TrotterError.Interaction

variable {N : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
variable {D : LocalAlgebras N A} {ι : Type} [Fintype ι]

/-- Pool a family of decompositions, retaining every atomic label and its group. -/
def pooled (K : ι → Interaction D) : Interaction D where
  Label := Σ j, (K j).Label
  support i := (K i.1).support i.2
  term i := (K i.1).term i.2
  supported i := (K i.1).supported i.2
  hermitian i := (K i.1).hermitian i.2

theorem pooled_total (K : ι → Interaction D) : (pooled K).total = ∑ j, (K j).total := by
  exact Fintype.sum_sigma (fun a : Σ j, (K j).Label ↦ (K a.1).term a.2)

/-- Restrict an interaction to one fiber of the assignment of atoms to groups. -/
def groupBy [DecidableEq ι] (H : Interaction D) (label : H.Label → ι) (j : ι) : Interaction D where
  Label := {i : H.Label // label i = j}
  support i := H.support i
  term i := H.term i
  supported i := H.supported i
  hermitian i := H.hermitian i

omit [Fintype ι] in
/-- A bijective assignment puts exactly one original atom in each group. -/
theorem groupBy_equiv_total [DecidableEq ι] (H : Interaction D) (label : H.Label ≃ ι) (j : ι) :
    (H.groupBy label j).total = H.term (label.symm j) := by
  let i : (H.groupBy label j).Label := ⟨label.symm j, label.apply_symm_apply j⟩
  have he (b : (H.groupBy label j).Label) : b = i :=
    Subtype.ext (label.injective (b.property.trans (label.apply_symm_apply j).symm))
  rw [total, sum_eq_single i (fun b _ h ↦ False.elim (h (he b))) (by simp)]
  rfl

theorem pooled_groupBy_total [DecidableEq ι] (H : Interaction D) (label : H.Label → ι) :
    (pooled (H.groupBy label)).total = H.total :=
  (Equiv.sigmaFiberEquiv label).sum_comp H.term

theorem pooled_groupBy_strength [DecidableEq ι] (H : Interaction D) (label : H.Label → ι)
    (a : Fin N) : (pooled (H.groupBy label)).strength a = H.strength a :=
  (Equiv.sigmaFiberEquiv label).sum_comp (fun i ↦ if a ∈ H.support i then ‖H.term i‖ else 0)

theorem bounded_pooled_groupBy [DecidableEq ι] (H : Interaction D) (label : H.Label → ι)
    {k : ℕ} {g : ℝ} (hb : H.Bounded k g) : (pooled (H.groupBy label)).Bounded k g :=
  ⟨fun i ↦ hb.1 i.2.val, fun a ↦ (pooled_groupBy_strength H label a).le.trans (hb.2 a)⟩

end TrotterError.Interaction
