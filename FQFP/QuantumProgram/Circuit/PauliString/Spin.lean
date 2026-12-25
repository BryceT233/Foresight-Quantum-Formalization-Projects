/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.PauliString.Decomposition
public import FQFP.QuantumProgram.Register.Spin

/-!
# Pauli strings on a finite set of spins

Use the same word for a physical interaction, its exponential circuit and its readout.
A set specifies distinct sites. In particular, inserting a site twice does not mean
multiplication by the same Pauli twice.
-/

@[expose] public noncomputable section

open Qudit Qudit.PauliString

namespace QuantumProgram.PauliString

variable {n : ℕ}

/-- Place one Pauli label on a set of sites and identities elsewhere. -/
def onSites (a : Fin 4) (s : Finset (Fin n)) (i : Fin n) : Fin 4 :=
  if i ∈ s then a else 0

theorem toOperator_onSites_empty (a : Fin 4) :
    toOperator (onSites a (∅ : Finset (Fin n))) = 1 := by
  rw [show onSites a (∅ : Finset (Fin n)) = 0 by ext; simp [onSites], toOperator_zero]

private theorem siteProduct_congr {f g : Fin n → Fin 4} (l : List (Fin n))
    (h : ∀ i ∈ l, f i = g i) : siteProduct f l = siteProduct g l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [siteProduct, siteProduct, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

/-- Factor out any site of a same-axis word, in arbitrary tensor order. -/
theorem toOperator_onSites_insert (a : Fin 4) {i : Fin n} {s : Finset (Fin n)} (h : i ∉ s) :
    toOperator (onSites a (insert i s)) =
      (Spin.site i).liftOperator (matrixToEnd (pauli a)).asHom.hom * toOperator (onSites a s) := by
  have hn : (i :: s.toList).Nodup := List.nodup_cons.mpr ⟨by simpa, s.nodup_toList⟩
  have mem {t : Finset (Fin n)} {j : Fin n} (hj : onSites a t j ≠ 0) : j ∈ t :=
    Classical.byContradiction fun he => hj (ite_eq_right he)
  rw [← siteProduct_eq (onSites a (insert i s)) _ hn (fun _ hj => by simpa using mem hj),
    siteProduct, ← siteProduct_eq (onSites a s) _ s.nodup_toList
      (fun _ hj => Finset.mem_toList.mpr (mem hj)),
    siteProduct_congr (f := onSites a (insert i s)) (g := onSites a s) s.toList
      (fun j hj => by simp [onSites, Finset.mem_toList.mp hj]),
    show onSites a (insert i s) i = a by simp [onSites]]
  exact congrArg (· * siteProduct (onSites a s) s.toList)
    (orderedLift_site (fun _ => Qubit) (wire i) 0 (matrixToEnd (pauli a)).asHom.hom)

theorem toOperator_x_insert {i : Fin n} {s : Finset (Fin n)} (h : i ∉ s) :
    toOperator (onSites 1 (insert i s)) = (Spin.x i).val * toOperator (onSites 1 s) :=
  toOperator_onSites_insert 1 h

theorem toOperator_y_insert {i : Fin n} {s : Finset (Fin n)} (h : i ∉ s) :
    toOperator (onSites 2 (insert i s)) = (Spin.y i).val * toOperator (onSites 2 s) :=
  toOperator_onSites_insert 2 h

theorem toOperator_z_insert {i : Fin n} {s : Finset (Fin n)} (h : i ∉ s) :
    toOperator (onSites 3 (insert i s)) = (Spin.z i).val * toOperator (onSites 3 s) :=
  toOperator_onSites_insert 3 h

private theorem product_eigen (a : Fin 4) (s : Finset (Fin n)) (v : UnitState (qubitMemory n))
    (c : Fin n → ℂ) (h : ∀ i, (Spin.site i).liftOperator (matrixToEnd (pauli a)).asHom.hom v.val =
      c i • v.val) :
    toOperator (onSites a s) v.val = (∏ i ∈ s, c i) • v.val := by
  induction s using Finset.induction_on with
  | empty => rw [toOperator_onSites_empty, one_apply_eq_self, Finset.prod_empty, one_smul]
  | @insert i s hi ih =>
    rw [toOperator_onSites_insert _ hi, mul_apply_eq_comp, ih, map_smul, h, smul_smul,
      Finset.prod_insert hi, mul_comm]

theorem x_apply_xProduct (s : Finset (Fin n)) (b : Fin n → Fin 2) :
    toOperator (onSites 1 s) (Spin.xProduct b).val =
      (∏ i ∈ s, if b i = 0 then 1 else -1 : ℂ) • (Spin.xProduct b).val :=
  product_eigen 1 s (Spin.xProduct b) _ (fun i => Spin.x_apply_xProduct i b)

theorem z_apply_zProduct (s : Finset (Fin n)) (b : Fin n → Fin 2) :
    toOperator (onSites 3 s) (Spin.zProduct b).val =
      (∏ i ∈ s, if b i = 0 then 1 else -1 : ℂ) • (Spin.zProduct b).val :=
  product_eigen 3 s (Spin.zProduct b) _ (fun i => Spin.z_apply_zProduct i b)

end QuantumProgram.PauliString
