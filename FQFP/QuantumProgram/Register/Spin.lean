/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Register.Locality
public import FQFP.CQM.Qudit.Measurement.Involution
public import FQFP.CQM.Qudit.State.Pure.Qubit

/-!
# Local spins on ordered qubit registers

We use Pauli normalization (eigenvalues ±1). A zero bit selects the positive
eigenstate in either basis. Occupation selects the negative Z eigenstate.
-/

@[expose] public noncomputable section

open CategoryTheory Qudit

namespace QuantumProgram

/-- Extend an observable by the identity outside a register. -/
def Register.liftObservable {H K : Qudit} (r : Register H K) (A : Observable K) : Observable H :=
  ⟨r.liftOperator A.val, A.prop.map r.liftOperator⟩

/-- Multiply two observables on disjoint registers, which may have different dimensions. -/
def Register.Disjoint.interaction {H K L : Qudit} {r : Register H K} {s : Register H L}
    (h : r.Disjoint s) (A : Observable K) (B : Observable L) : Observable H :=
  ⟨_, ((r.liftObservable A).prop.commute_iff (s.liftObservable B).prop).mp
    (h.commute_liftOperator A.val B.val)⟩

namespace Spin

variable {n : ℕ}

/-- Register path to one spin, in tensor order. -/
abbrev site (i : Fin n) := Register.site (fun _ => Qubit) i

/-- Local observables on distinct sites are compatible, regardless of axis. -/
theorem commute_of_ne {i j : Fin n} (h : i ≠ j) (A B : Observable Qubit) :
    Commute ((site i).liftObservable A).val ((site j).liftObservable B).val :=
  (Register.disjoint_site (fun _ => Qubit) h).commute_liftOperator A.val B.val

/-- A two-site interaction with arbitrary local observables on distinct spins. -/
def pair {i j : Fin n} (h : i ≠ j) (A B : Observable Qubit) : Observable (qubitMemory n) :=
  (Register.disjoint_site (fun _ => Qubit) h).interaction A B

/-- Pauli X acting at a single site. -/
def x (i : Fin n) : Observable (qubitMemory n) :=
  (site i).liftObservable ⟨_, isSelfAdjoint_hom Qubit.isSelfAdjoint_pauliX⟩

/-- Pauli Y acting at a single site. -/
def y (i : Fin n) : Observable (qubitMemory n) :=
  (site i).liftObservable ⟨_, isSelfAdjoint_hom Qubit.isSelfAdjoint_pauliY⟩

/-- Pauli Z acting at a single site. -/
def z (i : Fin n) : Observable (qubitMemory n) :=
  (site i).liftObservable ⟨_, isSelfAdjoint_hom Qubit.isSelfAdjoint_pauliZ⟩

private def embed (i : Fin n) : End Qubit →ₐ[ℂ] Operator (qubitMemory n) :=
  (site i).liftOperator.toAlgHom.comp (endAlgEquiv Qubit).toAlgHom

theorem x_mul_self (i : Fin n) : (x i).val * (x i).val = 1 := by
  simpa only [map_mul, map_one] using! congrArg (embed i) Qubit.pauliX_mul_self

theorem y_mul_self (i : Fin n) : (y i).val * (y i).val = 1 := by
  simpa only [map_mul, map_one] using! congrArg (embed i) Qubit.pauliY_mul_self

theorem z_mul_self (i : Fin n) : (z i).val * (z i).val = 1 := by
  simpa only [map_mul, map_one] using! congrArg (embed i) Qubit.pauliZ_mul_self

theorem x_mul_y (i : Fin n) : (x i).val * (y i).val = -((y i).val * (x i).val) := by
  simpa only [map_mul, map_neg] using! congrArg (embed i) Qubit.pauliX_mul_pauliY

theorem z_mul_y (i : Fin n) : (z i).val * (y i).val = -((y i).val * (z i).val) := by
  simpa only [map_mul, map_neg] using! congrArg (embed i) Qubit.pauliZ_mul_pauliY

theorem z_mul_x (i : Fin n) : (z i).val * (x i).val = -((x i).val * (z i).val) := by
  simpa only [map_mul, map_neg] using! congrArg (embed i) Qubit.pauliZ_mul_pauliX

/-- Projector onto the occupied state at site `i`. -/
def occupation (i : Fin n) : Observable (qubitMemory n) :=
  ⟨_, ((z i).isStarProjection_signProjector (z_mul_self i) true).isSelfAdjoint⟩

theorem isStarProjection_occupation (i : Fin n) : IsStarProjection (occupation i).val :=
  (z i).isStarProjection_signProjector (z_mul_self i) true

theorem occupation_val (i : Fin n) :
    (occupation i).val = (2 : ℂ)⁻¹ • (1 - (z i).val) := by
  simp [occupation, Observable.signProjector, sub_eq_add_neg]

/-- Computational product state in site order. -/
def zProduct (b : Fin n → Fin 2) : UnitState (qubitMemory n) :=
  registerProductState (fun _ => Qubit) fun i => UnitState.ofBasis (ZBasis 2) (b i)

/-- Product of plus (0) and minus (1) states in site order. -/
def xProduct (b : Fin n → Fin 2) : UnitState (qubitMemory n) :=
  registerProductState (fun _ => Qubit) fun i =>
    UnitState.map Qubit.H.asHom (UnitState.ofBasis (ZBasis 2) (b i))

theorem z_apply_zProduct (i : Fin n) (b : Fin n → Fin 2) :
    (z i).val (zProduct b).val = (if b i = 0 then 1 else -1 : ℂ) • (zProduct b).val := by
  unfold zProduct
  change (site i).liftOperator Qubit.pauliZ.asHom.hom _ = _
  rw [Register.liftOperator_hom]
  apply Register.liftHom_site_productState_eigen
  change Qubit.pauliZ.asHom.hom (ZBasis 2 (b i)) = _ • ZBasis 2 (b i)
  rw [Qubit.pauliZ_basis]
  split <;> simp

theorem x_apply_xProduct (i : Fin n) (b : Fin n → Fin 2) :
    (x i).val (xProduct b).val = (if b i = 0 then 1 else -1 : ℂ) • (xProduct b).val := by
  unfold xProduct
  change (site i).liftOperator Qubit.pauliX.asHom.hom _ = _
  rw [Register.liftOperator_hom]
  apply Register.liftHom_site_productState_eigen
  change (Qubit.pauliX * Qubit.H).asHom.hom (ZBasis 2 (b i)) =
    _ • Qubit.H.asHom.hom (ZBasis 2 (b i))
  rw [← Qubit.H_mul_pauliZ]
  change Qubit.H.asHom.hom (Qubit.pauliZ.asHom.hom (ZBasis 2 (b i))) = _
  rw [Qubit.pauliZ_basis]
  split <;> simp

theorem occupation_apply_zProduct (i : Fin n) (b : Fin n → Fin 2) :
    (occupation i).val (zProduct b).val =
      if b i = 0 then 0 else (zProduct b).val := by
  rw [occupation_val, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
    z_apply_zProduct]
  split <;> simp [← two_smul ℂ, inv_smul_smul₀]

end Spin

end QuantumProgram
