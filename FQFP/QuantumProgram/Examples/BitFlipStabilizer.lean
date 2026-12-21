/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.BitFlipCode
public import FQFP.CQM.Qudit.Measurement.Deferred

/-!
# Stabilizer readout of the three-qubit bit-flip code

The commuting observables Z₀Z₁ and Z₁Z₂ measure adjacent parities. Their joint
projectors are exactly the four syndrome projectors of the recovery program.
The joint +1 space is the range of the encoder.
-/

@[expose] public noncomputable section

open CategoryTheory Qudit

namespace QuantumProgram.BitFlipCode

private abbrev ket (x : Fin 3 → Fin 2) := registerBasis (ZBasis 2) 3 x

/-- Pauli Z acting on a single physical qubit. -/
def siteZ (i : Fin 3) : Operator (qubitMemory 3) :=
  (Register.site (fun _ => Qubit) i).liftOperator Qubit.pauliZ.asHom.hom

/-- Pauli Z on both endpoints of an edge of the three-site register. -/
def stabilizer (e : Fin 2) : Operator (qubitMemory 3) :=
  siteZ e.castSucc * siteZ e.succ

private theorem commute_siteZ (i j : Fin 3) : Commute (siteZ i) (siteZ j) := by
  by_cases h : i = j
  · subst j
    exact Commute.refl _
  exact (Register.disjoint_site (fun _ => Qubit) h).commute_liftOperator _ _

/-- Both parity checks are self-adjoint. -/
theorem isSelfAdjoint_stabilizer (e : Fin 2) : IsSelfAdjoint (stabilizer e) := by
  have hz (i : Fin 3) : IsSelfAdjoint (siteZ i) :=
    (isSelfAdjoint_hom Qubit.isSelfAdjoint_pauliZ).map
      (Register.site (fun _ => Qubit) i).liftOperator
  exact ((hz _).commute_iff (hz _)).mp (commute_siteZ _ _)

/-- The two stabilizer observables commute even though they share a site. -/
theorem commute_stabilizer (e f : Fin 2) : Commute (stabilizer e) (stabilizer f) := by
  have h (i : Fin 3) : Commute (siteZ i) (stabilizer f) :=
    (commute_siteZ i _).mul_right (commute_siteZ i _)
  exact (h _).mul_left (h _)

private theorem siteZ_basis (i : Fin 3) (x : Fin 3 → Fin 2) :
    siteZ i (ket x) = (if x i = 0 then 1 else -1 : ℂ) • ket x := by
  rw [siteZ, ket, Register.liftOperator_hom, registerBasis_apply]
  refine Register.liftHom_site_productState_eigen (fun _ => Qubit) i Qubit.pauliZ.asHom
    (fun j => UnitState.ofBasis (ZBasis 2) (x j)) ?_
  change Qubit.pauliZ.asHom.hom (ZBasis 2 (x i)) = _ • ZBasis 2 (x i)
  rw [Qubit.pauliZ_basis]
  split <;> simp

/-- Adjacent equal bits give eigenvalue +1, unequal bits give −1. -/
theorem stabilizer_basis (e : Fin 2) (x : Fin 3 → Fin 2) :
    stabilizer e (registerBasis (ZBasis 2) 3 x) =
      (if x e.castSucc = x e.succ then 1 else -1 : ℂ) • registerBasis (ZBasis 2) 3 x := by
  change siteZ e.castSucc (siteZ e.succ (ket x)) = (_ : ℂ) • ket x
  rw [siteZ_basis, map_smul, siteZ_basis, smul_smul]
  congr 1
  generalize x e.castSucc = a
  generalize x e.succ = b
  fin_cases a <;> fin_cases b <;> simp

/-- A syndrome has odd parity across an edge exactly when that edge contains the flip. -/
def oddParity (e : Fin 2) (i : Fin 4) : Bool :=
  decide (i = e.castSucc.succ ∨ i = e.succ.succ)

/-- The pair of parity readings determines the syndrome. -/
theorem oddParity_eq_iff (i j : Fin 4) :
    oddParity 0 i = oddParity 0 j ∧ oddParity 1 i = oddParity 1 j ↔ i = j := by
  revert i j
  decide

private theorem sign_label (e : Fin 2) (x : Fin 3 → Fin 2) :
    (if oddParity e (label x) then -1 else 1 : ℂ) =
      (if x e.castSucc = x e.succ then 1 else -1 : ℂ) := by
  have h : oddParity e (label x) = decide (x e.castSucc ≠ x e.succ) := by
    revert e x
    decide
  rw [h]
  by_cases hx : x e.castSucc = x e.succ <;> simp [hx]

/-- Every vector in the syndrome subspace gives the same stabilizer reading. -/
theorem stabilizer_mul_syndrome (e : Fin 2) (i : Fin 4) :
    stabilizer e * syndrome i = (if oddParity e i then -1 else 1 : ℂ) • syndrome i := by
  apply (registerBasis (ZBasis 2) 3).toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, LinearMap.smul_apply,
    syndrome, POVM.coarseGrain_ofBasis_apply]
  split
  · rename_i h
    rw [← h, sign_label, stabilizer_basis]
  · simp

/-- The two stabilizers are involutions. -/
theorem stabilizer_mul_self (e : Fin 2) : stabilizer e * stabilizer e = 1 := by
  apply (registerBasis (ZBasis 2) 3).toBasis.ext
  intro x
  by_cases h : x e.castSucc = x e.succ <;>
    simp [mul_apply_eq_comp, stabilizer_basis, h]

/-- The spectral projector for the indicated parity of a single check.
A true bit selects eigenvalue −1. -/
def parityProjector (e : Fin 2) (b : Bool) : Operator (qubitMemory 3) :=
  (2 : ℂ)⁻¹ • (1 + (if b then -1 else 1 : ℂ) • stabilizer e)

/-- Selecting one parity retains exactly the matching syndromes. -/
theorem parityProjector_mul_syndrome (e : Fin 2) (b : Bool) (i : Fin 4) :
    parityProjector e b * syndrome i = if b = oddParity e i then syndrome i else 0 := by
  rw [parityProjector, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc,
    stabilizer_mul_syndrome, smul_smul]
  cases b <;> cases oddParity e i <;>
    simp [← two_smul ℂ, inv_smul_smul₀]

/-- Each parity measurement has projective effects. -/
theorem isStarProjection_parityProjector (e : Fin 2) (b : Bool) :
    IsStarProjection (parityProjector e b) := by
  refine ⟨?_, ?_⟩
  · change parityProjector e b * parityProjector e b = parityProjector e b
    conv_lhs => rw [← mul_one (_ * _)]
    conv_rhs => rw [← mul_one (parityProjector e b)]
    rw [← sum_syndrome, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : b = oddParity e i <;> simp [mul_assoc, parityProjector_mul_syndrome, h]
  · cases b <;>
      simp [parityProjector, IsSelfAdjoint, (isSelfAdjoint_stabilizer e).star_eq]

/-- Measuring both parities gives exactly the projectors used for coherent recovery. -/
theorem syndrome_eq_parityProjector_mul (i : Fin 4) :
    syndrome i = parityProjector 0 (oddParity 0 i) * parityProjector 1 (oddParity 1 i) := by
  conv_rhs => rw [← mul_one (_ * _), ← sum_syndrome, Finset.mul_sum]
  simp only [mul_assoc, parityProjector_mul_syndrome, mul_ite, mul_zero]
  simp [← ite_and, and_comm, oddParity_eq_iff]

/-- Measuring either stabilizer gives a complete two-outcome instrument. -/
def parityInstrument (e : Fin 2) : Instrument (qubitMemory 3) (qubitMemory 3) Bool :=
  .ofOperators (parityProjector e) (by
    have h (b : Bool) : (parityProjector e b).adjoint ∘ₗ parityProjector e b =
        parityProjector e b := by
      have hp := isStarProjection_parityProjector e b
      rw [show (parityProjector e b).adjoint = parityProjector e b from hp.isSelfAdjoint]
      exact hp.isIdempotentElem.eq
    rw [Fintype.sum_bool, h, h, parityProjector, parityProjector, ← smul_add, add_add_add_comm]
    simp [← two_smul ℂ])

/-- The two parity bits in measurement order distinguish the four possible labels. -/
def parityEquiv : Fin 4 ≃ Bool × Bool where
  toFun i := (oddParity 0 i, oddParity 1 i)
  invFun x := if x.1 then (if x.2 then 2 else 1) else (if x.2 then 3 else 0)
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> decide

/-- Measuring Z₀Z₁ followed by Z₁Z₂ implements the four-outcome syndrome instrument,
including the full conditional quantum updates. -/
theorem syndromeInstrument_eq_bind_parities
    (hn : ∑ i, (syndrome i).adjoint ∘ₗ syndrome i = 1) :
    Instrument.ofOperators syndrome hn =
      ((parityInstrument 0).bind fun _ => parityInstrument 1).reindex parityEquiv := by
  apply Instrument.ext
  funext i
  apply CPMap.ext
  change Superoperator.conjugate (syndrome i) =
    Superoperator.conjugate (parityProjector 1 (oddParity 1 i)) ∘ₗ
      Superoperator.conjugate (parityProjector 0 (oddParity 0 i))
  rw [← Superoperator.conjugate_comp]
  apply congrArg Superoperator.conjugate
  have h := congrArg star (syndrome_eq_parityProjector_mul i)
  rw [(isStarProjection_syndrome i).isSelfAdjoint.star_eq, star_mul,
    (isStarProjection_parityProjector _ _).isSelfAdjoint.star_eq,
    (isStarProjection_parityProjector _ _).isSelfAdjoint.star_eq] at h
  exact h

/-- The zero-syndrome projector is the projection onto the encoded qubit. -/
theorem syndrome_zero : syndrome 0 = encode.hom ∘ₗ encode.hom.adjoint := by
  apply (registerBasis (ZBasis 2) 3).toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis, syndrome, POVM.coarseGrain_ofBasis_apply,
    LinearMap.comp_apply]
  split
  · rename_i h
    have he : x = fun _ => x 0 := by
      have h₀ : x 0 = x 1 ∧ x 1 = x 2 := by
        unfold label at h
        split_ifs at h <;> simp_all
      funext i
      fin_cases i <;> simp [h₀.1, h₀.2]
    rw [he, ← encode_basis, hom_adjoint_apply_of_isIsometry]
  · rename_i h
    have hz : encode.hom.adjoint (ket x) = 0 := by
      apply InnerProductSpace.ext_inner_left_basis (ZBasis 2).toBasis
      intro b
      have hb : (fun _ : Fin 3 => b) ≠ x := by
        rintro rfl
        exact h (by simp [label])
      rw [LinearMap.adjoint_inner_right, OrthonormalBasis.coe_toBasis, encode_basis,
        (registerBasis (ZBasis 2) 3).inner_eq_zero hb, inner_zero_right]
    rw [show encode.hom.adjoint _ = 0 from hz, map_zero]

/-- A physical state vector encodes a logical qubit exactly when both checks fix it. -/
theorem mem_range_encode_iff (v : (qubitMemory 3).state) :
    v ∈ LinearMap.range encode.hom ↔ ∀ e, stabilizer e v = v := by
  constructor
  · rintro ⟨u, rfl⟩ e
    have hv : syndrome 0 (encode.hom u) = encode.hom u := by
      rw [syndrome_zero, LinearMap.comp_apply, hom_adjoint_apply_of_isIsometry]
    have h := LinearMap.congr_fun (stabilizer_mul_syndrome e 0) (encode.hom u)
    have hz : oddParity e 0 = false := by fin_cases e <;> decide
    simpa only [mul_apply_eq_comp, hv, hz, Bool.false_eq_true, ite_false, one_smul] using h
  · intro h
    have hp (e : Fin 2) : parityProjector e false v = v := by
      simp [parityProjector, h, ← two_smul ℂ]
    refine ⟨encode.hom.adjoint v, ?_⟩
    change (encode.hom ∘ₗ encode.hom.adjoint) v = v
    rw [← syndrome_zero, syndrome_eq_parityProjector_mul, mul_apply_eq_comp]
    change parityProjector 0 false (parityProjector 1 false v) = v
    rw [hp, hp]

end QuantumProgram.BitFlipCode
