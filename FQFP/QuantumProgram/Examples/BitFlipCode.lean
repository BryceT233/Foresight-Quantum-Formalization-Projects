/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Classical.Encoding
public import FQFP.QuantumProgram.Circuit.CliffordT.Basis

/-!
# Three-qubit bit-flip code

The logical basis states become the words 000 and 111. Two parity checks
identify which site disagrees with the other two, without revealing the
logical bit. Outcome zero calls for no correction. Outcome `i.succ` calls
for a Pauli X on site `i`.
-/

@[expose] public noncomputable section

open CategoryTheory DaggerCategory Qudit

namespace QuantumProgram.BitFlipCode

/-- Repeat a single classical bit at all three sites. -/
def repeatBit : Fin 2 ↪ (Fin 3 → Fin 2) where
  toFun b _ := b
  inj' _ _ h := congrFun h 0

/-- The isometric encoder for the three-qubit repetition code. -/
def encode : Qubit ⟶ qubitMemory 3 :=
  basisEmbedding (ZBasis 2) (registerBasis (ZBasis 2) 3) repeatBit

instance : IsIsometry encode := by
  unfold encode
  infer_instance

/-- Encoding preserves the phase of each logical basis vector. -/
theorem encode_basis (b : Fin 2) :
    encode.hom (ZBasis 2 b) = registerBasis (ZBasis 2) 3 (fun _ => b) :=
  basisEmbedding_apply _ _ repeatBit b

/-- On outcome zero do nothing, otherwise flip the indicated site. -/
def correction : Fin 4 → UnitaryProgram (qubitMemory 3) :=
  Fin.cases (.sequence []) fun i => .gate (Register.site (fun _ => Qubit) i) Qubit.pauliX

/-- The four errors considered are precisely the four involutory corrections. -/
def error (i : Fin 4) : Operator (qubitMemory 3) := (correction i).toOperator

/-- Label zero represents the absence of an error. -/
theorem error_zero : error 0 = 1 := rfl

/-- The remaining three labels represent single-site Pauli X errors. -/
theorem error_succ (i : Fin 3) :
    error i.succ = (Register.site (fun _ => Qubit) i).liftOperator Qubit.pauliX.asHom.hom :=
  (Register.liftOperator_hom _ _).symm

/-- Each of the four error operators is unitary. -/
theorem error_mem_unitary (i : Fin 4) : error i ∈ unitary (Operator (qubitMemory 3)) :=
  let e : End (qubitMemory 3) ≃⋆ₐ[ℂ] Operator (qubitMemory 3) :=
    .ofAlgEquiv (endAlgEquiv _) endAlgEquiv_star
  Unitary.map_mem e (correction i).denoteEnd_mem_unitary

/-- Action of a bit flip on an arbitrary computational basis word. -/
theorem error_succ_basis (i : Fin 3) (x : Fin 3 → Fin 2) :
    error i.succ (registerBasis (ZBasis 2) 3 x) =
      registerBasis (ZBasis 2) 3 (Function.update x i (x i + 1)) := by
  rw [error_succ, CliffordT.site_x_basis]

/-- The error on the three classical bits. -/
def flip (i : Fin 4) (x : Fin 3 → Fin 2) : Fin 3 → Fin 2 :=
  Fin.cases x (fun j => Function.update x j (x j + 1)) i

/-- Each error undoes itself. -/
theorem flip_involutive (i : Fin 4) : Function.Involutive (flip i) := by
  intro x
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    have h : x j + 1 + 1 = x j := by generalize x j = a; fin_cases a <;> decide
    simp [flip, h]

/-- A classical flip gives the exact quantum action on every basis vector. -/
theorem error_basis (i : Fin 4) (x : Fin 3 → Fin 2) :
    error i (registerBasis (ZBasis 2) 3 x) = registerBasis (ZBasis 2) 3 (flip i x) := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact error_succ_basis j x

/-- Repeating the indicated flip corrects it, including on superpositions. -/
theorem error_comp_self (i : Fin 4) : error i ∘ₗ error i = 1 := by
  apply (registerBasis (ZBasis 2) 3).toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, error_basis]
  exact congrArg (registerBasis (ZBasis 2) 3) (flip_involutive i x)

/-- The two adjacent parities detect disagreement without learning the repeated bit. -/
def label (x : Fin 3 → Fin 2) : Fin 4 :=
  if x 0 = x 1 then (if x 1 = x 2 then 0 else 3) else (if x 1 = x 2 then 1 else 2)

/-- The classical syndrome identifies the error on both codewords. -/
theorem label_flip_repeatBit (i : Fin 4) (b : Fin 2) : label (flip i (repeatBit b)) = i := by
  fin_cases i <;> fin_cases b <;> decide

/-- Project onto all basis words with a common syndrome before applying a correction. -/
def syndrome : Fin 4 → Operator (qubitMemory 3) :=
  ((POVM.ofBasis (registerBasis (ZBasis 2) 3)).coarseGrain label).op

/-- Each syndrome effect is a projection. -/
theorem isStarProjection_syndrome (i : Fin 4) : IsStarProjection (syndrome i) :=
  POVM.isStarProjection_coarseGrain_ofBasis _ label i

/-- The four syndrome subspaces resolve the identity. -/
theorem sum_syndrome : ∑ i, syndrome i = 1 :=
  ((POVM.ofBasis (registerBasis (ZBasis 2) 3)).coarseGrain label).sum_op

/-- The matching syndrome preserves the entire corrupted code subspace.
Every other outcome annihilates it. -/
theorem syndrome_comp_error (i j : Fin 4) :
    syndrome i ∘ₗ error j ∘ₗ encode.hom =
      (if i = j then 1 else 0 : ℂ) • (error j ∘ₗ encode.hom) := by
  let f : Fin 2 ↪ (Fin 3 → Fin 2) :=
    repeatBit.trans ⟨flip j, (flip_involutive j).injective⟩
  have he : error j ∘ₗ encode.hom = (basisEmbedding (ZBasis 2)
      (registerBasis (ZBasis 2) 3) f).hom := by
    apply (ZBasis 2).toBasis.ext
    intro b
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, encode_basis,
      error_basis, basisEmbedding_apply]
    rfl
  rw [he]
  exact POVM.coarseGrain_ofBasis_comp_basisEmbedding _ _ f label (label_flip_repeatBit j) i

/-- Branchwise amplitude identity for the three-qubit bit-flip recovery. -/
theorem corrects (i j : Fin 4) :
    (correction i).toOperator ∘ₗ syndrome i ∘ₗ error j ∘ₗ encode.hom =
      (if i = j then 1 else 0 : ℂ) • encode.hom := by
  rw [syndrome_comp_error, LinearMap.comp_smul]
  by_cases h : i = j
  · subst j
    rw [← LinearMap.comp_assoc, ← error, error_comp_self]
    rfl
  simp [h]

end QuantumProgram.BitFlipCode
