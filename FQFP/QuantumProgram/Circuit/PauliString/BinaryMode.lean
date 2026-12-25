/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module


public import FQFP.QuantumProgram.Register.BinaryMode
public import FQFP.CQM.Qudit.FiniteMode
public import FQFP.QuantumProgram.Circuit.PauliString.LocalExpansion
public import FQFP.QuantumProgram.Circuit.PauliString.Spin
public import FQFP.QuantumProgram.Circuit.PauliString.Stabilizer

/-!
# Pauli expansion of a four-level vibrational mode

Independent specialization of Sawaya et al., *Resource-efficient digital quantum
simulation of d-level systems for photonic, vibrational, and spin-s Hamiltonians*,
npj Quantum Inf 6, 49 (2020), doi:10.1038/s41534-020-0278-0, arXiv:1909.12847,
§II.B, equations (4)–(10). The least significant bit is the first wire.
The weights in `displacementCoeff` are arbitrary real data, not necessarily square roots.

Convention checks only (no code port):
* Azulene-Labs/mat2qubit @ 23eda917f97910145ff17e050c1d6905168f95c1,
  mat2qubit/dLevelSystemEncodings.py, `dLevelSubsystem.opToPauli` (matrix units).
* qiskit-community/qiskit-nature @ 5944cdb3b4f6505084a8b24083be9de6a1a1d1fc,
  qiskit_nature/second_q/mappers/bosonic_logarithmic_mapper.py,
  `BosonicLogarithmicMapper._map_single` and
  test/second_q/mappers/test_bosonic_logarithmic_mapper.py,
  `test_mapping_max_occupation_3` (number operator, reversed printed wire order).
-/

@[expose] public noncomputable section

open Qudit Qudit.PauliString QuantumProgram.PauliString

namespace QuantumProgram.BinaryMode

/-- Identity and the two bit signs, low bit first. -/
def numberWord : Fin 3 → Fin 2 → Fin 4 := ![![0, 0], ![3, 0], ![0, 3]]

/-- Binary place values expressed in the sign basis. -/
def numberCoeff : Fin 3 → ℝ := ![3 / 2, -1 / 2, -1]

/-- The two single-bit flips and the two terms for the middle transition. -/
def displacementWord : Fin 4 → Fin 2 → Fin 4 := ![![1, 0], ![1, 3], ![1, 1], ![2, 2]]

/-- Coefficients of the truncated displacement for the three transition amplitudes. -/
def displacementCoeff (w : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![(w 0 + w 2) / 2, (w 0 - w 2) / 2, w 1 / 2, w 1 / 2]

private def ket (i : Fin 4) := registerBasis (ZBasis 2) 2 (digits i)

private theorem local_ext {A : Operator (std 4)} {B : Operator (qubitMemory 2)}
    (h : ∀ i j : Fin 4, inner ℂ (ZBasis 4 i) (A (ZBasis 4 j)) =
      inner ℂ (ket i) (B (ket j))) : localOp A = B := by
  apply (registerBasis (ZBasis 2) 2).toBasis.ext
  intro y
  apply InnerProductSpace.ext_inner_left_basis (registerBasis (ZBasis 2) 2).toBasis
  intro x
  obtain ⟨i, rfl⟩ := digits.surjective x
  obtain ⟨j, rfl⟩ := digits.surjective y
  refine Eq.trans ?_ (h i j)
  rw [OrthonormalBasis.coe_toBasis, ← localIso_basis, ← localIso_basis]
  change inner ℂ (localIso _) (localIso (A (localIso.symm (localIso _)))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, localIso.inner_map_map]

private theorem matrix_entry {H : Qudit} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H.state) (M : Matrix ι ι ℂ) (i j : ι) :
    inner ℂ (b i) (M.toLin b.toBasis b.toBasis (b j)) = M i j := by
  rw [← LinearMap.toMatrixOrthonormal_apply_apply b]
  exact congrArg (fun A => A i j) (LinearMap.toMatrix_toLin b.toBasis b.toBasis M)

private theorem entry (p : Fin 2 → Fin 4) (c : ℝ) (i j : Fin 4) :
    inner ℂ (ket i) ((term p c).val (ket j)) = (c : ℂ) *
      (pauli (p 0) (digits i 0) (digits j 0) * pauli (p 1) (digits i 1) (digits j 1)) := by
  let b := registerBasis (ZBasis 2) 2
  have hm : inner ℂ (b (digits i)) (toOperator p (b (digits j))) =
      pauliString p (digits i) (digits j) :=
    matrix_entry b (pauliString p) (digits i) (digits j)
  change inner ℂ (b (digits i)) ((c : ℂ) • toOperator p (b (digits j))) = _
  rw [inner_smul_right, hm, pauliString_apply, Fin.prod_univ_two]

private theorem digits_table :
    (digits : Fin 4 → Fin 2 → Fin 2) = ![![0, 0], ![1, 0], ![0, 1], ![1, 1]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Exact number operator, independently of any transition weights. -/
theorem number_eq_terms :
    localOp (FiniteMode.number 4).val = ∑ k, (term (numberWord k) (numberCoeff k)).val := by
  apply local_ext
  intro i j
  simp only [FiniteMode.number_apply, inner_smul_right, OrthonormalBasis.inner_eq_ite,
    LinearMap.add_apply, inner_add_right, entry, digits_table, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    norm_num [numberWord, numberCoeff, pauli, Matrix.one_apply]

/-- The middle transition exchanges 01 and 10, with no transition between 00 and 11. -/
theorem displacement_eq_terms (w : Fin 3 → ℝ) :
    localOp (FiniteMode.displacement w).val =
      ∑ k, (term (displacementWord k) (displacementCoeff w k)).val := by
  apply local_ext
  intro i j
  simp only [FiniteMode.displacement_val, FiniteMode.raising, FiniteMode.lowering,
    star_sum, star_smul, Complex.star_def, Complex.conj_ofReal, LinearMap.star_eq_adjoint,
    Operator.adjoint_outer]
  simp only [LinearMap.sum_apply,
    LinearMap.add_apply, LinearMap.smul_apply, Operator.outer_apply,
    inner_add_right, inner_sum, inner_smul_right, OrthonormalBasis.inner_eq_ite,
    entry, digits_table, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;>
    norm_num [displacementWord, displacementCoeff, pauli, Matrix.one_apply] <;> ring

variable {n k : ℕ}

/-- Embed a two-wire expansion without expanding identities on spectator modes. -/
theorem encode_terms (m : ℕ) (i : Fin n) (A : Operator (std 4))
    (p : Fin k → Fin 2 → Fin 4) (c : Fin k → ℝ)
    (h : localOp A = ∑ j, (term (p j) (c j)).val) :
    encode m n ((Register.site (fun _ => std 4) i).right.liftOperator A) =
      ∑ j, (term (extendWord (wires m i) (p j)) (c j)).val := by
  rw [encode_mode, h, map_sum]
  simp only [term, map_smul, orderedLift_toOperator]

variable {m : ℕ}

/-- An electronic number measurement is the occupation projector of its prefix wire. -/
theorem encode_electronic (n : ℕ) (i : Fin m) :
    encode m n ((Spin.site i).left.liftOperator (FiniteMode.number 2).val) =
      (Spin.occupation (i.castAdd (n * 2))).val := by
  have h : (FiniteMode.number 2).val = (2 : ℂ)⁻¹ • (1 - Qubit.pauliZ.asHom.hom) := by
    apply (ZBasis 2).toBasis.ext
    intro k
    fin_cases k <;> simp [FiniteMode.number_apply, Qubit.pauliZ_basis, ← two_smul ℂ,
      inv_smul_smul₀]
  rw [encode_prefix, h, map_smul, map_sub, map_one, Spin.occupation_val]
  rfl

private theorem z_mul_word (i : Fin n) (p : Fin n → Fin 4) (h : p i = 0) :
    (Spin.z i).val * toOperator p = toOperator (Function.update p i 3) := by
  have hz : toOperator (onSites 3 {i}) = (Spin.z i).val := by
    change toOperator (onSites 3 (insert i ∅)) = _
    rw [toOperator_z_insert (by simp), toOperator_onSites_empty, mul_one]
  have hi : mulIndex (onSites 3 {i}) p = Function.update p i 3 := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [mulIndex, onSites, h, pauliMul]
    · simp only [mulIndex, onSites, Finset.mem_singleton, ite_eq_right hj,
        Function.update_of_ne hj]
      exact (show ∀ a, pauliMul 0 a = a by decide) _
  rw [← hz, toOperator_mul, hi, Finset.prod_eq_one, one_smul]
  intro j _
  by_cases hj : j = i
  · subst j
    simp [onSites, h, pauliMulPhase]
  · simp only [onSites, Finset.mem_singleton, ite_eq_right hj]
    generalize p j = a
    fin_cases a <;> rfl

/-- Multiply a disjoint Pauli term by a local occupation projector. -/
theorem occupation_mul_term (i : Fin n) (p : Fin n → Fin 4) (c : ℝ) (h : p i = 0) :
    (Spin.occupation i).val * (term p c).val =
      (term p (c / 2)).val + (term (Function.update p i 3) (-c / 2)).val := by
  simp only [Spin.occupation_val, term, smul_mul_assoc, mul_smul_comm, sub_mul, one_mul,
    z_mul_word i p h]
  push_cast
  module

/-- The excitation-conditioned displacement is a sum of eight real Pauli terms. -/
theorem encode_interaction (i : Fin m) (j : Fin n) (w : Fin 3 → ℝ) :
    encode m n (((Spin.site i).left.liftOperator (FiniteMode.number 2).val) *
      (Register.site (fun _ => std 4) j).right.liftOperator (FiniteMode.displacement w).val) =
      ∑ a : Fin 4,
        let p := extendWord (wires m j) (displacementWord a)
        (term p (displacementCoeff w a / 2)).val +
          (term (Function.update p (i.castAdd (n * 2)) 3) (-displacementCoeff w a / 2)).val := by
  rw [map_mul, encode_electronic, encode_terms m j _ _ _ (displacement_eq_terms w),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => occupation_mul_term _ _ _ ?_
  apply Function.extend_apply'
  rintro ⟨l, hl⟩
  have hn : wires m j l ≠ i.castAdd (n * 2) :=
    Fin.ne_of_val_ne (Nat.ne_of_gt (i.isLt.trans_le (Nat.le_add_right _ _)))
  exact hn hl

end QuantumProgram.BinaryMode
