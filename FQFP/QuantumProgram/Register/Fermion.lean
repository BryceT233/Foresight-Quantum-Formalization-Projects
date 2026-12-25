/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Register.Spin
public import FQFP.CQM.Qudit.FiniteMode

/-!
# Fermionic modes on the occupation basis

Mode zero is the first tensor factor. The basis word `b` represents the ordered
product of creation operators in increasing mode order applied to the vacuum.
The Jordan–Wigner sign is the parity of the strictly earlier sites, in the convention of
OpenFermion, operator correspondence in `openfermion.transforms.jordan_wigner`.
The tensor recursion gives the canonical anticommutation relations of Lieb, Schultz
and Mattis, *Two soluble models of an antiferromagnetic chain*, Eq. (2.8).
-/

@[expose] public noncomputable section

open Qudit CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace QuantumProgram.Fermion

variable {n : ℕ}

/-- A local transition preceded by one parity operator on each lower-index mode. -/
def jordanWigner (a : Operator Qubit) : {m : ℕ} → Fin m → Operator (qubitMemory m)
  | 0, i => i.elim0
  | m + 1, i => Fin.cases (Operator.tensorOneHom Qubit (qubitMemory m) a)
      (fun j => Operator.tensor Qubit.pauliZ.asHom.hom (jordanWigner a j)) i

/-- Fermion annihilation in the ordered occupation basis. -/
def annihilation (i : Fin n) : Operator (qubitMemory n) :=
  jordanWigner (FiniteMode.lowering (d := 1) 1) i

/-- Fermion creation in the same mode order. -/
def creation (i : Fin n) : Operator (qubitMemory n) := star (annihilation i)

/-- Hermitian transfer in either direction, with unit coefficient. -/
def hopping (i j : Fin n) : Observable (qubitMemory n) :=
  Observable.hopping (annihilation i) (annihilation j)

theorem hopping_val (i j : Fin n) :
    (hopping i j).val = creation i * annihilation j + creation j * annihilation i :=
  Observable.hopping_val _ _

private abbrev Z := Qubit.pauliZ.asHom.hom
private abbrev lower : Operator Qubit := FiniteMode.lowering (d := 1) 1

private theorem Z_mul_self : Z * Z = 1 := by
  simpa only [map_mul, map_one] using! congrArg (endAlgEquiv Qubit) Qubit.pauliZ_mul_self

private theorem star_Z : star Z = Z :=
  (isSelfAdjoint_hom Qubit.isSelfAdjoint_pauliZ).star_eq

theorem jordanWigner_zero (a : Operator Qubit) :
    jordanWigner a (0 : Fin (n + 1)) = Operator.tensor a (1 : Operator (qubitMemory n)) := rfl

theorem jordanWigner_succ (a : Operator Qubit) (i : Fin n) :
    jordanWigner a i.succ = Operator.tensor Qubit.pauliZ.asHom.hom (jordanWigner a i) := rfl

theorem star_jordanWigner (a : Operator Qubit) (i : Fin n) :
    star (jordanWigner a i) = jordanWigner (star a) i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact map_star (Operator.tensorOneHom Qubit (qubitMemory n)) a |>.symm
    | succ i =>
      exact (Operator.adjoint_tensor Z (jordanWigner a i)).trans
        (congrArg₂ Operator.tensor star_Z (ih i))

/-- Two parity strings on the same mode cancel, leaving a local product. -/
theorem jordanWigner_mul_same (a b : Operator Qubit) (i : Fin n) :
    jordanWigner a i * jordanWigner b i = registerSiteOp (fun _ => Qubit) i (a * b) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact (map_mul (Operator.tensorOneHom Qubit (qubitMemory n)) a b).symm
    | succ i =>
      exact (Operator.tensor_mul_tensor Z Z (jordanWigner a i) (jordanWigner b i)).trans
        (congrArg₂ Operator.tensor Z_mul_self (ih i))

private theorem anticommute_lt (a b : Operator Qubit) (ha : a * Z = -(Z * a))
    {i j : Fin n} (h : i < j) :
    jordanWigner a i * jordanWigner b j = -(jordanWigner b j * jordanWigner a i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ h).elim
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        change Operator.tensor a (1 : Operator (qubitMemory n)) *
            Operator.tensor Z (jordanWigner b j) =
          -(Operator.tensor Z (jordanWigner b j) * Operator.tensor a (1 : Operator (qubitMemory n)))
        rw [Operator.tensor_mul_tensor,
          Operator.tensor_mul_tensor, one_mul, mul_one, ha]
        exact (Operator.tensorBilinear Qubit (qubitMemory n)).map_neg₂ _ _
      | succ i =>
        change Operator.tensor Z (jordanWigner a i) * Operator.tensor Z (jordanWigner b j) =
          -(Operator.tensor Z (jordanWigner b j) * Operator.tensor Z (jordanWigner a i))
        rw [Operator.tensor_mul_tensor,
          Operator.tensor_mul_tensor, ih (Fin.succ_lt_succ_iff.mp h)]
        exact map_neg (Operator.tensorBilinear Qubit (qubitMemory n) _) _

private theorem lower_apply (i : Fin 2) :
    lower (ZBasis 2 i) = if i = 0 then 0 else ZBasis 2 0 := by
  fin_cases i <;> simp [lower, FiniteMode.lowering]

private theorem raise_apply (i : Fin 2) :
    star lower (ZBasis 2 i) = if i = 0 then ZBasis 2 1 else 0 := by
  fin_cases i <;> simp [lower, FiniteMode.lowering, LinearMap.star_eq_adjoint]

private theorem lower_Z : lower * Z = -(Z * lower) := by
  apply (ZBasis 2).toBasis.ext
  intro i
  fin_cases i <;> simp [mul_apply_eq_comp, lower_apply, Z, Qubit.pauliZ_basis]

private theorem raise_Z : star lower * Z = -(Z * star lower) := by
  have h := congrArg star lower_Z
  rw [star_mul, star_neg, star_mul, star_Z] at h
  rw [h, neg_neg]

private theorem lower_mul_self : lower * lower = 0 := by
  apply (ZBasis 2).toBasis.ext
  intro i
  fin_cases i <;> simp [mul_apply_eq_comp, lower_apply]

private theorem lower_raise : lower * star lower + star lower * lower = 1 := by
  apply (ZBasis 2).toBasis.ext
  intro i
  fin_cases i <;> simp [mul_apply_eq_comp, lower_apply, raise_apply]

theorem annihilation_mul_self (i : Fin n) : annihilation i * annihilation i = 0 := by
  unfold annihilation
  rw [jordanWigner_mul_same, lower_mul_self, map_zero]
  rfl

theorem annihilation_anticommute (i j : Fin n) :
    annihilation i * annihilation j + annihilation j * annihilation i = 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact eq_neg_iff_add_eq_zero.mp (anticommute_lt _ _ lower_Z h)
  · rw [annihilation_mul_self, zero_add]
  · rw [add_comm]
    exact eq_neg_iff_add_eq_zero.mp (anticommute_lt _ _ lower_Z h)

theorem creation_anticommute (i j : Fin n) :
    creation i * creation j + creation j * creation i = 0 := by
  simpa only [creation, star_add, star_mul, star_zero] using
    congrArg star (annihilation_anticommute j i)

/-- Canonical mixed anticommutator, including equality of the two indices. -/
theorem annihilation_creation (i j : Fin n) :
    annihilation i * creation j + creation j * annihilation i = if i = j then 1 else 0 := by
  unfold creation annihilation
  rw [star_jordanWigner]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ite_eq_right h.ne]
    exact eq_neg_iff_add_eq_zero.mp (anticommute_lt _ _ lower_Z h)
  · rw [ite_eq_left rfl, jordanWigner_mul_same, jordanWigner_mul_same]
    simpa only [map_add, map_one] using!
      congrArg (registerSiteOp (fun _ => Qubit) i) lower_raise
  · rw [ite_eq_right h.ne', add_comm]
    exact eq_neg_iff_add_eq_zero.mp (anticommute_lt _ _ raise_Z h)

/-- The product of the occupation signs strictly before a mode. -/
def parity (i : Fin n) (b : Fin n → Fin 2) : ℂ :=
  ∏ j, if j < i then (if b j = 0 then 1 else -1) else 1

theorem parity_zero (b : Fin (n + 1) → Fin 2) : parity 0 b = 1 := by
  simp [parity]

theorem parity_succ (i : Fin n) (b : Fin (n + 1) → Fin 2) :
    parity i.succ b = (if b 0 = 0 then 1 else -1) * parity i (Fin.tail b) := by
  simp [parity, Fin.prod_univ_succ, Fin.tail]
  rfl

private theorem split_word (b : Fin (n + 1) → Fin 2) :
    (Spin.zProduct b).val = ZBasis 2 (b 0) ⊗ₜ[ℂ] (Spin.zProduct (Fin.tail b)).val := rfl

/-- A one-site transition gains precisely the parity of the preceding occupations. -/
theorem jordanWigner_apply (a : Operator Qubit) (i : Fin n) (b : Fin n → Fin 2)
    (v : Fin 2) (c : ℂ) (ha : a (ZBasis 2 (b i)) = c • ZBasis 2 v) :
    jordanWigner a i (Spin.zProduct b).val =
      (parity i b * c) • (Spin.zProduct (Function.update b i v)).val := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [split_word b, split_word (Function.update b i v)]
    cases i using Fin.cases with
    | zero =>
      change a (ZBasis 2 (b 0)) ⊗ₜ[ℂ] (Spin.zProduct (Fin.tail b)).val = _
      rw [ha, parity_zero, one_mul, Function.update_self, Fin.tail_update_zero]
      exact (TensorProduct.smul_tmul' ..).symm
    | succ i =>
      change Z (ZBasis 2 (b 0)) ⊗ₜ[ℂ]
        jordanWigner a i (Spin.zProduct (Fin.tail b)).val = _
      have hz : Z (ZBasis 2 (b 0)) = (if b 0 = 0 then 1 else -1 : ℂ) • ZBasis 2 (b 0) := by
        rw [Qubit.pauliZ_basis]
        split <;> simp
      rw [hz, ih i (Fin.tail b) ha, parity_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        Fin.tail_update_succ, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        smul_smul, mul_assoc]
      rfl

theorem annihilation_apply (i : Fin n) (b : Fin n → Fin 2) :
    annihilation i (Spin.zProduct b).val =
      if b i = 0 then 0 else parity i b • (Spin.zProduct (Function.update b i 0)).val := by
  have ha : lower (ZBasis 2 (b i)) = (if b i = 0 then 0 else 1 : ℂ) • ZBasis 2 0 := by
    rw [lower_apply]
    split <;> simp
  rw [annihilation, jordanWigner_apply _ i b 0 _ ha]
  split <;> simp

theorem creation_apply (i : Fin n) (b : Fin n → Fin 2) :
    creation i (Spin.zProduct b).val =
      if b i = 0 then parity i b • (Spin.zProduct (Function.update b i 1)).val else 0 := by
  have ha : star lower (ZBasis 2 (b i)) = (if b i = 0 then 1 else 0 : ℂ) • ZBasis 2 1 := by
    rw [raise_apply]
    split <;> simp
  rw [creation, annihilation, star_jordanWigner, jordanWigner_apply _ i b 1 _ ha]
  split <;> simp

/-- The number observable shares the spin register's occupation projector. -/
theorem creation_mul_annihilation (i : Fin n) :
    creation i * annihilation i = (Spin.occupation i).val := by
  have h : star lower * lower = (2 : ℂ)⁻¹ • (1 - Z) := by
    apply (ZBasis 2).toBasis.ext
    intro k
    fin_cases k <;> simp [mul_apply_eq_comp, lower_apply, raise_apply, Z,
      Qubit.pauliZ_basis, ← two_smul ℂ, inv_smul_smul₀]
  rw [creation, annihilation, star_jordanWigner, jordanWigner_mul_same, h,
    map_smul, map_sub, map_one, Spin.occupation_val]
  exact congrArg (fun A => (2 : ℂ)⁻¹ • (1 - A))
    (Register.liftOperator_site (fun _ => Qubit) i Z).symm

private theorem create_sorted (l : List (Fin n)) (hl : l.Pairwise (· < ·)) :
    (l.map creation).prod (Spin.zProduct 0).val =
      (Spin.zProduct (fun j => if j ∈ l then 1 else 0)).val := by
  induction l with
  | nil => simp; rfl
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.pairwise_cons.mp hl
    have hnot : i ∉ l := fun h => (hi i h).false
    have hp : parity i (fun j => if j ∈ l then 1 else 0) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      by_cases hj : j < i
      · have : j ∉ l := fun h => (hi j h).not_ge hj.le
        simp [this]
      · simp [hj]
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih hl, creation_apply,
      ite_eq_left (ite_eq_right hnot), hp, one_smul]
    have he : Function.update (fun j => if j ∈ l then (1 : Fin 2) else 0) i 1 =
        fun j => if j ∈ i :: l then 1 else 0 := by
      funext j
      by_cases h : j = i <;> simp [h]
    rw [he]

/-- Increasing order in the written product builds the occupation word with no extra sign.
The rightmost (highest-index) creation acts first. -/
theorem ordered_creation_vacuum (b : Fin n → Fin 2) :
    (((List.finRange n).filter (fun j => b j != 0)).map creation).prod
      (Spin.zProduct 0).val = (Spin.zProduct b).val := by
  rw [create_sorted _ ((List.sortedLT_finRange n).pairwise.filter _)]
  have he : (fun j => if j ∈ (List.finRange n).filter (fun k => b k != 0)
      then (1 : Fin 2) else 0) = b := by
    funext j
    simp only [List.mem_filter, List.mem_finRange, true_and, bne_iff_ne]
    generalize b j = x
    fin_cases x <;> simp
  rw [he]

end QuantumProgram.Fermion
