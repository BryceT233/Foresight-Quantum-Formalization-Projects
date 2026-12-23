/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/PauliNormalizerGenerators.lean: pauliString_peel_wire,
pauliString_yGenPauli_eq_smul_mul and unitary_eq_smul_of_conj_generators.
Here the generator argument gives extensionality for arbitrary complex algebra maps.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.LinearAlgebra.Matrix.PauliString

/-! # Single-site X and Z generate the full register algebra

Nielsen and Chuang, Exercise 10.38. The algebra statement also covers the empty register.
-/

public noncomputable section

open Matrix

namespace Qudit.PauliString

variable {n : ℕ}

/-- A string with a specified Pauli letter at one site and identities elsewhere. -/
@[expose] def singleSite (i : Fin n) (a : Fin 4) : Fin n → Fin 4 := Function.update 0 i a

/-- Entries of a Pauli product factor into products of single-site entries. -/
theorem pauliString_mul_apply (g h : Fin n → Fin 4) (x y : Fin n → Fin 2) :
    (pauliString g * pauliString h) x y =
      ∏ k, (pauli (g k) * pauli (h k)) (x k) (y k) := by
  simp only [Matrix.mul_apply, pauliString_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- Separate one tensor factor without introducing a relative phase. -/
theorem pauliString_split (g : Fin n → Fin 4) (i : Fin n) :
    pauliString (singleSite i (g i)) * pauliString (Function.update g i 0) = pauliString g := by
  ext x y
  rw [pauliString_mul_apply, pauliString_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j = i <;> simp [singleSite, h, show pauli 0 = 1 from rfl]

/-- With the X, Y, Z ordering of the letters, Y = i X Z on every site. -/
theorem pauliString_singleSite_y (i : Fin n) :
    pauliString (singleSite i 2) =
      Complex.I • (pauliString (singleSite i 1) * pauliString (singleSite i 3)) := by
  have hy : pauli 2 = Complex.I • (pauli 1 * pauli 3) := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [pauli]
  ext x y
  rw [pauliString_apply, Matrix.smul_apply, pauliString_mul_apply, smul_eq_mul,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun k => (pauli (singleSite i 1 k) *
      pauli (singleSite i 3 k)) (x k) (y k)) (Finset.mem_univ i), ← mul_assoc]
  congr 1
  · simp [singleSite, hy]
  · refine Finset.prod_congr rfl fun j hj => ?_
    simp [singleSite, (Finset.mem_erase.mp hj).1, show pauli 0 = 1 from rfl]

/-- Two complex algebra maps agreeing on X and Z at each site agree on all operators. -/
theorem algHom_ext_of_singleSite {R : Type*} [Semiring R] [Algebra ℂ R]
    (f g : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₐ[ℂ] R)
    (hx : ∀ i, f (pauliString (singleSite i 1)) = g (pauliString (singleSite i 1)))
    (hz : ∀ i, f (pauliString (singleSite i 3)) = g (pauliString (singleSite i 3))) :
    f = g := by
  have single (i : Fin n) (a : Fin 4) :
      f (pauliString (singleSite i a)) = g (pauliString (singleSite i a)) := by
    fin_cases a
    · have h : singleSite i 0 = fun _ => 0 := by
        funext j
        by_cases he : j = i <;> simp [singleSite, he]
      change f (pauliString (singleSite i 0)) = g (pauliString (singleSite i 0))
      rw [h, pauliString_const_zero, map_one, map_one]
    · exact hx i
    · change f (pauliString (singleSite i 2)) = g (pauliString (singleSite i 2))
      rw [pauliString_singleSite_y, map_smul, map_smul, map_mul, map_mul, hx, hz]
    · exact hz i
  have agree (s : Finset (Fin n)) (a : Fin n → Fin 4) (ha : ∀ i ∉ s, a i = 0) :
      f (pauliString a) = g (pauliString a) := by
    induction s using Finset.induction_on generalizing a with
    | empty =>
      rw [show a = fun _ => 0 from funext fun i => ha i (by simp),
        pauliString_const_zero, map_one, map_one]
    | @insert i s _ ih =>
      rw [← pauliString_split a i, map_mul, map_mul, single, ih]
      intro j hj
      by_cases h : j = i
      · simp [h]
      · rw [Function.update_of_ne h, ha j (by simp [h, hj])]
  apply AlgHom.ext
  intro M
  rw [← sum_repr_smul_pauliString M, map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [map_smul, map_smul, agree Finset.univ a (by simp)]

end Qudit.PauliString
