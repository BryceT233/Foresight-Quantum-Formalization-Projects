/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/StabilizerGeneratorFlip.lean: checkSymplectic, checkSymplectic_nondegenerate,
checkRow_surjective and exists_pauliString_conj_flip become checkSymplectic,
checkSymplectic_nondegenerate, checkRow_bijective and exists_syndrome.
We pair bits per site and interpolate an arbitrary binary syndrome at once.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.LinearAlgebra.Matrix.PauliProduct
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Binary symplectic description of Pauli words

Nielsen and Chuang, Exercise 10.33 and Proposition 10.4. The syndrome records
anticommutation with each check. It ignores the overall phase of the word.
-/

@[expose] public noncomputable section

namespace Qudit.PauliString

variable {n : ℕ} {ι : Type*}

/-- The binary row map identifies phase-free words with all pairs of masks. -/
theorem checkRow_bijective : Function.Bijective (checkRow (n := n)) := by
  let f : Fin 4 → ZMod 2 × ZMod 2 := ![(0, 0), (1, 0), (1, 1), (0, 1)]
  have hf : Function.Bijective f := by
    unfold Function.Bijective Function.Injective Function.Surjective f
    decide
  exact ⟨fun _ _ h => funext fun i => hf.1 (congrFun h i), fun w => by
    choose g hg using fun i => hf.2 (w i)
    exact ⟨g, funext hg⟩⟩

/-- Binary symplectic form, with X and Z bits stored together at each site. -/
def checkSymplectic : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2 × ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun u v => ∑ i, ((u i).1 * (v i).2 + (u i).2 * (v i).1))
    (fun u w v => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp; ring)
    (fun a u v => by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp; ring)
    (fun u v w => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp; ring)
    (fun a u v => by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp; ring)

/-- Coordinate formula for the symplectic pairing. -/
theorem checkSymplectic_apply (u v : Fin n → ZMod 2 × ZMod 2) :
    checkSymplectic u v = ∑ i, ((u i).1 * (v i).2 + (u i).2 * (v i).1) := rfl

/-- The two single-site probes recover both bits of each site. -/
theorem checkSymplectic_nondegenerate : (checkSymplectic (n := n)).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro u hu
  funext i
  apply Prod.ext
  · simpa [checkSymplectic_apply, Pi.single_apply, apply_ite Prod.fst, apply_ite Prod.snd]
      using hu (Pi.single i (0, 1))
  · simpa [checkSymplectic_apply, Pi.single_apply, apply_ite Prod.fst, apply_ite Prod.snd]
      using hu (Pi.single i (1, 0))

/-- The syndrome of a Pauli error. Bit one means that the error flips the check. -/
def syndrome (g : ι → Fin n → Fin 4) (p : Fin n → Fin 4) (i : ι) : ZMod 2 :=
  checkSymplectic (checkRow p) (checkRow (g i))

/-- Error products add syndromes. -/
theorem syndrome_mulIndex (g : ι → Fin n → Fin 4) (p q : Fin n → Fin 4) :
    syndrome g (mulIndex p q) = syndrome g p + syndrome g q := by
  funext i
  rw [syndrome, checkRow_mulIndex, map_add]
  rfl

/-- Every prescribed pattern of sign changes is realized by a Pauli word. -/
theorem exists_syndrome (g : ι → Fin n → Fin 4)
    (hi : LinearIndependent (ZMod 2) fun i => checkRow (g i)) (s : ι → ZMod 2) :
    ∃ p, syndrome g p = s := by
  obtain ⟨f, hf⟩ := ((Finsupp.linearCombination (ZMod 2) s).comp hi.repr).exists_extend
  obtain ⟨v, rfl⟩ := (checkSymplectic.toDual checkSymplectic_nondegenerate).surjective f
  obtain ⟨p, rfl⟩ := checkRow_bijective.surjective v
  refine ⟨p, funext fun i => ?_⟩
  let x : Submodule.span (ZMod 2) (Set.range fun j => checkRow (g j)) :=
    ⟨_, Submodule.subset_span (Set.mem_range_self i)⟩
  have he := LinearMap.congr_fun hf x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hi.repr_eq_single i x rfl,
    Finsupp.linearCombination_single, one_smul] at he
  exact he

/-- The complex sign character of the additive binary field. -/
def checkSign (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

/-- Adding binary parities multiplies their signs. -/
theorem checkSign_add (a b : ZMod 2) :
    checkSign (a + b) = checkSign a * checkSign b := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [checkSign, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Every local phase is a fourth root of unity. -/
theorem pauliMulPhase_pow_four (a b : Fin 4) : pauliMulPhase a b ^ 4 = 1 := by
  have h : (-Complex.I) ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]
    norm_num
  fin_cases a <;> fin_cases b <;> simp [pauliMulPhase, h]

/-- The phase retained when multiplying two Pauli words. -/
def productPhase (p q : Fin n → Fin 4) : ℂ := ∏ i, pauliMulPhase (p i) (q i)

/-- The total product phase is also a fourth root of unity. -/
theorem productPhase_pow_four (p q : Fin n → Fin 4) : productPhase p q ^ 4 = 1 := by
  simp only [productPhase, ← Finset.prod_pow, pauliMulPhase_pow_four, Finset.prod_const_one]

/-- Phase factors never annihilate a Pauli word. -/
theorem productPhase_ne_zero (p q : Fin n → Fin 4) : productPhase p q ≠ 0 := by
  intro h
  have he := productPhase_pow_four p q
  simp [h] at he

/-- Exchanging two words contributes their binary symplectic sign. -/
theorem productPhase_swap (p q : Fin n → Fin 4) :
    productPhase p q = checkSign (checkSymplectic (checkRow p) (checkRow q)) *
      productPhase q p := by
  have localSign (a b : Fin 4) :
      let bits : Fin 4 → ZMod 2 × ZMod 2 := ![(0, 0), (1, 0), (1, 1), (0, 1)]
      pauliMulPhase a b =
        checkSign ((bits a).1 * (bits b).2 + (bits a).2 * (bits b).1) * pauliMulPhase b a := by
    fin_cases a <;> fin_cases b <;> norm_num [pauliMulPhase, checkSign,
      show (1 : ZMod 2) + 1 = 0 by decide]
  rw [checkSymplectic_apply, productPhase, productPhase]
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp [checkSign]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
      checkSign_add, ih, localSign (p i) (q i)]
    exact mul_mul_mul_comm ..

end Qudit.PauliString
