/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.RingTheory.PowerSeries.Noncommutative.CentralRescale
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Noncommutative polygon cancellation

A half-step rotation pairs equal nodes with opposite signs in reverse order.
The same cancellation holds at every cyclic shift of that rotation. After
multiplying its degree-`n` coefficient by `w ^ n`, the rotated product is
polynomial in the rotation parameter `w`, of degree at most `2 * n`.

This is the algebraic argument in Murota, Dai and Koczor,
*Product Formulae with Exponentially Improved Overhead* (`lem:polygon-cancellation`).
-/

@[expose] public noncomputable section

namespace FQFP

open PowerSeries

/-- Invert the even-indexed factors, leaving the odd-indexed factors unchanged. -/
def alternatingFactor {G : Type*} [Inv G] (j : ℕ) (g : G) : G :=
  if j % 2 = 0 then g⁻¹ else g

private theorem alternatingFactor_eq_inv {G : Type*} [Group G] {i j : ℕ}
    (h : i % 2 ≠ j % 2) (g : G) :
    alternatingFactor i g = (alternatingFactor j g)⁻¹ := by
  have hi := Nat.mod_lt i (by decide : 0 < 2)
  have hj := Nat.mod_lt j (by decide : 0 < 2)
  unfold alternatingFactor
  split_ifs <;> first | solve | simp | lia

private theorem prod_range_eq_one_of_reflection {G : Type*} [Group G]
    (q : ℕ) (f : ℕ → G) (hf : ∀ j < q, f (2 * q - 1 - j) = (f j)⁻¹) :
    ((List.range (2 * q)).map f).prod = 1 := by
  induction q generalizing f with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by lia,
      List.prod_range_succ, List.prod_range_succ']
    rw [ih (fun j ↦ f (j + 1)) (fun j hj ↦ by
      simpa only [show 2 * (q + 1) - 1 - (j + 1) = (2 * q - 1 - j) + 1 by lia]
        using hf (j + 1) (by lia))]
    rw [mul_one, show 2 * q + 1 = 2 * (q + 1) - 1 - 0 by lia, hf 0 (by lia),
      mul_inv_cancel]

private theorem prod_range_shift_eq_one {G : Type*} [Group G] (N : ℕ) (f : ℕ → G)
    (hperiod : ∀ j, f (N + j) = f j) (hprod : ((List.range N).map f).prod = 1)
    (k : ℕ) : ((List.range N).map (fun j ↦ f (k + j))).prod = 1 := by
  cases N with
  | zero => simp
  | succ N =>
    induction k with
    | zero => simpa using hprod
    | succ k ih =>
      rw [List.prod_range_succ]
      rw [List.prod_range_succ'] at ih
      rw [show k + 1 + N = (N + 1) + k by lia, hperiod]
      apply mul_eq_one_comm.mp
      simpa only [Nat.add_zero, Nat.add_right_comm, Nat.succ_eq_add_one, Nat.add_assoc] using ih

section Field

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The node at vertex `j` after multiplying the rotation parameter by `ω ^ j`. -/
def rotatedPolygonNode (ω w : K) (j : ℕ) : K :=
  (2 - (w * ω ^ j) - (w * ω ^ j)⁻¹) / 4

/-- Ordered product over all vertices, starting with the inverse factor at vertex zero. -/
def rotatedPolygonProduct (q : ℕ) (ω w : K) (F : (PowerSeries A)ˣ) :
    (PowerSeries A)ˣ :=
  ((List.range (2 * q)).map fun j ↦
    Units.map (centralRescale (rotatedPolygonNode ω w j)).toMonoidHom
      (alternatingFactor j F)).prod

private theorem rotatedPolygonProduct_eq_one {q : ℕ} {ω u : K}
    (hω : ω ^ (2 * q) = 1) (hu : u ^ 2 = ω) (F : (PowerSeries A)ˣ) (k : ℕ) :
    rotatedPolygonProduct q ω (u * ω ^ k) F = 1 := by
  let f : ℕ → (PowerSeries A)ˣ := fun j ↦
    Units.map (centralRescale (rotatedPolygonNode ω u j)).toMonoidHom
      (alternatingFactor (k + j) F)
  have hperiod (j : ℕ) : f (2 * q + j) = f j := by
    simp only [f, rotatedPolygonNode, pow_add, hω, one_mul, alternatingFactor]
    rw [show (k + (2 * q + j)) % 2 = (k + j) % 2 by lia]
  have hreflect (j : ℕ) (hj : j < q) : f (2 * q - 1 - j) = (f j)⁻¹ := by
    have hmul : (u * ω ^ (2 * q - 1 - j)) * (u * ω ^ j) = 1 := by
      calc
        _ = u ^ 2 * ω ^ ((2 * q - 1 - j) + j) := by rw [pow_add]; ring
        _ = ω ^ (2 * q) := by rw [hu, ← pow_succ']; congr 1; lia
        _ = 1 := hω
    have hnode : rotatedPolygonNode ω u (2 * q - 1 - j) = rotatedPolygonNode ω u j := by
      rw [rotatedPolygonNode, rotatedPolygonNode, eq_inv_of_mul_eq_one_left hmul, inv_inv]
      ring
    simp only [f, hnode, ← map_inv]
    rw [alternatingFactor_eq_inv (by lia : (k + (2 * q - 1 - j)) % 2 ≠ (k + j) % 2)]
  rw [← prod_range_shift_eq_one (2 * q) f hperiod
    (prod_range_eq_one_of_reflection q f hreflect) k]
  unfold rotatedPolygonProduct
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [f, rotatedPolygonNode, pow_add, mul_assoc, alternatingFactor]
  rw [show (k + (k + j)) % 2 = j % 2 by lia]

open Polynomial in
private def clearedPolygonNode (ω : K) (j : ℕ) : K[X] :=
  Polynomial.C (4 : K)⁻¹ *
    (Polynomial.C (2 : K) * Polynomial.X - Polynomial.C (ω ^ j) * Polynomial.X ^ 2 -
      Polynomial.C (ω ^ j)⁻¹)

open Polynomial in
private theorem natDegree_clearedPolygonNode (ω : K) (j : ℕ) :
    (clearedPolygonNode ω j).natDegree ≤ 2 := by
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sub_le_of_le (m := 2) (n := 2)
  · apply natDegree_sub_le_of_le (m := 2) (n := 2)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by decide))
    · exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le 2 natDegree_X_le)
  · simp

open Polynomial in
private theorem eval_clearedPolygonNode (ω w : K) (hw : w ≠ 0) (j : ℕ) :
    (clearedPolygonNode ω j).eval w = w * rotatedPolygonNode ω w j := by
  simp only [clearedPolygonNode, eval_mul, eval_sub, eval_C, eval_X, eval_pow, rotatedPolygonNode,
    div_eq_mul_inv, mul_inv_rev]
  have h : w * ((ω ^ j)⁻¹ * w⁻¹) = (ω ^ j)⁻¹ := by
    rw [← mul_left_comm, mul_inv_cancel₀ hw, mul_one]
  calc
    _ = (w * (2 - w * ω ^ j) - (ω ^ j)⁻¹) * (4 : K)⁻¹ := by ring
    _ = (w * (2 - w * ω ^ j - ((ω ^ j)⁻¹ * w⁻¹))) * (4 : K)⁻¹ := by
      simp only [mul_sub, h]
    _ = _ := mul_assoc _ _ _

private def evalCentral (w : K) : Polynomial A →+* A :=
  Polynomial.eval₂RingHom' (RingHom.id A) (algebraMap K A w)
    (fun a ↦ (Algebra.commutes w a).symm)

private theorem evalCentral_map (w : K) (p : Polynomial K) :
    evalCentral (A := A) w (p.map (algebraMap K A)) = algebraMap K A (p.eval w) := by
  change (p.map (algebraMap K A)).eval₂ (RingHom.id A) (algebraMap K A w) = _
  rw [Polynomial.eval₂_map, RingHom.id_comp, Polynomial.eval₂_hom]

private def clearedPolygonFactor (ω : K) (F : (PowerSeries A)ˣ) (j : ℕ) :
    PowerSeries (Polynomial A) :=
  mk fun n ↦
    ((clearedPolygonNode ω j).map (algebraMap K A)) ^ n *
      Polynomial.C (coeff n (↑(alternatingFactor j F) : PowerSeries A))

private theorem natDegree_coeff_clearedPolygonFactor (ω : K) (F : (PowerSeries A)ˣ)
    (j n : ℕ) : (coeff n (clearedPolygonFactor ω F j)).natDegree ≤ 2 * n := by
  rw [clearedPolygonFactor, coeff_mk, Nat.mul_comm]
  exact (Polynomial.natDegree_mul_C_le _ _).trans
    (Polynomial.natDegree_pow_le_of_le n
      (Polynomial.natDegree_map_le.trans (natDegree_clearedPolygonNode ω j)))

private theorem natDegree_coeff_list_prod (L : List (PowerSeries (Polynomial A)))
    (hL : ∀ p ∈ L, ∀ n, (coeff n p).natDegree ≤ 2 * n) (n : ℕ) :
    (coeff n L.prod).natDegree ≤ 2 * n := by
  induction L generalizing n with
  | nil => by_cases hn : n = 0 <;> simp [coeff_one, hn]
  | cons p L ih =>
    rw [List.prod_cons, coeff_mul]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro ij hij
    rw [← Finset.mem_antidiagonal.mp hij, Nat.mul_add]
    exact Polynomial.natDegree_mul_le_of_le (hL p (by simp) _)
      (ih (fun r hr ↦ hL r (by simp [hr])) _)

private theorem map_evalCentral_clearedPolygonFactor (ω w : K) (hw : w ≠ 0)
    (F : (PowerSeries A)ˣ) (j : ℕ) :
    PowerSeries.map (evalCentral w) (clearedPolygonFactor ω F j) =
      centralRescale w
        (centralRescale (rotatedPolygonNode ω w j) (↑(alternatingFactor j F) : PowerSeries A)) := by
  ext n
  simp only [coeff_map, clearedPolygonFactor, coeff_mk, map_mul, map_pow, evalCentral_map,
    eval_clearedPolygonNode ω w hw, coeff_centralRescale]
  rw [show evalCentral w (Polynomial.C (coeff n (↑(alternatingFactor j F) : PowerSeries A))) =
    coeff n (↑(alternatingFactor j F) : PowerSeries A) from Polynomial.eval₂_C _ _]
  simp only [Algebra.smul_def, map_pow]
  have hc : Commute (algebraMap K A w) (algebraMap K A (rotatedPolygonNode ω w j)) :=
    Algebra.commutes _ _
  rw [hc.mul_pow, mul_assoc]

private theorem evalCentral_eq_zero_of_card {ι : Type*} [Fintype ι] (p : Polynomial A)
    {x : ι → K} (hx : Function.Injective x) (hzero : ∀ i, evalCentral (x i) p = 0)
    (hdeg : p.natDegree < Fintype.card ι) (w : K) : evalCentral w p = 0 := by
  by_contra hw
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hw
  let P : Polynomial K := ∑ d ∈ Finset.range (p.natDegree + 1),
    Polynomial.monomial d (φ (p.coeff d))
  have hP (z : K) : P.eval z = φ (evalCentral z p) := by
    change P.eval z = φ (p.eval₂ (RingHom.id A) (algebraMap K A z))
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      Polynomial.eval₂_eq_sum_range, RingHom.id_apply, map_sum, ← map_pow]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hdegP : P.natDegree ≤ p.natDegree := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro d hd
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))
  have h : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hx
    (fun i ↦ by rw [hP, hzero, map_zero]) (hdegP.trans_lt hdeg)
  exact hφ (by rw [← hP, h, Polynomial.eval_zero])

/-- Every coefficient of positive degree below `q` vanishes in the unrotated polygon product
formed with a primitive `2 * q`-th root and a square root of that root. -/
theorem coeff_rotatedPolygonProduct_one_eq_zero {q : ℕ} {ω u : K}
    (hω : IsPrimitiveRoot ω (2 * q)) (hu : u ^ 2 = ω)
    (F : (PowerSeries A)ˣ) {n : ℕ} (hn : 0 < n) (hnq : n < q) :
    coeff n (↑(rotatedPolygonProduct q ω 1 F) : PowerSeries A) = 0 := by
  let L := (List.range (2 * q)).map (clearedPolygonFactor ω F)
  have hdeg := natDegree_coeff_list_prod L (by
    intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact natDegree_coeff_clearedPolygonFactor ω F j) n
  have heval (w : K) (hw : w ≠ 0) :
      evalCentral w (coeff n L.prod) =
        w ^ n • coeff n (↑(rotatedPolygonProduct q ω w F) : PowerSeries A) := by
    rw [← coeff_map, ← coeff_centralRescale]
    congr 1
    change PowerSeries.map (evalCentral w) L.prod =
      centralRescale w (Units.coeHom _ (rotatedPolygonProduct q ω w F))
    simp only [L, rotatedPolygonProduct, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    exact map_evalCentral_clearedPolygonFactor ω w hw F j
  let x (i : Fin (2 * q)) := u * ω ^ (i : ℕ)
  have hω₀ : ω ≠ 0 := hω.ne_zero (by lia)
  have hu₀ : u ≠ 0 := by
    intro h
    exact hω₀ (by simpa [h] using hu.symm)
  have hx : Function.Injective x := fun i j h ↦
    Fin.ext (hω.pow_inj i.isLt j.isLt (mul_left_cancel₀ hu₀ h))
  have hzero (i : Fin (2 * q)) : evalCentral (x i) (coeff n L.prod) = 0 := by
    rw [heval _ (mul_ne_zero hu₀ (pow_ne_zero _ hω₀))]
    simp [rotatedPolygonProduct_eq_one hω.pow_eq_one hu, coeff_one, hn.ne']
  have h := evalCentral_eq_zero_of_card (coeff n L.prod) hx hzero
    (hdeg.trans_lt (by simp; lia)) 1
  simpa [heval 1 one_ne_zero] using h

end Field

end FQFP
