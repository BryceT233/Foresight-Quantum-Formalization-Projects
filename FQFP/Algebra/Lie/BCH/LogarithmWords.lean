/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Word.Logarithm
public import FQFP.RingTheory.PowerSeries.Noncommutative.AdjointLogarithm

/-!
# Nested commutators in the logarithm of a product

On graded sequences, a homogeneous operator of degree `n` has bracket with the
negative Euler operator equal to `n` times itself. Applying the adjoint logarithm
identity to this operator converts each associative word into a nested commutator.
-/

@[expose] public noncomputable section

namespace FQFP

open CoeffWordTable

attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι A : Type*} [Ring A] [Algebra ℚ A]

/-- Bracket a word from right to left, with the final letter innermost. -/
def rightBracket (x : ι → A) : List ι → A
  | [] => 0
  | [i] => x i
  | i :: j :: w => ⁅x i, rightBracket x (j :: w)⁆

private abbrev SeqEnd (A : Type*) [Ring A] [Algebra ℚ A] := Module.End ℚ (ℕ → A)

private def shiftMul (d : ℕ) : A →ₗ[ℚ] SeqEnd A where
  toFun a :=
    { toFun := fun f n ↦ if d ≤ n then a * f (n - d) else 0
      map_add' := fun f g ↦ by ext n; by_cases h : d ≤ n <;> simp [h, mul_add]
      map_smul' := fun c f ↦ by ext n; by_cases h : d ≤ n <;> simp [h] }
  map_add' a b := by ext f n; dsimp; split_ifs <;> simp [add_mul]
  map_smul' c a := by ext f n; dsimp; split_ifs <;> simp

private theorem shiftMul_mul (m n : ℕ) (a b : A) :
    shiftMul m a * shiftMul n b = shiftMul (m + n) (a * b) := by
  ext f k
  change (if m ≤ k then a * (if n ≤ k - m then b * f (k - m - n) else 0) else 0) = _
  simp only [shiftMul, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> simp_all [Nat.sub_sub, mul_assoc] <;> lia

private theorem shiftMul_lie (m n : ℕ) (a b : A) :
    ⁅shiftMul m a, shiftMul n b⁆ = shiftMul (m + n) ⁅a, b⁆ := by
  simp only [Ring.lie_def, shiftMul_mul, map_sub, Nat.add_comm n m]

private def negEuler : SeqEnd A where
  toFun f n := -((n : ℚ) • f n)
  map_add' f g := by ext n; simp [smul_add, add_comm]
  map_smul' c f := by ext n; simp [smul_comm (n : ℚ) c]

private theorem shiftMul_lie_negEuler (n : ℕ) (a : A) :
    ⁅shiftMul n a, negEuler⁆ = (n : ℚ) • shiftMul n a := by
  ext f k
  change (if n ≤ k then a * -((↑(k - n) : ℚ) • f (k - n)) else 0) -
    (-((k : ℚ) • (if n ≤ k then a * f (k - n) else 0))) =
      (n : ℚ) • (if n ≤ k then a * f (k - n) else 0)
  split_ifs with h
  · rw [Nat.cast_sub h, mul_neg, mul_smul_comm, sub_smul]
    abel
  · simp

private theorem prod_shiftMul (x : ι → A) (w : List ι) :
    (w.map (fun i ↦ shiftMul 1 (x i))).prod = shiftMul w.length (w.map x).prod := by
  induction w with
  | nil => ext f n; simp [shiftMul]
  | cons i w ih => simp [ih, shiftMul_mul, Nat.add_comm 1]

private theorem prod_ad_shiftMul (x : ι → A) (i : ι) (w : List ι) :
    (((i :: w).map fun j ↦ LieAlgebra.ad ℚ (SeqEnd A) (shiftMul 1 (x j))).prod) negEuler =
      shiftMul (i :: w).length (rightBracket x (i :: w)) := by
  induction w generalizing i with
  | nil => simpa [rightBracket, LieAlgebra.ad_apply] using shiftMul_lie_negEuler 1 (x i)
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih]
    change ⁅shiftMul 1 (x i), _⁆ = _
    rw [shiftMul_lie]
    simp [rightBracket, Nat.add_comm 1]

private theorem eval_map_rows {B : Type*} [Ring B] [Algebra ℚ B] (T : A →ₗ[ℚ] B)
    (x : ι → A) (y : ι → B) (t : Table ℚ ι)
    (h : ∀ p ∈ t, T (p.1.map x).prod = (p.1.map y).prod) :
    T (eval (RingHom.id ℚ) x t) = eval (RingHom.id ℚ) y t := by
  induction t with
  | nil => simp [eval_nil]
  | cons p t ih => rw [eval_cons, map_add, map_smul, h p List.mem_cons_self,
      ih (fun r hr ↦ h r (List.mem_cons_of_mem _ hr)), eval_cons]

/-- The associative coefficient table, with each word replaced by its right-nested
bracket, represents the degree times the logarithm coefficient. -/
theorem sum_rightBracket_logarithmTerms (l : List ι) (n : ℕ) (hn : 0 < n) (x : ι → A) :
    ((logarithmTerms l n).map fun p ↦ p.2 • rightBracket x p.1).sum =
      (n : ℚ) • expListLogCoeff (l.map x) n := by
  let t := logarithmTerms l n
  let X i := shiftMul 1 (x i)
  let Y i := LieAlgebra.ad ℚ (SeqEnd A) (X i)
  have he : shiftMul n (expListLogCoeff (l.map x) n) = expListLogCoeff (l.map X) n := by
    rw [← eval_logarithmTerms, ← eval_logarithmTerms]
    apply eval_map_rows
    intro p hp
    rw [prod_shiftMul, (logarithmTerms_row l n hp).1]
  have had := expListLogCoeff_ad (l.map X) n
  rw [List.map_map, ← he] at had
  have ha := LinearMap.congr_fun had negEuler
  change expListLogCoeff (l.map Y) n negEuler =
    ⁅shiftMul n (expListLogCoeff (l.map x) n), negEuler⁆ at ha
  rw [shiftMul_lie_negEuler, ← eval_logarithmTerms] at ha
  let get : SeqEnd A →ₗ[ℚ] A :=
    (LinearMap.proj n).comp (LinearMap.applyₗ (R := ℚ) (fun _ : ℕ ↦ (1 : A)))
  have hg (a : A) : get (shiftMul n a) = a := by simp [get, shiftMul]
  have hh := congrArg get ha
  rw [map_smul, hg] at hh
  refine Eq.trans ?_ hh
  let readout := get.comp (LinearMap.applyₗ (R := ℚ) (M₂ := SeqEnd A) (negEuler (A := A)))
  change (t.map _).sum = readout ((t.map fun p ↦ p.2 • (p.1.map Y).prod).sum)
  simp only [map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  obtain ⟨w, c⟩ := p
  have hw := (logarithmTerms_row l n hp).1
  cases w with
  | nil => simp_all
  | cons j w =>
    change c • rightBracket x (j :: w) = c • get (((j :: w).map Y).prod negEuler)
    rw [show ((j :: w).map Y).prod negEuler = _ from prod_ad_shiftMul x j w]
    change (j :: w).length = n at hw
    rw [hw, hg]

/-- Logarithms of products of exponentials stay in any rational Lie subalgebra
containing the input stages, coefficient by coefficient. -/
theorem expListLogCoeff_mem_lieSubalgebra (S : LieSubalgebra ℚ A)
    (l : List A) (hl : ∀ a ∈ l, a ∈ S) (n : ℕ) (hn : 0 < n) :
    expListLogCoeff l n ∈ S := by
  let x : {a : A // a ∈ l} → A := Subtype.val
  have hw (w : List {a : A // a ∈ l}) : rightBracket x w ∈ S := by
    induction w with
    | nil => exact S.zero_mem
    | cons a w ih =>
      cases w with
      | nil => exact hl a a.property
      | cons b w => exact S.lie_mem (hl a a.property) ih
  have h := sum_rightBracket_logarithmTerms l.attach n hn x
  have hm : ((CoeffWordTable.logarithmTerms l.attach n).map
      fun p ↦ p.2 • rightBracket x p.1).sum ∈ S := by
    apply list_sum_mem
    intro a ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    exact S.smul_mem p.2 (hw p.1)
  rw [h, show l.attach.map x = l from List.attach_map_subtype_val l] at hm
  have he := S.smul_mem (n : ℚ)⁻¹ hm
  simpa [smul_smul, Nat.ne_of_gt hn] using he

end FQFP
