/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Lie.BCH.ClockField
public import FQFP.Algebra.Lie.BCH.LogarithmWords

/-!
# Modified generator for a Strang step with a translating clock

Each outer half step traverses the same clock interval as the full inner step in
the opposite direction. Applying the formal logarithm to the constant state gives
multiplication coefficients for all nonlinear terms, independent of the truncation.
-/

@[expose] public noncomputable section

namespace FQFP

open PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- Speeds and multiplication terms of a symmetric sweep, in product order.
An empty list advances only the clock. -/
def strangClockStages (b : ℚ) : List A → List (ℚ × A)
  | [] => [(b, 0)]
  | [x] => [(b, x)]
  | x :: y :: xs =>
    let half := (b, (2 : ℚ)⁻¹ • x)
    half :: strangClockStages (-b) (y :: xs) ++ [half]

/-- The signed clock stages themselves form a palindrome. -/
theorem strangClockStages_reverse (b : ℚ) (l : List A) :
    (strangClockStages b l).reverse = strangClockStages b l := by
  match l with
  | [] => simp [strangClockStages]
  | [x] => simp [strangClockStages]
  | x :: y :: xs => simp [strangClockStages, strangClockStages_reverse (-b) (y :: xs)]

/-- A nonempty step has two half factors for each outer generator and one central
factor. The empty step consists solely of clock translation. -/
theorem length_strangClockStages (b : ℚ) (l : List A) :
    (strangClockStages b l).length = max 1 (2 * l.length - 1) := by
  match l with
  | [] | [_] => simp [strangClockStages]
  | x :: y :: xs =>
    simp only [strangClockStages, List.length_append, List.length_cons, List.length_nil,
      length_strangClockStages (-b) (y :: xs)]
    lia

/-- Changing the representation of the physical potentials by a linear map
preserves the clock schedule. -/
theorem strangClockStages_map {B : Type*} [Ring B] [Algebra ℚ B]
    (T : A →ₗ[ℚ] B) (b : ℚ) (l : List A) :
    strangClockStages b (l.map T) = (strangClockStages b l).map (Prod.map id T) := by
  match l with
  | [] | [_] => simp [strangClockStages]
  | x :: y :: xs =>
    have ih := strangClockStages_map T (-b) (y :: xs)
    simp only [List.map_cons] at ih
    simp [strangClockStages, ih]

/-- Every factor traverses the same absolute clock distance. -/
theorem abs_speed_strangClockStages (b : ℚ) (l : List A) {p : ℚ × A}
    (hp : p ∈ strangClockStages b l) : |p.1| = |b| := by
  induction l generalizing b with
  | nil =>
    obtain rfl : p = (b, 0) := by simpa [strangClockStages] using hp
    rfl
  | cons x v ih =>
    cases v with
    | nil =>
      obtain rfl : p = (b, x) := by simpa [strangClockStages] using hp
      rfl
    | cons y ys =>
      simp only [strangClockStages, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | hp) | rfl
      · rfl
      · simpa using ih (-b) hp
      · rfl

/-- The clock differential operators of a Strang step. -/
def strangClockFields (D : Module.End ℚ A) (b : ℚ) (l : List A) : List (Module.End ℚ A) :=
  (strangClockStages b l).map fun p ↦ clockField D p.1 p.2

/-- Reversing the list of clock fields leaves the step unchanged. -/
theorem strangClockFields_reverse (D : Module.End ℚ A) (b : ℚ) (l : List A) :
    (strangClockFields D b l).reverse = strangClockFields D b l := by
  rw [strangClockFields, ← List.map_reverse, strangClockStages_reverse]

/-- The linear logarithm term is transport at total speed `b` plus the sum of the fields. -/
theorem sum_strangClockFields (D : Module.End ℚ A) (b : ℚ) (l : List A) :
    (strangClockFields D b l).sum = clockField D b l.sum := by
  match l with
  | [] => simp [strangClockFields, strangClockStages]
  | [x] => simp [strangClockFields, strangClockStages]
  | x :: y :: xs =>
    have ih := sum_strangClockFields D (-b) (y :: xs)
    simp only [strangClockFields, strangClockStages, List.map_cons, List.map_append,
      List.map_nil, List.sum_cons, List.sum_append, List.sum_nil, add_zero]
    change clockField D b ((2 : ℚ)⁻¹ • x) +
      (strangClockFields D (-b) (y :: xs)).sum + clockField D b ((2 : ℚ)⁻¹ • x) = _
    rw [ih]
    simp only [clockField, map_add, map_smul, neg_smul, List.sum_cons]
    module

/-- Homogeneous physical correction of the clocked Strang logarithm (used for odd degrees ≥ 3). -/
def strangClockCorrection (D : Module.End ℚ A) (b : ℚ) (l : List A) (n : ℕ) : A :=
  expListLogCoeff (strangClockFields D b l) n 1

/-- Every nonlinear clock coefficient is a multiplication operator. -/
theorem expListLogCoeff_strangClockFields (D : Module.End ℚ A)
    (hD : ∀ u v, D (u * v) = D u * v + u * D v) (b : ℚ) (l : List A) (n : ℕ) (hn : 1 < n) :
    expListLogCoeff (strangClockFields D b l) n =
      Algebra.lmul ℚ A (strangClockCorrection D b l n) :=
  expListLogCoeff_clockField_eq_lmul D hD Prod.fst Prod.snd (strangClockStages b l) n hn

/-- Step times truncated modified generator, as a series in the auxiliary step. -/
def strangClockLogTrunc (D : Module.End ℚ A) (b : ℚ) (l : List A) (q : ℕ) :
    PowerSeries (Module.End ℚ A) :=
  mk fun n ↦ if n = 1 then clockField D b l.sum else
    if n < 2 * q ∧ Odd n then Algebra.lmul ℚ A (strangClockCorrection D b l n) else 0

/-- Exponentiating the truncated generator matches the formal cell in all degrees up to
and including `2*q`. The higher coefficients are independent of `q`. -/
theorem coeff_formalExp_strangClockLogTrunc (D : Module.End ℚ A)
    (hD : ∀ u v, D (u * v) = D u * v + u * D v) (b : ℚ) (l : List A) (q n : ℕ)
    (hn : n ≤ 2 * q) :
    coeff n (formalExp (strangClockLogTrunc D b l q)) =
      expListTerm (strangClockFields D b l) n := by
  conv_rhs =>
    rw [← coeff_expListSeries, ← formalExp_formalLog (expListSeries (strangClockFields D b l))
      (by simp [expListSeries])]
  apply coeff_formalExp_congr
  intro i hi hin
  rw [strangClockLogTrunc, coeff_mk, coeff_formalLog_expListSeries]
  split_ifs with h ho
  · rw [h, expListLogCoeff_one, sum_strangClockFields]
  · exact (expListLogCoeff_strangClockFields D hD b l i (by lia)).symm
  · apply (expListLogCoeff_eq_zero_of_reverse_eq _ (strangClockFields_reverse ..) i _).symm
    rcases Nat.even_or_odd i with he | he
    · exact he
    · obtain ⟨k, hk⟩ := he
      exfalso
      apply ho
      exact ⟨by lia, k, hk⟩

/-- A differential Lie subalgebra containing the physical inputs also contains every
positive-degree correction. This allows imposing reality or other linear symmetries
on the entire coefficient at once. -/
theorem strangClockCorrection_mem (D : Module.End ℚ A)
    (hD : ∀ u v, D (u * v) = D u * v + u * D v)
    (S : LieSubalgebra ℚ A) (hs : ∀ x ∈ S, D x ∈ S)
    (b : ℚ) (l : List A) (hl : ∀ x ∈ l, x ∈ S) (n : ℕ) (hn : 0 < n) :
    strangClockCorrection D b l n ∈ S := by
  let T : LieSubalgebra ℚ (Module.End ℚ A) :=
    { carrier := {P | ∃ c : ℚ, ∃ x ∈ S, P = clockField D c x}
      zero_mem' := ⟨0, 0, S.zero_mem, by simp [clockField]⟩
      add_mem' := by
        rintro _ _ ⟨b, x, hx, rfl⟩ ⟨c, y, hy, rfl⟩
        exact ⟨b + c, x + y, S.add_mem hx hy, by simp [clockField, add_smul]; abel⟩
      smul_mem' := by
        rintro c _ ⟨b, x, hx, rfl⟩
        exact ⟨c * b, c • x, S.smul_mem c hx, by simp [clockField, smul_add, smul_smul]⟩
      lie_mem' := by
        rintro _ _ ⟨b, x, hx, rfl⟩ ⟨c, y, hy, rfl⟩
        refine ⟨0, _, S.add_mem (S.sub_mem (S.smul_mem b (hs y hy))
          (S.smul_mem c (hs x hx))) (S.lie_mem hx hy), ?_⟩
        rw [lie_clockField D hD]
        simp [clockField] }
  have stages (a : ℚ) (v : List A) (hv : ∀ x ∈ v, x ∈ S) :
      ∀ p ∈ strangClockStages a v, p.2 ∈ S := by
    induction v generalizing a with
    | nil => simp [strangClockStages]
    | cons x v ih =>
      cases v with
      | nil => simpa [strangClockStages] using hv x List.mem_cons_self
      | cons y ys =>
        have hh := S.smul_mem (2 : ℚ)⁻¹ (hv x List.mem_cons_self)
        intro p hp
        simp only [strangClockStages, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hp
        rcases hp with (rfl | hin) | rfl
        · exact hh
        · exact ih (-a) (fun u hu ↦ hv u (List.mem_cons_of_mem _ hu)) p hin
        · exact hh
  have hm := expListLogCoeff_mem_lieSubalgebra T (strangClockFields D b l) (by
    intro P hP
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hP
    exact ⟨p.1, p.2, stages b l hl p hp, rfl⟩) n hn
  obtain ⟨c, x, hx, he⟩ := hm
  have hd : D 1 = 0 := by simpa using hD 1 1
  simpa [strangClockCorrection, he, clockField, hd] using hx

end FQFP
