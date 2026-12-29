/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Carleman.Approximant
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# The scalar quadratic equation `x' = x²`

The order-`N` recovered Carleman trajectory is the first `N` terms of a
geometric series. This module connects that explicit expression to the
existing approximant and the exact rational solution. On a symmetric interval
`[-T,T]`, uniform convergence holds exactly when `|a| * T < 1`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Topology
open MvPolynomial Filter

namespace Carleman.ScalarQuadratic

/-- The concrete polynomial vector field for `x' = x²`. -/
def vectorField : Unit → MvPolynomial Unit ℝ := fun _ => X () ^ 2

/-- The exact scalar solution, defined away from the pole in the ODE lemmas. -/
def solution (a t : ℝ) : ℝ := a / (1 - a * t)

private abbrev liftedCoordinate (a : ℝ) (N : ℕ) :=
  carlemanPowerCoordinate vectorField (fun _ => a) N ()

private lemma liftedCoordinate_hasDerivAt (a : ℝ) (N k : ℕ) (hk : k ≤ N) (t : ℝ) :
    HasDerivAt (liftedCoordinate a N k) ((k : ℝ) * liftedCoordinate a N (k + 1) t) t := by
  simpa only [one_mul, zero_mul, sub_zero] using
    carlemanPowerCoordinate_hasDerivAt_of_quadratic vectorField (fun _ => a) N ()
      (b := 0) (c := 1) (by simp [vectorField]) hk t

private def coordinatePolynomial (a : ℝ) (k r : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), (Nat.multichoose k j : ℝ) * a ^ (k + j) * t ^ j

private lemma coordinatePolynomial_initial (a : ℝ) (k r : ℕ) :
    coordinatePolynomial a k r 0 = a ^ k := by
  simp [coordinatePolynomial, Finset.sum_range_succ']

private lemma coordinatePolynomial_zero (a : ℝ) (k : ℕ) :
    coordinatePolynomial a k 0 = fun _ => a ^ k := by
  funext t
  simp [coordinatePolynomial]

private lemma multichoose_succ_mul (k j : ℕ) :
    (Nat.multichoose k (j + 1) : ℝ) * (j + 1) =
      (k : ℝ) * (Nat.multichoose (k + 1) j : ℝ) := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq,
    show k + (j + 1) - 1 = k + j by lia, show k + 1 + j - 1 = k + j by lia]
  exact_mod_cast (by simpa [Nat.add_sub_cancel, Nat.mul_comm] using
    Nat.choose_succ_right_eq (k + j) j)

private lemma coordinatePolynomial_hasDerivAt (a : ℝ) (k r : ℕ) (t : ℝ) :
    HasDerivAt (coordinatePolynomial a k (r + 1))
      ((k : ℝ) * coordinatePolynomial a (k + 1) r t) t := by
  have hterm (j : ℕ) : HasDerivAt
      (fun s ↦ (Nat.multichoose k (j + 1) : ℝ) * a ^ (k + (j + 1)) * s ^ (j + 1))
      ((k : ℝ) * ((Nat.multichoose (k + 1) j : ℝ) * a ^ (k + 1 + j) * t ^ j)) t := by
    refine ((hasDerivAt_pow (j + 1) t).const_mul
      ((Nat.multichoose k (j + 1) : ℝ) * a ^ (k + (j + 1)))).congr_deriv ?_
    rw [show k + (j + 1) = k + 1 + j by lia, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    linear_combination a ^ (k + 1 + j) * t ^ j * multichoose_succ_mul k j
  have hsum :=
    (HasDerivAt.fun_sum (u := Finset.range (r + 1)) (fun j _ => hterm j)).add_const (a ^ k)
  convert hsum using 1
  · funext s
    simp only [coordinatePolynomial, Finset.sum_range_succ']
    simp
  · simp only [coordinatePolynomial, Finset.mul_sum]

private lemma liftedCoordinate_eq_polynomial (a : ℝ) (N k r : ℕ) (hkr : k + r = N) :
    liftedCoordinate a N k = coordinatePolynomial a k r := by
  have eq_of_deriv {k r : ℕ} (hk : k ≤ N)
      (hpoly : ∀ t, HasDerivAt (coordinatePolynomial a k r)
        ((k : ℝ) * liftedCoordinate a N (k + 1) t) t) :
      liftedCoordinate a N k = coordinatePolynomial a k r :=
    eq_of_forall_hasDerivAt (liftedCoordinate_hasDerivAt a N k hk) hpoly (t₀ := 0)
      ((carlemanPowerCoordinate_initial vectorField (fun _ => a) N () hk).trans
        (coordinatePolynomial_initial a k r).symm)
  induction r generalizing k with
  | zero =>
    apply eq_of_deriv (by lia)
    intro t
    rw [coordinatePolynomial_zero, liftedCoordinate,
      carlemanPowerCoordinate_eq_zero _ _ _ _ (by lia : N < k + 1), mul_zero]
    exact hasDerivAt_const t (a ^ k)
  | succ r ih =>
    apply eq_of_deriv (by lia)
    rw [ih (k + 1) (by lia)]
    exact coordinatePolynomial_hasDerivAt a k r

/-- Every retained monomial coordinate has an explicit finite polynomial evolution. -/
lemma carlemanLiftedApproximant_pow_eq (a : ℝ) (N k r : ℕ) (hkr : k + r = N) (t : ℝ) :
    carlemanLiftedApproximant vectorField (fun _ => a) N t
        ((truncTotal Unit ℝ (N + 1)).rangeRestrict (X () ^ k)) =
      ∑ j ∈ Finset.range (r + 1), ((k + j - 1).choose j : ℝ) * a ^ (k + j) * t ^ j := by
  simpa only [liftedCoordinate, carlemanPowerCoordinate, coordinatePolynomial,
    Nat.multichoose_eq] using congrFun (liftedCoordinate_eq_polynomial a N k r hkr) t

/-- Order `N` retains exactly the first `N` terms of the geometric expansion.
The identity also covers the zero-order recovery convention. -/
lemma carlemanApproximant_eq_sum (a : ℝ) (N : ℕ) (t : ℝ) :
    carlemanApproximant vectorField (fun _ => a) N t () =
      a * ∑ j ∈ Finset.range N, (a * t) ^ j := by
  cases N with
  | zero => simp [carlemanApproximant_zero_order]
  | succ N =>
    simpa only [liftedCoordinate, carlemanPowerCoordinate_one, pow_one,
      coordinatePolynomial, Nat.multichoose_one, Nat.cast_one, one_mul, pow_add, mul_pow,
      Finset.mul_sum, mul_assoc] using
      congrFun (liftedCoordinate_eq_polynomial a (N + 1) 1 N (by lia)) t

@[simp] lemma solution_initial (a : ℝ) : solution a 0 = a := by
  simp [solution]

/-- The rational trajectory solves `x' = x²` wherever its denominator is nonzero. -/
lemma solution_hasDerivAt (a t : ℝ) (ht : 1 - a * t ≠ 0) :
    HasDerivAt (solution a) ((solution a t) ^ 2) t := by
  apply ((hasDerivAt_const t a).div
    ((hasDerivAt_const t 1).sub ((hasDerivAt_id t).const_mul a)) ht).congr_deriv
  dsimp [solution]
  field_simp
  ring

/-- Exact error, including the zero-order convention. -/
lemma solution_sub_carlemanApproximant (a : ℝ) (N : ℕ) (t : ℝ)
    (ht : 1 - a * t ≠ 0) :
    solution a t - carlemanApproximant vectorField (fun _ => a) N t () =
      a * (a * t) ^ N / (1 - a * t) := by
  rw [carlemanApproximant_eq_sum, solution]
  have hgeom := geom_sum_mul_neg (a * t) N
  field_simp
  linear_combination -a * hgeom

private lemma abs_mul_le_of_mem_Icc (a : ℝ) {T t : ℝ} (ht : t ∈ Set.Icc (-T) T) :
    |a * t| ≤ |a| * T := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg a)

/-- The interval hypothesis gives a positive denominator uniformly away from the pole. -/
lemma one_sub_mul_pos_of_mem_Icc (a T t : ℝ) (hq : |a| * T < 1)
    (ht : t ∈ Set.Icc (-T) T) : 0 < 1 - a * t :=
  sub_pos.mpr ((le_abs_self _).trans_lt ((abs_mul_le_of_mem_Icc a ht).trans_lt hq))

/-- The exact ODE holds within the certified closed interval, including its endpoints. -/
lemma solution_hasDerivWithinAt_of_mem_Icc (a T t : ℝ) (hq : |a| * T < 1)
    (ht : t ∈ Set.Icc (-T) T) :
    HasDerivWithinAt (solution a) ((solution a t) ^ 2) (Set.Icc (-T) T) t :=
  (solution_hasDerivAt a t (one_sub_mul_pos_of_mem_Icc a T t hq ht).ne').hasDerivWithinAt

/-- Geometric error bound uniform over the compact time interval `[-T,T]`. -/
lemma abs_solution_sub_carlemanApproximant_le (a T : ℝ) (hT : 0 ≤ T)
    (hq : |a| * T < 1) (N : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (-T) T) :
    |solution a t - carlemanApproximant vectorField (fun _ => a) N t ()| ≤
      |a| * (|a| * T) ^ N / (1 - |a| * T) := by
  have hden := one_sub_mul_pos_of_mem_Icc a T t hq ht
  have hat := abs_mul_le_of_mem_Icc a ht
  rw [solution_sub_carlemanApproximant a N t hden.ne', abs_div, abs_mul, abs_pow,
    abs_of_pos hden]
  apply div_le_div₀
  · positivity
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg (a * t)) hat N) (abs_nonneg a)
  · exact sub_pos.mpr hq
  · exact sub_le_sub_left ((le_abs_self _).trans hat) 1

/-- The recovered Carleman trajectories converge uniformly on every certified interval. -/
lemma tendstoUniformlyOn_carlemanApproximant (a T : ℝ) (hT : 0 ≤ T) (hq : |a| * T < 1) :
    TendstoUniformlyOn (fun N t => carlemanApproximant vectorField (fun _ => a) N t ())
      (solution a) atTop (Set.Icc (-T) T) := by
  have hlim : Tendsto (fun N : ℕ => |a| * (|a| * T) ^ N / (1 - |a| * T)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg (abs_nonneg a) hT) hq).const_mul |a|).div_const (1 - |a| * T)
  refine TauCeti.tendstoUniformlyOn_of_dist_le hlim (Eventually.of_forall fun N t ht => ?_)
  rw [dist_comm, Real.dist_eq]
  exact abs_solution_sub_carlemanApproximant_le a T hT hq N t ht

/-- Pointwise convergence throughout the geometric expansion domain. -/
lemma tendsto_carlemanApproximant (a t : ℝ) (ht : |a * t| < 1) :
    Tendsto (fun N => carlemanApproximant vectorField (fun _ => a) N t ()) atTop
      (𝓝 (solution a t)) := by
  exact (tendstoUniformlyOn_carlemanApproximant a |t| (abs_nonneg t)
    (by simpa only [abs_mul] using ht)).tendsto_at ⟨neg_abs_le t, le_abs_self t⟩

/-- Away from the pole, the geometric expansion domain is necessary as well as sufficient. -/
lemma tendsto_carlemanApproximant_iff (a t : ℝ) (ht : 1 - a * t ≠ 0) :
    Tendsto (fun N => carlemanApproximant vectorField (fun _ => a) N t ()) atTop
      (𝓝 (solution a t)) ↔ |a * t| < 1 := by
  by_cases ha : a = 0
  · simp [ha, carlemanApproximant_eq_sum, solution]
  have hs : solution a t ≠ 0 := div_ne_zero ha ht
  rw [← tendsto_const_sub_iff (solution a t), sub_self]
  simp_rw [solution_sub_carlemanApproximant a _ t ht]
  simpa only [smul_eq_mul, mul_zero, solution, div_mul_eq_mul_div] using
    (tendsto_const_smul_iff₀ (f := fun N : ℕ => (a * t) ^ N) (a := 0) (l := atTop) hs).trans
      tendsto_pow_atTop_nhds_zero_iff

/-- The endpoint opposite the sign of `a` detects failure of uniform convergence,
even if the other endpoint is a pole. -/
lemma tendstoUniformlyOn_carlemanApproximant_iff (a T : ℝ) (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun N t => carlemanApproximant vectorField (fun _ => a) N t ())
      (solution a) atTop (Set.Icc (-T) T) ↔ |a| * T < 1 := by
  refine ⟨fun hu => ?_, tendstoUniformlyOn_carlemanApproximant a T hT⟩
  obtain ⟨t, ht, he⟩ : ∃ t ∈ Set.Icc (-T) T, a * t = -(|a| * T) := by
    rcases le_total 0 a with ha | ha
    · exact ⟨-T, Set.left_mem_Icc.mpr (neg_le_self hT), by rw [abs_of_nonneg ha, mul_neg]⟩
    · exact ⟨T, Set.right_mem_Icc.mpr (neg_le_self hT), by rw [abs_of_nonpos ha, neg_mul, neg_neg]⟩
  have hd : 1 - a * t ≠ 0 := by rw [he, sub_neg_eq_add]; positivity
  simpa only [he, abs_neg, abs_of_nonneg (mul_nonneg (abs_nonneg a) hT)] using
    (tendsto_carlemanApproximant_iff a t hd).mp (hu.tendsto_at ht)

end Carleman.ScalarQuadratic
