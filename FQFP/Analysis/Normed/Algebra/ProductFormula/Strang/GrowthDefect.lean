/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Strang.GrowthConjugation
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.NormDisk

/-!
# Right logarithmic derivative of the symmetric Strang stage

In each differentiated factor the preceding product conjugates one physical letter.
The linear part of these conjugations changes sign on reversing the schedule.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP NormedSpace Finset
attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] clockRealAlgebra

variable {A : Type*} [NormedRing A] {m : ℕ}

private def pairs (H : Fin m → A) : List (Fin m) → A
  | [] => 0
  | i :: l => ⁅H i, (l.map H).sum⁆ + pairs H l

private theorem pairs_append (H : Fin m → A) (l k : List (Fin m)) :
    pairs H (l ++ k) = pairs H l + pairs H k + ⁅(l.map H).sum, (k.map H).sum⁆ := by
  induction l with
  | nil => simp [pairs]
  | cons i l ih =>
    simp only [List.cons_append, pairs, ih, List.map_append, List.sum_append,
      lie_add, List.map_cons, List.sum_cons, add_lie]
    abel

private theorem pairs_reverse (H : Fin m → A) (l : List (Fin m)) :
    pairs H l.reverse = -pairs H l := by
  induction l with
  | nil => simp [pairs]
  | cons i l ih =>
    simp only [List.reverse_cons, pairs_append, ih, pairs, List.map_nil, List.sum_nil, lie_zero,
      add_zero, List.map_reverse, List.sum_reverse, List.map_cons, List.sum_cons]
    rw [← lie_skew (H i) (l.map H).sum]
    abel

variable [NormedAlgebra ℂ A]

private def product (H : Fin m → A) (l : List (Fin m)) (z : ℂ) : A :=
  (l.map fun i ↦ exp (z • H i)).prod

private theorem product_append (H : Fin m → A) (l k : List (Fin m)) (z : ℂ) :
    product H (l ++ k) z = product H l z * product H k z := by simp [product]

variable [NormedAlgebra ℚ A] [CompleteSpace A]

private theorem product_inverse (H : Fin m → A) (l : List (Fin m)) (z : ℂ) :
    product H l z * product H l.reverse (-z) = 1 := by
  simpa [product, List.map_reverse, List.map_map, Function.comp_def, neg_smul] using
    prod_exp_mul_reverse_neg_eq_one (l.map fun i ↦ z • H i)

omit [NormedAlgebra ℚ A] in
private theorem differentiable_product (H : Fin m → A) (l : List (Fin m)) :
    Differentiable ℂ (product H l) :=
  List.differentiable_list_prod l _ (fun i _ ↦ differentiable_exp_smul_const ℂ (H i))

private def logDerivative (H : Fin m → A) (l : List (Fin m)) (z : ℂ) :=
  deriv (product H l) z * product H l.reverse (-z)

private theorem logDerivative_append_singleton (H : Fin m → A) (l : List (Fin m)) (i : Fin m)
    (z : ℂ) : logDerivative H (l ++ [i]) z = logDerivative H l z +
      product H l z * H i * product H l.reverse (-z) := by
  have he : product H (l ++ [i]) = fun w ↦ product H l w * exp (w • H i) := by
    funext w; simp [product]
  have hh := ((differentiable_product H l z).hasDerivAt.mul
    (hasDerivAt_exp_smul_const' (H i) z)).deriv
  change deriv (fun w ↦ product H l w * exp (w • H i)) z = _ at hh
  simp only [logDerivative, he, hh, List.reverse_append, List.reverse_singleton, product_append]
  simp only [product, List.map_singleton, List.prod_singleton, neg_smul, add_mul, mul_assoc,
    ← mul_assoc (exp (z • H i)), exp_mul_neg_self, one_mul]

variable [NormOneClass A]

private theorem norm_prefix_conj (H : Fin m → A) (l : List (Fin m)) (i : Fin m)
    {K : ℝ} (hK : IsCommutatorGrowthBound H K) (z : ℂ)
    (hz : (l.length * ‖z‖) * (2 * K) ≤ 1 / 2) :
    ‖product H l z * H i * product H l.reverse (-z) -
      (H i + z • ⁅(l.map H).sum, H i⁆)‖ ≤
      2 * (l.length * ‖z‖) ^ 2 * pairCommutatorNormSum H * (2 * K) := by
  have h := norm_multiConj_sub_linear_le_of_growth H l.reverse.get i hK z (by simpa using hz)
  dsimp only at h
  have hmap (g : Fin m → A) : (List.ofFn fun j ↦ g (l.reverse.get j)) = l.reverse.map g :=
    List.ofFn_getElem_eq_map l.reverse g
  have hp : multiConj (fun j ↦ z • H (l.reverse.get j)) (H i) 1 =
      product H l z * H i * product H l.reverse (-z) := by
    simp only [multiConj, product, one_smul, neg_smul, hmap (fun i ↦ exp (z • H i)),
      hmap (fun i ↦ exp (-(z • H i))), List.map_reverse, List.reverse_reverse]
  have he : (∑ j, z • H (l.reverse.get j)) = z • (l.map H).sum := by
    rw [← smul_sum, ← List.sum_ofFn, hmap H, List.map_reverse, List.sum_reverse]
  rw [hp, he, smul_lie] at h
  simpa only [List.length_reverse] using h

private theorem norm_logDerivative_sub_le (H : Fin m → A) (N : ℕ) {K : ℝ}
    (hK : IsCommutatorGrowthBound H K) (z : ℂ) (hz : (N * ‖z‖) * (2 * K) ≤ 1 / 2)
    (l : List (Fin m)) (hl : l.length ≤ N) :
    ‖logDerivative H l z - ((l.map H).sum + z • pairs H l)‖ ≤
      l.length * (2 * (N * ‖z‖) ^ 2 * pairCommutatorNormSum H * (2 * K)) := by
  induction l using List.reverseRecOn with
  | nil =>
    have he : product H [] = fun _ ↦ 1 := rfl
    simp [logDerivative, he, pairs, product]
  | append_singleton l i ih =>
    have hlen : l.length ≤ N := by simp at hl; lia
    have hlen' : (l.length : ℝ) ≤ N := by exact_mod_cast hlen
    have hh := norm_prefix_conj H l i hK z (show l.length * ‖z‖ * (2 * K) ≤ 1 / 2 from
      le_trans (by gcongr; linarith [hK.1]) hz)
    have hd := ih hlen
    rw [logDerivative_append_singleton, pairs_append]
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, pairs,
      List.map_nil, List.sum_nil, lie_zero, add_zero, smul_add, List.length_append,
      List.length_singleton, Nat.cast_add, Nat.cast_one]
    rw [show logDerivative H l z + product H l z * H i * product H l.reverse (-z) -
        ((l.map H).sum + H i + (z • pairs H l + z • ⁅(l.map H).sum, H i⁆)) =
        (logDerivative H l z - ((l.map H).sum + z • pairs H l)) +
          (product H l z * H i * product H l.reverse (-z) - (H i + z • ⁅(l.map H).sum, H i⁆)) by
      abel, add_mul, one_mul]
    apply (norm_add_le _ _).trans (add_le_add hd (hh.trans ?_))
    gcongr <;> first | linarith [hK.1] | exact pairCommutatorNormSum_nonneg H

private def schedule (m : ℕ) := List.finRange m ++ (List.finRange m).reverse

private theorem schedule_reverse (m : ℕ) : (schedule m).reverse = schedule m := by
  simp [schedule]

omit [NormedAlgebra ℚ A] [CompleteSpace A] [NormOneClass A] in
private theorem eq_product (H : Fin m → A) :
    complexStrang H = fun z ↦ product H (schedule m) ((1 / 2 : ℂ) * z) := by
  funext z
  simp only [complexStrang, suzuki2_eq_prod, Pi.smul_apply, clockReal_smul, smul_smul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, product, schedule,
    List.map_append, List.prod_append]

omit [NormOneClass A] in
/-- At every complex time the reflected symmetric stage is its inverse. -/
theorem complexStrang_mul_neg (H : Fin m → A) (z : ℂ) :
    complexStrang H z * complexStrang H (-z) = 1 := by
  simpa only [eq_product, schedule_reverse, mul_neg] using
    product_inverse H (schedule m) ((1 / 2 : ℂ) * z)

omit [NormOneClass A] in
private def complexStrangUnit (H : Fin m → A) (z : ℂ) : Aˣ :=
  ⟨complexStrang H z, complexStrang H (-z), complexStrang_mul_neg H z,
    by simpa only [neg_neg] using complexStrang_mul_neg H (-z)⟩

omit [NormOneClass A] in
/-- The Strang product is invertible at every complex time. -/
theorem isUnit_complexStrang (H : Fin m → A) (z : ℂ) : IsUnit (complexStrang H z) :=
  (complexStrangUnit H z).isUnit

omit [NormOneClass A] in
/-- Inverting the complex Strang product negates the physical time. -/
theorem inverse_complexStrang (H : Fin m → A) (z : ℂ) :
    Ring.inverse (complexStrang H z) = complexStrang H (-z) :=
  Ring.inverse_unit (complexStrangUnit H z)

/-- On the commutator growth disk the Strang logarithmic derivative differs from the
exact generator by a cubic-commutator constant times the square of the physical time. -/
theorem norm_deriv_complexStrang_mul_neg_sub_le (H : Fin m → A) {K : ℝ}
    (hK : IsCommutatorGrowthBound H K) (z : ℂ) (hz : (m * ‖z‖) * (2 * K) ≤ 1 / 2) :
    ‖deriv (complexStrang H) z * complexStrang H (-z) - (List.ofFn H).sum‖ ≤
      4 * (m : ℝ) ^ 3 * pairCommutatorNormSum H * K * ‖z‖ ^ 2 := by
  let w := (1 / 2 : ℂ) * z
  have hw : ‖w‖ = 1 / 2 * ‖z‖ := by simp [w]
  have hlen : (schedule m).length = 2 * m := by simp [schedule]; lia
  have hp : pairs H (schedule m) = 0 := by
    simp [schedule, pairs_append, pairs_reverse, List.map_reverse]
  have hs : ((schedule m).map H).sum = (List.ofFn H).sum + (List.ofFn H).sum := by
    simp [schedule, List.map_reverse, List.finRange, List.map_ofFn, Function.comp_def]
  have hh := norm_logDerivative_sub_le H (2 * m) hK w (by
    rw [hw]; push_cast; linarith only [hz]) (schedule m) hlen.le
  rw [hp, smul_zero, add_zero, hs, hlen, hw] at hh
  have hd := ((differentiable_product H (schedule m) w).hasDerivAt.scomp z
    ((hasDerivAt_id z).const_mul (1 / 2 : ℂ))).deriv
  change deriv (fun v ↦ product H (schedule m) ((1 / 2 : ℂ) * v)) z =
    (1 / 2 * 1 : ℂ) • deriv (product H (schedule m)) w at hd
  rw [mul_one] at hd
  have hlog : deriv (product H (schedule m)) w *
      product H (schedule m) ((1 / 2 : ℂ) * -z) = logDerivative H (schedule m) w := by
    simp only [logDerivative, schedule_reverse, w, mul_neg]
  rw [eq_product, hd, smul_mul_assoc]
  simp only [hlog]
  have half (a : A) : (1 / 2 : ℂ) • (a + a) = a := by
    rw [smul_add, ← add_smul]; norm_num
  rw [← half (List.ofFn H).sum, ← smul_sub, norm_smul]
  apply (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq
  push_cast
  norm_num
  ring

end TrotterError
