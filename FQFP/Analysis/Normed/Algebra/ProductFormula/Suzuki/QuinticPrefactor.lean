/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Suzuki.LocalError
public import FQFP.Analysis.Normed.Algebra.BCH.CommutatorWeights
import FQFP.Analysis.SpecialFunctions.Integrals.Monomial

/-!
# Eight-commutator one-step bound for the binary fourth-order Suzuki formula

The grouped conjugation remainder at order four is certified in the right-nested
commutator order of Childs et al., Appendix J, Proposition J.1 (arXiv:1912.08854v3).
-/

@[expose] public noncomputable section

open Finset NormedSpace TrotterError
open scoped RealScalar

namespace FQFP.BCH

attribute [local instance] LieRing.ofAssociativeRing

/-- A real coefficient with a rational midpoint and a certified absolute error. -/
private structure Enclosure where
  val : ℝ
  mid : ℚ
  rad : ℚ
  spec : |val - (mid : ℝ)| ≤ (rad : ℝ)

namespace Enclosure

private def rat (r : ℚ) : Enclosure := ⟨r, r, 0, by simp⟩

private def bound (x : Enclosure) : ℚ := |x.mid| + x.rad

private lemma abs_le_bound (x : Enclosure) : |x.val| ≤ (x.bound : ℝ) := by
  push_cast [bound]
  calc
    _ = |(x.val - x.mid) + x.mid| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le ..).trans (by linarith [x.spec])

private def add (x y : Enclosure) : Enclosure where
  val := x.val + y.val
  mid := x.mid + y.mid
  rad := x.rad + y.rad
  spec := by
    push_cast
    rw [add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add x.spec y.spec)

private def neg (x : Enclosure) : Enclosure :=
  ⟨-x.val, -x.mid, x.rad, by rw [Rat.cast_neg, neg_sub_neg, abs_sub_comm]; exact x.spec⟩

private def mul (x y : Enclosure) : Enclosure where
  val := x.val * y.val
  mid := x.mid * y.mid
  rad := x.rad * y.bound + |x.mid| * y.rad
  spec := by
    push_cast
    rw [show x.val * y.val - (x.mid : ℝ) * y.mid =
      (x.val - x.mid) * y.val + x.mid * (y.val - y.mid) by ring]
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul]
    have hr := (abs_nonneg _).trans x.spec
    exact add_le_add (mul_le_mul x.spec y.abs_le_bound (abs_nonneg _) hr)
      (mul_le_mul_of_nonneg_left y.spec (abs_nonneg _))

private def parameter : Enclosure where
  val := suzukiP
  mid := 414490771794375 / 10 ^ 15
  rad := 1 / 10 ^ 15
  spec := by
    obtain ⟨hl, hu⟩ := suzukiP_mem_tight_rational_interval
    rw [abs_le]
    push_cast
    constructor <;> linarith

end Enclosure

/-- Coordinates through order three in the two generators and the words on `[b,a]`. -/
private structure Jet where
  x : Enclosure
  y : Enclosure
  c : Enclosure
  ac : Enclosure
  bc : Enclosure
  aac : Enclosure
  abc : Enclosure
  bac : Enclosure
  bbc : Enclosure

namespace Jet

private def initial : Jet :=
  let half := Enclosure.rat (-1 / 2)
  let zero := Enclosure.rat 0
  ⟨half, half, zero, zero, zero, zero, zero, zero, zero⟩

/-- Exchange the two generators. The innermost commutator changes sign. -/
private def swap (j : Jet) : Jet :=
  ⟨j.y, j.x, j.c.neg, j.bc.neg, j.ac.neg, j.bbc.neg, j.bac.neg, j.abc.neg, j.aac.neg⟩

/-- Conjugate by the negative of a first-generator stage and add its kick. -/
private def push (j : Jet) (s : Enclosure) : Jet :=
  let sq := (s.mul s).mul (.rat (1 / 2))
  let cube := (sq.mul s).mul (.rat (1 / 3))
  ⟨j.x.add s, j.y, j.c.add (s.mul j.y),
    (j.ac.add (s.mul j.c).neg).add (sq.mul j.y).neg, j.bc,
    ((j.aac.add (s.mul j.ac).neg).add (sq.mul j.c)).add (cube.mul j.y),
    j.abc.add (s.mul j.bc).neg, j.bac, j.bbc⟩

private def term {A : Type*} [Ring A] [Algebra ℝ A] (j : Jet) (a b : A) : Fin 4 → A :=
  let c := ⁅b, a⁆
  ![j.x.val • a + j.y.val • b, j.c.val • c,
    j.ac.val • ⁅a, c⁆ + j.bc.val • ⁅b, c⁆,
    j.aac.val • ⁅a, ⁅a, c⁆⁆ + j.abc.val • ⁅a, ⁅b, c⁆⁆ +
      j.bac.val • ⁅b, ⁅a, c⁆⁆ + j.bbc.val • ⁅b, ⁅b, c⁆⁆]

private lemma term_swap {A : Type*} [Ring A] [Algebra ℝ A] (j : Jet) (a b : A) (i : Fin 4) :
    j.swap.term b a i = j.term a b i := by
  have hab : ⁅a, b⁆ = -⁅b, a⁆ := (lie_skew a b).symm
  fin_cases i <;> simp only [term, swap, Enclosure.neg, Matrix.cons_val, Fin.reduceFinMk, hab,
    lie_neg, neg_smul, smul_neg, neg_neg] <;> abel

/-- The four new absolute weights in the `a` half of the eight-word table.
The four summands in the first entry come from orders zero through three of the old jet. -/
private def increment (j : Jet) (s : Enclosure) : Fin 8 → ℚ :=
  let t := s.bound
  ![t ^ 4 * j.y.bound / 24 + t ^ 3 * j.c.bound / 6 +
      t ^ 2 * j.ac.bound / 2 + t * j.aac.bound,
    t ^ 2 * j.bc.bound / 2 + t * j.abc.bound, t * j.bac.bound, t * j.bbc.bound,
    0, 0, 0, 0]

end Jet

private def weighted {A : Type*} [NormedRing A] (w : Fin 8 → ℚ) (a b : A) : ℝ :=
  ∑ i, (w i : ℝ) * ‖binaryQuinticCommutator a b i‖

private lemma weighted_swap {A : Type*} [NormedRing A] (w : Fin 8 → ℚ) (a b : A) :
    weighted (fun i ↦ w i.rev) b a = weighted w a b := by
  have hab : ⁅a, b⁆ = -⁅b, a⁆ := (lie_skew a b).symm
  unfold weighted
  refine (sum_congr rfl fun i _ ↦ ?_).trans (Equiv.sum_comp Fin.revPerm _)
  simp only [Fin.revPerm_apply]
  suffices binaryQuinticCommutator b a i = -binaryQuinticCommutator a b i.rev by
    rw [this, norm_neg]
  fin_cases i <;> dsimp only [Fin.rev, binaryQuinticCommutator] <;> rw [hab] <;>
    simp only [lie_neg] <;> rfl

section RealAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The order-four remainder added by one stage, before integrating in time. -/
private lemma layer_le (j : Jet) (s : Enclosure) (a b : A) :
    ∑ k : Fin 4, ‖adPow (-(s.val • a)) (4 - (k : ℕ)) (j.term a b k)‖ /
      (Nat.factorial (4 - (k : ℕ)) : ℝ) ≤ weighted (j.increment s) a b := by
  have hab : ⁅a, b⁆ = -⁅b, a⁆ := (lie_skew a b).symm
  have hnorm (x : Enclosure) (v : A) : ‖x.val • v‖ ≤ (x.bound : ℝ) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right x.abs_le_bound (norm_nonneg _)
  have scalar (n : ℕ) (v : A) :
      ‖adPow (-(s.val • a)) n v‖ ≤ (s.bound : ℝ) ^ n * ‖adPow a n v‖ := by
    rw [← neg_smul, adPow_smul_left, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg]
    gcongr
    exact s.abs_le_bound
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin 4))) fun k _ ↦
    div_le_div_of_nonneg_right (scalar (4 - (k : ℕ)) (j.term a b k)) (by positivity :
      0 ≤ (Nat.factorial (4 - (k : ℕ)) : ℝ))
  refine h.trans ?_
  let v := binaryQuinticCommutator a b
  let t : ℝ := s.bound
  have hs : 0 ≤ t := (abs_nonneg _).trans s.abs_le_bound
  calc
    _ = t ^ 4 * ‖j.y.val • v 0‖ / 24 + (t ^ 3 * ‖j.c.val • v 0‖ / 6 +
          (t ^ 2 * ‖j.ac.val • v 0 + j.bc.val • v 1‖ / 2 +
            t * ‖j.aac.val • v 0 + j.abc.val • v 1 + j.bac.val • v 2 + j.bbc.val • v 3‖)) := by
      have hflip : ‖j.y.val • ⁅a, ⁅a, ⁅a, ⁅a, b⁆⁆⁆⁆‖ = ‖j.y.val • v 0‖ := by
        change _ = ‖j.y.val • ⁅a, ⁅a, ⁅a, ⁅b, a⁆⁆⁆⁆‖
        rw [hab]
        simp only [lie_neg, smul_neg, norm_neg]
      simp [Fin.sum_univ_succ, Jet.term, adPow, lie_add, lie_smul, Nat.factorial, t, v, hflip]
    _ ≤ _ := by
      repeat grw [norm_add_le]
      repeat grw [hnorm]
      apply le_of_eq
      simp [weighted, Fin.sum_univ_succ, Jet.increment, v, t]
      ring

private def Models {m : ℕ} (a b : A) (K : Fin m → A) (B : A)
    (j : Jet) (w : Fin 8 → ℚ) : Prop :=
  (∀ i : Fin 4, groupedConjCoeff (fun k ↦ -K k) K B i = j.term a b i) ∧
    groupedConjBound (fun k ↦ -K k) K B 4 ≤ weighted w a b

private lemma models_initial (a b : A) :
    Models a b Fin.elim0 (-(1 / 2 : ℝ) • (a + b)) Jet.initial (fun _ ↦ 0) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [groupedConjCoeff, Jet.initial, Jet.term, Enclosure.rat, smul_add]
  · simp [groupedConjBound, weighted]

private lemma models_push {m : ℕ} {a b B : A} {K : Fin m → A} {j : Jet} {w : Fin 8 → ℚ}
    (hj : Models a b K B j w) (s : Enclosure) :
    Models b a (Fin.snoc K (s.val • a)) B (j.push s).swap
      (fun i ↦ w i.rev + j.increment s i.rev) := by
  obtain ⟨hc, hw⟩ := hj
  have atDegree (n : ℕ) (hn : n < 4) : groupedConjCoeff _ K B n = _ := hc ⟨n, hn⟩
  have h0 := atDegree 0 (by decide)
  have h1 := atDegree 1 (by decide)
  have h2 := atDegree 2 (by decide)
  have h3 := atDegree 3 (by decide)
  have hab : ⁅a, b⁆ = -⁅b, a⁆ := (lie_skew a b).symm
  constructor
  · intro i
    rw [Jet.term_swap]
    fin_cases i <;>
      simp only [groupedConjCoeff, Fin.snoc_castSucc, Fin.snoc_last, ← neg_smul, adPow_smul_left]
    all_goals
      norm_num [Finset.sum_range_succ, h0, h1, h2, h3, Jet.term, Jet.push, Enclosure.mul,
        Enclosure.add, Enclosure.neg, Enclosure.rat, adPow, lie_add, lie_smul, Nat.factorial]
      try rw [hab]
      try simp only [lie_neg, smul_neg]
      module
  · rw [show (fun i : Fin 8 ↦ w i.rev + j.increment s i.rev) =
        (fun i ↦ (w + j.increment s) i.rev) from rfl, weighted_swap]
    simp only [groupedConjBound, Fin.snoc_castSucc, Fin.snoc_last]
    rw [← Fin.sum_univ_eq_sum_range]
    have h := layer_le j s a b
    simp_rw [hc]
    exact (add_le_add hw h).trans_eq (by simp [weighted, add_mul, sum_add_distrib])

/-- After each alternating stage, express the jet and weights in the next stage's orientation. -/
private def advance (state : Jet × (Fin 8 → ℚ)) (s : Enclosure) : Jet × (Fin 8 → ℚ) :=
  ((state.1.push s).swap, fun i ↦ state.2 i.rev + state.1.increment s i.rev)

private def centerStage (n : ℚ) : Enclosure :=
  ((Enclosure.rat 1).add ((Enclosure.rat (-n)).mul .parameter)).mul (.rat (1 / 2))

private def stages : List Enclosure :=
  let p := Enclosure.parameter
  [p.mul (.rat (1 / 2)), p, p, p, centerStage 3, centerStage 4]

private def certificate := stages.foldl advance (Jet.initial, fun _ ↦ 0)

private lemma certificate_models (a b : A) :
    Models a b (fiveStageStrangHalfGenerator a b suzukiP) (-(1 / 2 : ℝ) • (a + b))
      certificate.1 certificate.2 := by
  let p := Enclosure.parameter
  let half := Enclosure.rat (1 / 2)
  have h := models_initial a b |> (models_push · (p.mul half)) |> (models_push · p)
    |> (models_push · p) |> (models_push · p) |> (models_push · (centerStage 3))
    |> (models_push · (centerStage 4))
  convert h using 2 <;> try rfl
  funext i
  fin_cases i <;>
    norm_num [fiveStageStrangHalfGenerator, p, half, centerStage, Enclosure.parameter,
      Enclosure.rat, Enclosure.add, Enclosure.mul, div_eq_mul_inv, sub_eq_add_neg, mul_comm] <;> rfl

/-- Upper bounds in millionths for the integrated, grouped commutator coefficients. -/
private def millionths : Fin 8 → ℕ := ![903, 1077, 1172, 1668, 1424, 1625, 2648, 5395]

private lemma certificate_le (i : Fin 8) :
    2 * certificate.2 i / 5 ≤ (millionths i : ℚ) / 1000000 := by
  fin_cases i <;> decide +kernel

/-- At the standard parameter the integrated fourth-order grouped remainder is bounded
by the eight published commutator weights, in their original factor order. -/
theorem suzuki_groupedConjBound_four_le (a b : A) :
    let Z := fiveStageStrangHalfGenerator a b suzukiP
    2 * groupedConjBound (fun i ↦ -Z i) Z (-(1 / 2 : ℝ) • (a + b)) 4 / 5 ≤
      ∑ i, suzukiFourthOrderCommutatorBoundWeight i * ‖binaryQuinticCommutator a b i‖ := by
  dsimp only
  have hw := (certificate_models a b).2
  calc
    _ ≤ 2 * weighted certificate.2 a b / 5 := by linarith
    _ = ∑ i, ((2 * certificate.2 i / 5 : ℚ) : ℝ) * ‖binaryQuinticCommutator a b i‖ := by
      simp only [weighted, mul_sum, sum_div, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]
      exact sum_congr rfl fun i _ ↦ by ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hr : ((2 * certificate.2 i / 5 : ℚ) : ℝ) ≤ (millionths i : ℝ) / 1000000 := by
        simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
          (Rat.cast_le (K := ℝ)).mpr (certificate_le i)
      refine hr.trans ?_
      fin_cases i <;> norm_num [millionths, suzukiFourthOrderCommutatorBoundWeight]

end RealAlgebra

variable {A : Type*} [NormedRing A]

/-- The binary fourth-order Suzuki formula satisfies the eight-commutator estimate
of Childs et al., Appendix J, Proposition J.1, for every real step. -/
theorem norm_suzukiProduct_sub_exp_le_weighted_of_skewAdjoint
    [NormedAlgebra ℚ A] [CompleteSpace A] [StarRing A] [CStarRing A] [StarModule ℝ A]
    (a b : A) (ha : star a = -a) (hb : star b = -b) (h : ℝ) :
    ‖fiveStageStrangProduct a b suzukiP h - exp (h • (a + b))‖ ≤
      |h| ^ 5 * ∑ i, suzukiFourthOrderCommutatorBoundWeight i *
        ‖binaryQuinticCommutator a b i‖ := by
  let Z := fiveStageStrangHalfGenerator a b suzukiP
  let W := ∑ i, suzukiFourthOrderCommutatorBoundWeight i * ‖binaryQuinticCommutator a b i‖
  have hW : 0 ≤ W := sum_mul_norm_binaryQuinticCommutator_nonneg
    suzukiFourthOrderCommutatorBoundWeight_nonneg a b
  have hZ := norm_exp_smul_fiveStageStrangHalfGenerator_le_one a b suzukiP
    (norm_exp_smul_le_one_of_skewAdjoint ha) (norm_exp_smul_le_one_of_skewAdjoint hb)
  have hG := norm_exp_smul_le_one_of_skewAdjoint (a := a + b)
    (by simp [ha, hb, add_comm])
  have he := groupedConjCoeff_fiveStageStrang_even a b suzukiP isSuzukiCubic_suzukiP
  have h0 := he 0
  have h2 := he 1
  norm_num only [Fin.val_zero, Fin.val_one, Fin.reduceEq, Nat.reduceMul, ite_false] at h0 h2
  rw [fiveStageStrangProduct_eq_symmetricExpProduct]
  calc
    _ ≤ |∫ x in 0..h, 5 * |x| ^ 4 * W| := by
      refine norm_symmetricExpProduct_sub_exp_le_abs_integral _ _ ?_ hG h
        ((by fun_prop : Continuous (fun x : ℝ ↦ 5 * |x| ^ 4 * W)).intervalIntegrable ..) ?_
      · intro z hz t
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
        exact hZ i t
      · intro x _
        have hr := norm_halfDefect_add_sub_sum_le Z (a + b) hZ 4 (by norm_num) x
        simp only [Z, sum_range_succ, sum_range_zero, h0, h2, smul_zero,
          pow_one, add_neg_cancel, zero_smul, add_zero, show x ^ 3 + (-x) ^ 3 = 0 by ring,
          sub_zero] at hr
        have hc := suzuki_groupedConjBound_four_le a b
        change 2 * groupedConjBound _ Z _ 4 / 5 ≤ W at hc
        nlinarith only [hr, mul_le_mul_of_nonneg_left hc (pow_nonneg (abs_nonneg x) 4)]
    _ = _ := by
      change _ = |h| ^ 5 * W
      simpa only [Fin.sum_univ_one, Nat.cast_ofNat, Nat.reduceAdd,
        show (4 : ℝ) + 1 = 5 by norm_num] using abs_integral_sum_mul_abs_pow (univ : Finset (Fin 1))
        (fun _ ↦ 4) (fun _ ↦ W) (fun _ _ ↦ hW) h

end FQFP.BCH


