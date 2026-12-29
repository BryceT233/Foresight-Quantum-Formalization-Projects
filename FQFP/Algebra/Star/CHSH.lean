/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Algebra/Star/CHSH.lean
  CHSH_sq and IsCHSHTuple.sq_chsh are combined in IsCHSHTuple.sq_chsh.
  We use Mathlib's tuple directly and commute the two sums as blocks.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import Mathlib.Algebra.Star.CHSH
public import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # Squaring a CHSH expression

Nielsen and Chuang, Problem 2.3, equation (2.233). The two operators on
each side need not commute with one another.
-/

public section

/-- The noncommutative correction to the classical CHSH square. -/
theorem IsCHSHTuple.sq_chsh {R : Type*} [Ring R] [StarMul R] {a b c d : R}
    (h : IsCHSHTuple a b c d) :
    (a * c + a * d + b * c - b * d) ^ 2 = 4 - ⁅a, b⁆ * ⁅c, d⁆ := by
  have ha : a * a = 1 := by rw [← sq, h.A₀_inv]
  have hb : b * b = 1 := by rw [← sq, h.A₁_inv]
  have hc : c * c = 1 := by rw [← sq, h.B₀_inv]
  have hd : d * d = 1 := by rw [← sq, h.B₁_inv]
  have ap := (Commute.add_right h.A₀B₀_commutes h.A₀B₁_commutes).symm
  have bp := (Commute.add_right h.A₁B₀_commutes h.A₁B₁_commutes).symm
  have am := (Commute.sub_right h.A₀B₀_commutes h.A₀B₁_commutes).symm
  have bm := (Commute.sub_right h.A₁B₀_commutes h.A₁B₁_commutes).symm
  rw [← mul_add, add_sub_assoc, ← mul_sub, sq, add_mul,
    mul_add (a * (c + d)), mul_add (b * (c - d)),
    ap.mul_mul_mul_comm a (c + d), bp.mul_mul_mul_comm a (c - d),
    am.mul_mul_mul_comm b (c + d), bm.mul_mul_mul_comm b (c - d), ha, hb, one_mul, one_mul]
  simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, hc, hd, mul_one]
  rw [show (4 : R) = 4 • (1 : R) by norm_num]
  abel
