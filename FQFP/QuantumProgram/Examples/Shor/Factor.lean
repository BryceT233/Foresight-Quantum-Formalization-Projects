/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch5/Theorem5_2.lean: extract a factor from a nontrivial square root of one.
AxQM/NC/Ch5/Theorem5_3.lean: count successful bases for the classical reduction.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.RingTheory.ZMod.OrderFinding
public import FQFP.NumberTheory.NontrivialSqrtOne

/-! # Classical postprocessing of a correctly recovered multiplicative order -/

public section

namespace QuantumProgram.Shor

variable {N : ℕ} [NeZero N]

/-- A gcd postprocessor succeeds on at least one sign. -/
def Factors (a : (ZMod N)ˣ) (r : ℕ) : Prop :=
  let x := ((a ^ (r / 2) : (ZMod N)ˣ) : ZMod N).val
  Nat.IsNontrivialFactor (Nat.gcd (x - 1) N) N ∨ Nat.IsNontrivialFactor (Nat.gcd (x + 1) N) N

/-- A good base yields a nontrivial factor when the order was recovered correctly. -/
theorem factors_orderOf (hN : 1 < N) (a : (ZMod N)ˣ)
    (he : Even (orderOf a)) (hm : a ^ (orderOf a / 2) ≠ -1) :
    Factors a (orderOf a) := by
  let : Fact (1 < N) := ⟨hN⟩
  let u := a ^ (orderOf a / 2)
  have ho := orderOf_pos a
  have h2 : orderOf a / 2 * 2 = orderOf a := by obtain ⟨r, hr⟩ := he; lia
  have hu : u ≠ 1 := pow_ne_one_of_lt_orderOf (by lia) (by lia)
  have hs : u ^ 2 = 1 := by
    unfold u
    rw [← pow_mul, h2, pow_orderOf_eq_one]
  have hx : 1 ≤ (u : ZMod N).val :=
    Nat.pos_of_ne_zero fun hz => u.ne_zero (by rwa [← ZMod.val_eq_zero])
  apply Nat.isNontrivialFactor_gcd_sub_one_or_gcd_add_one_of_sq_modEq_one
    (NeZero.pos N) hx
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one,
      ← Units.val_pow_eq_pow_val, hs, Units.val_one]
  · rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_one]
    exact fun h => hu (Units.ext h)
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one,
      Nat.cast_zero]
    exact fun h => hm (Units.ext (eq_neg_of_add_eq_zero_left h))

open Classical in
/-- Uniform good-base bound for the gcd postprocessor, conditional on exact order finding. -/
theorem card_factors_orderOf_ge (hodd : Odd N) (hN : 1 < N) :
    (2 ^ (N.primeFactors.card - 1) - 1) * N.totient ≤
      2 ^ (N.primeFactors.card - 1) *
        (Finset.univ.filter (fun a : (ZMod N)ˣ => Factors a (orderOf a))).card := by
  refine (ZMod.orderFinding_good_units_card_ge hodd hN).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro a ha
  obtain ⟨_, he, hm⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, factors_orderOf hN a he hm⟩

end QuantumProgram.Shor
