/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/PauliNormalizer.lean: IsPauliNormalizer and
IsPauliNormalizer.exists_sign_conj_pauliString become IsPauliNormalizer and
IsPauliNormalizer.exists_sign. We work on register operators and allow a nonzero
scalar in the test. Involutivity forces it to be a sign.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.PauliString.QuarterTurn
public import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! # The Pauli normalizer and the action of quarter turns -/

@[expose] public noncomputable section

open Qudit Qudit.PauliString Complex

namespace QuantumProgram.PauliString

local notation "Op" n => Operator (RegisterSpace n)
local notation "act" => Unitary.conjStarAlgAut ℂ _

variable {n : ℕ} {U V : unitary (Op n)} {A B : Op n}

/-- An operator proportional to a Pauli word by a nonzero complex factor. -/
def IsPauliMultiple (A : Op n) : Prop :=
  ∃ (p : Fin n → Fin 4) (c : ℂ), c ≠ 0 ∧ A = c • toOperator p

/-- A unitary lies in the Pauli normalizer when its conjugation preserves Pauli
words up to scalar. For Hermitian words the only possible scalars are ±1. -/
def IsPauliNormalizer (U : unitary (Op n)) : Prop :=
  ∀ p : Fin n → Fin 4, IsPauliMultiple (act U (toOperator p))

/-- The identity scalar witnesses membership for every word. -/
theorem isPauliMultiple_toOperator (p : Fin n → Fin 4) : IsPauliMultiple (toOperator p) :=
  ⟨p, 1, one_ne_zero, (one_smul _ _).symm⟩

/-- Nonzero scalar multiplication preserves the Pauli label. -/
theorem IsPauliMultiple.smul (ha : IsPauliMultiple A) {c : ℂ} (hc : c ≠ 0) :
    IsPauliMultiple (c • A) := by
  obtain ⟨p, a, h, rfl⟩ := ha
  exact ⟨p, _, mul_ne_zero hc h, smul_smul ..⟩

/-- Product of two phased Pauli words. -/
theorem IsPauliMultiple.mul (ha : IsPauliMultiple A) (hb : IsPauliMultiple B) :
    IsPauliMultiple (A * B) := by
  obtain ⟨p, a, h, rfl⟩ := ha
  obtain ⟨q, b, k, rfl⟩ := hb
  refine ⟨mulIndex p q, _, mul_ne_zero (mul_ne_zero h k) (productPhase_ne_zero p q), ?_⟩
  rw [smul_mul_assoc, mul_smul_comm, toOperator_mul, smul_smul, smul_smul]
  rfl

/-- Scalar phases do not affect the dichotomy between commuting and anticommuting. -/
theorem IsPauliMultiple.commute_or_anticommute (ha : IsPauliMultiple A)
    (hb : IsPauliMultiple B) : Commute A B ∨ A * B = -(B * A) := by
  obtain ⟨p, a, _, rfl⟩ := ha
  obtain ⟨q, b, _, rfl⟩ := hb
  have he := exchange p q
  rw [checkSign] at he
  split at he
  · rw [one_smul] at he
    exact .inl (((show Commute _ _ from he).smul_left a).smul_right b)
  · rw [neg_one_smul] at he
    right
    rw [smul_mul_assoc, mul_smul_comm, he, smul_neg, smul_neg, smul_mul_assoc,
      mul_smul_comm, smul_comm a b]

/-- A normalizer maps phased words to phased words. -/
theorem IsPauliNormalizer.map (h : IsPauliNormalizer U) (ha : IsPauliMultiple A) :
    IsPauliMultiple (act U A) := by
  obtain ⟨p, a, hn, rfl⟩ := ha
  rw [map_smul]
  exact (h p).smul hn

/-- Normalizers are closed under composition. -/
theorem IsPauliNormalizer.mul (hu : IsPauliNormalizer U) (hv : IsPauliNormalizer V) :
    IsPauliNormalizer (U * V) := by
  intro p
  rw [Unitary.conjStarAlgAut_mul_apply]
  exact hu.map (hv p)

/-- Proportional involutions differ by a sign. -/
theorem eq_or_neg_of_smul {c : ℂ} (ha : A * A = 1) (hb : B * B = 1) (he : A = c • B) :
    A = B ∨ A = -B := by
  have hn : (1 : Op n) ≠ 0 := toOperator_zero (n := n) ▸ toOperator_ne_zero 0
  rw [he, smul_mul_assoc, mul_smul_comm, smul_smul, hb] at ha
  have hc : c ^ 2 = 1 := smul_left_injective ℂ hn (by
    change (c ^ 2) • (1 : Op n) = (1 : ℂ) • (1 : Op n)
    rw [sq, ha, one_smul])
  rcases sq_eq_one_iff.mp hc with rfl | rfl <;> simp [he]

/-- Conjugating a Hermitian Pauli word gives an exact signed Pauli word. -/
theorem IsPauliNormalizer.exists_sign (hu : IsPauliNormalizer U) (p : Fin n → Fin 4) :
    ∃ q b, act U (toOperator p) = signedCheck q b := by
  obtain ⟨q, c, _, he⟩ := hu p
  have h := congrArg (act U) (toOperator_mul_self p)
  rw [map_mul, map_one] at h
  rcases eq_or_neg_of_smul h (toOperator_mul_self q) he with hq | hq
  · exact ⟨q, false, by simpa [signedCheck] using hq⟩
  · exact ⟨q, true, by simpa [signedCheck] using hq⟩

/-- The unitary operator implementing a Pauli quarter turn. -/
abbrev turn (p : Fin n → Fin 4) := (quarterTurn p).unitaryOperator

private lemma act_eq_of_semiconj (h : SemiconjBy U.val A B) : act U A = B := by
  rw [Unitary.conjStarAlgAut_apply, h.eq, mul_assoc, Unitary.mul_star_self_of_mem U.prop, mul_one]

/-- A quarter turn fixes its commutant pointwise. -/
theorem turn_fix (p : Fin n → Fin 4) (h : Commute (toOperator p) A) :
    act (turn p) A = A := act_eq_of_semiconj (quarterTurn_commute p A h)

/-- Conjugation rule for the anticommuting case. -/
theorem turn_move (p : Fin n → Fin 4) (h : toOperator p * A = -(A * toOperator p)) :
    act (turn p) A = (-I) • (toOperator p * A) :=
  act_eq_of_semiconj (quarterTurn_anticommute p A h)

/-- All Pauli quarter turns normalize the Pauli group. -/
theorem isPauliNormalizer_turn (p : Fin n → Fin 4) : IsPauliNormalizer (turn p) := by
  intro q
  have hp := isPauliMultiple_toOperator p
  have hq := isPauliMultiple_toOperator q
  rcases hp.commute_or_anticommute hq with h | h
  · rw [turn_fix p h]; exact hq
  · rw [turn_move p h]; exact (hp.mul hq).smul (neg_ne_zero.mpr I_ne_zero)

end QuantumProgram.PauliString
