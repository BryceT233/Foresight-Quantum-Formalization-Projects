/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.PauliString.Normalizer

/-!
# Aligning Pauli images while preserving earlier generators

For Nielsen and Chuang, Theorem 10.6. An anticommuting pair is aligned by
a quarter turn or its inverse. For a commuting pair, first turn one word into
an anticommuting intermediate. All axes commute with the protected operators.
-/

public section

open Qudit Qudit.PauliString Complex

namespace QuantumProgram.PauliString

local notation "Op" n => Operator (RegisterSpace n)
local notation "act" => Unitary.conjStarAlgAut ℂ _

variable {n : ℕ} {U V : unitary (Op n)} {A B : Op n}

variable {S : Set (Op n)}

private lemma axis_commute {p : Fin n → Fin 4} {c : ℂ} (hc : c ≠ 0)
    (h : Commute (c • toOperator p) A) : Commute (toOperator p) A := by
  have he := h.eq
  rw [smul_mul_assoc, mul_smul_comm] at he
  exact smul_right_injective _ hc he

private lemma axis_anti {p : Fin n → Fin 4} {c : ℂ} (hc : c ≠ 0)
    (h : (c • toOperator p) * A = -(A * (c • toOperator p))) :
    toOperator p * A = -(A * toOperator p) := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_neg] at h
  exact smul_right_injective _ hc h

private lemma turn_twice (p : Fin n → Fin 4) (h : toOperator p * A = -(A * toOperator p)) :
    act (turn p) (act (turn p) A) = -A := by
  rw [turn_move p h, map_smul, map_mul, turn_fix p (Commute.refl _), turn_move p h,
    mul_smul_comm, ← mul_assoc, toOperator_mul_self, one_mul, smul_smul, neg_mul_neg, I_mul_I,
    neg_one_smul]

private lemma align_anti (ha : IsPauliMultiple A) (hb : IsPauliMultiple B)
    (ha2 : A * A = 1) (hb2 : B * B = 1) (hab : A * B = -(B * A))
    (hs : ∀ X ∈ S, Commute (B * A) X) :
    ∃ U : unitary (Op n), IsPauliNormalizer U ∧ HasCliffordCircuit U.val (54 * n) ∧
      act U A = B ∧ ∀ X ∈ S, act U X = X := by
  obtain ⟨p, c, hc, he⟩ := hb.mul ha
  have hp : toOperator p * A = -(A * toOperator p) := by
    apply axis_anti hc
    rw [← he, ← mul_assoc A, hab, neg_mul, neg_neg]
  have hfix (X) (hx : X ∈ S) : act (turn p) X = X :=
    turn_fix _ (axis_commute hc (he ▸ hs X hx))
  have hsquare : act (turn p) A * act (turn p) A = 1 := by rw [← map_mul, ha2, map_one]
  have him : act (turn p) A = (-I * c⁻¹) • B := by
    have e : toOperator p * A = c⁻¹ • B := by
      rw [eq_inv_smul_iff₀ hc, ← smul_mul_assoc, ← he, mul_assoc, ha2, mul_one]
    rw [turn_move p hp, e, smul_smul]
  have hcost : HasCliffordCircuit (turn p).val (18 * n) := quarterTurn_cost p
  have hn := isPauliNormalizer_turn p
  rcases eq_or_neg_of_smul hsquare hb2 him with h | h
  · exact ⟨turn p, hn, hcost.mono (by lia), h, hfix⟩
  · refine ⟨turn p * (turn p * turn p), hn.mul (hn.mul hn),
      (hcost.mul (hcost.mul hcost)).mono (by lia), ?_, fun X hx => ?_⟩
    · rw [Unitary.conjStarAlgAut_mul_apply, Unitary.conjStarAlgAut_mul_apply, turn_twice p hp,
        map_neg, h, neg_neg]
    · rw [Unitary.conjStarAlgAut_mul_apply, Unitary.conjStarAlgAut_mul_apply,
        hfix X hx, hfix X hx, hfix X hx]

/-- If each of two words has an anticommuting partner in a common centralizer,
one word in that centralizer anticommutes with both. -/
private lemma common_axis (ha : IsPauliMultiple A) (hb : IsPauliMultiple B)
    {C D : Op n} (hc : IsPauliMultiple C) (hd : IsPauliMultiple D)
    (hca : C * A = -(A * C)) (hdb : D * B = -(B * D))
    (hcs : ∀ X ∈ S, Commute C X) (hds : ∀ X ∈ S, Commute D X) :
    ∃ W : Op n, IsPauliMultiple W ∧ W * A = -(A * W) ∧ W * B = -(B * W) ∧
      ∀ X ∈ S, Commute W X := by
  rcases hc.commute_or_anticommute hb with hcb | hcb
  · rcases hd.commute_or_anticommute ha with hda | hda
    · refine ⟨C * D, hc.mul hd, ?_, ?_, fun X hx => (hcs X hx).mul_left (hds X hx)⟩
      · rw [mul_assoc, hda.eq, ← mul_assoc, hca, neg_mul, mul_assoc]
      · rw [mul_assoc, hdb, mul_neg, ← mul_assoc, hcb.eq, mul_assoc]
    · exact ⟨D, hd, hda, hdb, hds⟩
  · exact ⟨C, hc, hca, hcb, hcs⟩

/-- Turn A into B while all protected words stay fixed. The supplied partners
are the images of one dual generator under the two actions being compared. -/
theorem exists_align (ha : IsPauliMultiple A) (hb : IsPauliMultiple B)
    (ha2 : A * A = 1) (hb2 : B * B = 1) (hs : ∀ X ∈ S, Commute (B * A) X)
    {C D : Op n} (hc : IsPauliMultiple C) (hd : IsPauliMultiple D)
    (hca : C * A = -(A * C)) (hdb : D * B = -(B * D))
    (hcs : ∀ X ∈ S, Commute C X) (hds : ∀ X ∈ S, Commute D X) :
    ∃ U : unitary (Op n), IsPauliNormalizer U ∧ HasCliffordCircuit U.val (72 * n) ∧
      act U A = B ∧ ∀ X ∈ S, act U X = X := by
  rcases ha.commute_or_anticommute hb with hab | hab
  · obtain ⟨W, hw, hwa, hwb, hws⟩ := common_axis ha hb hc hd hca hdb hcs hds
    obtain ⟨p, c, hne, rfl⟩ := hw
    have hp := axis_anti hne hwa
    have hq := axis_anti hne hwb
    have hfix (X) (hx : X ∈ S) := axis_commute hne (hws X hx)
    have hanti : act (turn p) A * B = -(B * act (turn p) A) := by
      rw [turn_move p hp, smul_mul_assoc, mul_smul_comm, mul_assoc, hab.eq, ← mul_assoc,
        hq, neg_mul, mul_assoc, smul_neg]
    have hkeep (X) (hx : X ∈ S) : Commute (B * act (turn p) A) X := by
      rw [turn_move p hp, mul_smul_comm, ← mul_assoc, ← neg_eq_iff_eq_neg.mpr hq,
        neg_mul, mul_assoc]
      exact (((hfix X hx).mul_left (hs X hx)).neg_left).smul_left _
    have hn := isPauliNormalizer_turn p
    obtain ⟨U, hu, cost, he, hf⟩ := align_anti (hn.map ha) hb
      (by rw [← map_mul, ha2, map_one]) hb2 hanti hkeep
    refine ⟨U * turn p, hu.mul hn, (cost.mul (quarterTurn_cost p)).mono (by lia),
      ?_, fun X hx => ?_⟩
    · rw [Unitary.conjStarAlgAut_mul_apply, he]
    · rw [Unitary.conjStarAlgAut_mul_apply, turn_fix p (hfix X hx), hf X hx]
  · obtain ⟨U, hu, cost, he⟩ := align_anti ha hb ha2 hb2 hab hs
    exact ⟨U, hu, cost.mono (by lia), he⟩

end QuantumProgram.PauliString
