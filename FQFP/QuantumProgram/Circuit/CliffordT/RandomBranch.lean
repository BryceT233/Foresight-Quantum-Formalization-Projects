/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Deterministic
import FQFP.CQM.Qudit.Teleportation.Basic

/-! # Exact random measurement update

For a stabilizer S anticommuting with the chosen signed observable P, the
Hermitian unitary (S + P) / √2 realizes the normalized projection on the
stabilized state. Its conjugation acts on a row by at most two products
and a sign flip, including on the destabilizers.
-/

@[expose] public section

open Qudit

namespace QuantumProgram.CliffordT.Tableau

open Exact

variable {n : ℕ}

/-- Conjugate a row by the reflection exchanging two anticommuting axes. -/
def Row.reflect (s p q : Row n) : Row n :=
  let a := q.anti s
  let r := if a = q.anti p then q else (q.mul s).mul p
  if a then r.flip else r

private theorem reflect_mul (s p q : Row n) (hs : s.operator * s.operator = 1)
    (hp : p.operator * p.operator = 1)
    (ha : p.operator * s.operator = -(s.operator * p.operator)) :
    (s.operator + p.operator) * q.operator =
      (Row.reflect s p q).operator * (s.operator + p.operator) := by
  have e : s.operator * p.operator * (s.operator + p.operator) =
      -p.operator + s.operator := by
    rw [mul_add, mul_assoc, ha, mul_neg, ← mul_assoc, hs, one_mul, mul_assoc, hp, mul_one]
  rw [add_mul, s.exchange q, p.exchange q]
  have symm (u v : Row n) : u.anti v = v.anti u := by simp [Row.anti, bne_comm]
  rw [symm s, symm p]
  have er : q.operator * s.operator * p.operator * (s.operator + p.operator) =
      q.operator * (-p.operator + s.operator) := by
    rw [← e, ← mul_assoc, ← mul_assoc]
  cases h : q.anti s <;> cases k : q.anti p <;>
    simp only [Row.reflect, h, k, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
      Row.operator_flip, Row.operator_mul, neg_mul, er] <;> simp [mul_add, add_comm]

private theorem reflection_square {H : Qudit} {S P : Operator H}
    (hs : S * S = 1) (hp : P * P = 1) (ha : P * S = -(S * P)) :
    (bellFactor • (S + P)) * (bellFactor • (S + P)) = 1 := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, bellFactor_mul_self,
    add_mul, mul_add, mul_add, hs, hp, ha, add_comm (-(S * P)) 1,
    add_add_add_comm, add_neg_cancel, add_zero,
    ← two_smul ℂ, smul_smul]
  norm_num

private theorem signed_row (a : Check n) (b : Bool) :
    (a.row b).operator = (if b then -1 else 1 : ℂ) • a.observable.val := by
  cases b
  · simp [Check.observable]
  · have he : a.row true = (a.row false).flip := by
      simp only [Check.row, Row.flip, add_assoc]
      cases a.negative <;> simp [show (2 : Fin 4) + 2 = 0 by decide]
    rw [he, Row.operator_flip, ite_eq_left rfl, neg_one_smul]
    rfl

private theorem projection_eq {H : Qudit} (ρ : Density H) (S P : Operator H)
    (hs : IsSelfAdjoint S) (hp : IsSelfAdjoint P) (h : S * ρ.op = ρ.op) :
    let A := (2 : ℂ)⁻¹ • (1 + P)
    let V := bellFactor • (S + P)
    A * ρ.op * star A = (2 : ℂ)⁻¹ • (V * ρ.op * star V) := by
  have hr := congrArg star h
  rw [star_mul, hs.star_eq, ρ.positive.isSelfAdjoint.star_eq] at hr
  have hb : star bellFactor = bellFactor := conj_bellFactor
  dsimp only
  simp only [star_smul, star_inv₀, star_ofNat, star_add, star_one, hb, hs.star_eq, hp.star_eq,
    smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, one_mul, h, mul_add, mul_one,
    mul_assoc, hr, smul_add, bellFactor_mul_self, one_div]

namespace Frame

/-- Each outcome of a pivot measurement has mass one half. The transformed
frame represents the corresponding normalized post-measurement state. -/
theorem Represents.random_branch {t : Frame n} {ρ : Density (qubitMemory n)}
    (h : t.Represents ρ) (a : Check n) (b : Bool) (i : Fin n)
    (hi : (a.row false).anti t.zs[i.val] = true) :
    ∃ σ, (t.transform (Row.reflect t.zs[i.val] (a.row b))).Represents σ ∧
      (a.instrument.branch b) ρ.op = (2 : ℂ)⁻¹ • σ.op := by
  let s := t.zs[i.val]
  let p := a.row b
  have hs : s.operator * s.operator = 1 := h.sq i
  have hp : p.operator * p.operator = 1 := a.square b
  have ha : p.operator * s.operator = -(s.operator * p.operator) := by
    have e : p.anti s = true := hi
    rw [p.exchange, e, ite_eq_left rfl]
  have ss := s.selfAdjoint_of_square hs
  have sp := p.selfAdjoint_of_square hp
  let V := bellFactor • (s.operator + p.operator)
  have hv : star V = V := by
    rw [star_smul, star_add, ss.star_eq, sp.star_eq,
      show star bellFactor = bellFactor from conj_bellFactor]
  let U : unitary (Operator (qubitMemory n)) :=
    ⟨V, by
      change star V * V = 1 ∧ V * star V = 1
      rw [hv]
      exact ⟨reflection_square hs hp ha, reflection_square hs hp ha⟩⟩
  refine ⟨ρ.evolve U, h.transform _ U ?_, ?_⟩
  · intro q
    change V * _ = _ * V
    rw [smul_mul_assoc, mul_smul_comm, reflect_mul s p q hs hp ha]
  · rw [Check.instrument, Observable.signInstrument_branch]
    change a.observable.signProjector b * ρ.op * star (a.observable.signProjector b) =
      (2 : ℂ)⁻¹ • (V * ρ.op * star V)
    rw [Observable.signProjector, ← signed_row]
    exact projection_eq ρ _ _ ss sp (h.fixed i)

end Frame

end QuantumProgram.CliffordT.Tableau
