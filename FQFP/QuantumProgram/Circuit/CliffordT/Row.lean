/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.ChannelCheck
public import FQFP.CQM.Qudit.Measurement.Involution

/-! # Signed row arithmetic for Pauli measurements

The support masks are in X-before-Z order. Each Z crossing an X on the same
site contributes two to the phase exponent modulo four.
-/

@[expose] public section

open Qudit

namespace QuantumProgram.CliffordT.Tableau

open Exact

variable {n : ℕ}

namespace Row

/-- Twice the overlap parity, in phase units. -/
def crossing (a b : BitVec n) : Fin 4 :=
  ∑ i : Fin n, if a[i.val] && b[i.val] then 2 else 0

/-- Ordered product, including the phase from moving Z past X. -/
def mul (p q : Row n) : Row n :=
  ⟨p.x ^^^ q.x, p.z ^^^ q.z, p.phase + q.phase + crossing p.z q.x⟩

/-- Flip the sign without changing either mask. -/
def flip (p : Row n) : Row n := { p with phase := p.phase + 2 }

/-- Symplectic anticommutation test. -/
def anti (p q : Row n) : Bool := crossing p.z q.x != crossing q.z p.x

/-- Each crossing contributes an even phase. -/
theorem crossing_cases (a b : BitVec n) : crossing a b = 0 ∨ crossing a b = 2 := by
  unfold crossing
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rcases ih with h | h <;> rw [h] <;> split <;> decide

private theorem parity_shift (a b : BitVec n) (x : Word n) :
    parity a (shift b x) = powI (crossing a b) * parity a x := by
  unfold parity crossing
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp [powI]
  | @insert i s hi ih =>
    have e (c d : Bool) (t : Fin 2) :
        sign c (t + bit d) = powI (if c && d then 2 else 0) * sign c t := by
      cases c <;> cases d <;> fin_cases t <;> norm_num [powI, sign, bit, Fin.add_def]
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, ih, powI_add]
    simp only [shift, e]
    ring

private theorem parity_xor (a b : BitVec n) (x : Word n) :
    parity (a ^^^ b) x = parity a x * parity b x := by
  have e (c d : Bool) (t : Fin 2) : sign (c ^^ d) t = sign c t * sign d t := by
    cases c <;> cases d <;> fin_cases t <;> simp [sign]
  simp [parity, e, Finset.prod_mul_distrib]

/-- Row multiplication realizes operator multiplication, in the same order. -/
theorem operator_mul (p q : Row n) : (p.mul q).operator = p.operator * q.operator := by
  have hs (x : Word n) : shift (p.x ^^^ q.x) x = shift p.x (shift q.x x) := by
    funext i
    simp only [shift, BitVec.getElem_xor, add_assoc,
      show ∀ a b, bit (a ^^ b) = bit b + bit a by decide]
  apply (registerBasis (ZBasis 2) n).toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, basis, map_smul, smul_smul,
    mul, hs, parity_shift, powI_add, parity_xor]
  congr 1
  ring

/-- A scalar row acts by its phase. -/
theorem scalar (k : Fin 4) : (Row.mk (n := n) 0 0 k).operator =
    powI k • (1 : Operator (qubitMemory n)) := by
  apply (registerBasis (ZBasis 2) n).toBasis.ext
  intro x
  have hs : shift (0#n) x = x := by funext i; simp [shift, bit]
  simp [basis, parity, sign, hs]

/-- Adding a half-turn negates the represented operator. -/
theorem operator_flip (p : Row n) : p.flip.operator = -p.operator := by
  apply (registerBasis (ZBasis 2) n).toBasis.ext
  intro x
  simp [basis, flip, powI_add, show powI 2 = -1 by norm_num [powI]]

/-- The executable test supplies the sign in the operator exchange law. -/
theorem exchange (p q : Row n) :
    p.operator * q.operator =
      if p.anti q then -(q.operator * p.operator) else q.operator * p.operator := by
  rw [← operator_mul, ← operator_mul]
  split
  · rw [← operator_flip]
    congr 1
    simp only [mul, flip, BitVec.xor_comm q.x, BitVec.xor_comm q.z, add_comm q.phase p.phase]
    rename_i h
    unfold anti at h
    rcases crossing_cases p.z q.x with e | e <;>
      rcases crossing_cases q.z p.x with f | f <;>
      simp [e, f, add_assoc, show (2 : Fin 4) + 2 = 0 by decide] at *
  · rename_i h
    have e : crossing p.z q.x = crossing q.z p.x := by simpa [anti] using h
    simp [mul, e, BitVec.xor_comm q.x, BitVec.xor_comm q.z, add_comm q.phase p.phase]

/-- A commuting pair is detected even on the empty register. -/
theorem anti_false_iff (p q : Row n) : p.anti q = false ↔ Commute p.operator q.operator := by
  constructor
  · intro h
    exact (p.exchange q).trans (ite_eq_right (by simp [h]))
  · intro h
    have e := congrArg phase (operator_injective
      ((p.operator_mul q).trans (h.eq.trans (q.operator_mul p).symm)))
    simpa [anti, mul, add_comm q.phase p.phase] using e

/-- A signed row squaring to the identity is Hermitian. -/
theorem selfAdjoint_of_square (p : Row n) (h : p.operator * p.operator = 1) :
    IsSelfAdjoint p.operator := by
  have he : star p.operator * p.operator = 1 := by
    apply (registerBasis (ZBasis 2) n).toBasis.ext
    intro x
    apply InnerProductSpace.ext_inner_left_basis (registerBasis (ZBasis 2) n).toBasis
    intro y
    have hi : Function.Injective (shift p.x) := by
      intro a b hab
      exact funext fun i => add_right_cancel (congrFun hab i)
    have hn (a : Word n) : ‖powI p.phase * parity p.z a‖ = 1 := by
      have hh (c : Bool) (t : Fin 2) : ‖sign c t‖ = 1 := by unfold sign; split <;> simp
      simp [powI, parity, norm_prod, hh]
    simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, one_apply_eq_self,
      LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right, basis, inner_smul_left,
      inner_smul_right, OrthonormalBasis.inner_eq_ite, hi.eq_iff]
    by_cases hxy : y = x
    · subst y
      simp only [ite_true, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
      norm_num
    · simp [hxy]
  change star p.operator = p.operator
  calc
    _ = star p.operator * (p.operator * p.operator) := by rw [h, mul_one]
    _ = p.operator := by rw [← mul_assoc, he, one_mul]

end Row

end QuantumProgram.CliffordT.Tableau
