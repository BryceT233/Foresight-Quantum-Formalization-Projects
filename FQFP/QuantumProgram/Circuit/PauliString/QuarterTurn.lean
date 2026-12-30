/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.PauliString.Decomposition
public import FQFP.QuantumProgram.Circuit.CliffordT.StraightLine
public import FQFP.QuantumProgram.Circuit.PauliString.StabilizerGenerators
import FQFP.CQM.Qudit.State.Spectral.EnergyProjection

/-!
# Clifford implementation of Pauli quarter turns

For Nielsen and Chuang, Theorem 10.6. Specialize the parity circuit to a quarter
turn. Discard its scalar phase and replace each inverse S by three forward S gates.
-/

@[expose] public noncomputable section

open Qudit Qudit.PauliString QuantumProgram.Parametric

namespace QuantumProgram.PauliString

variable {n : ℕ}

/-- The gate alphabet in the Clifford synthesis theorem. -/
def IsHSCNOT (u : CliffordT.Instruction n) : Prop :=
  u.isGate .h ∨ u.isGate .s ∨ u.isGate .cnot

/-- A native circuit of bounded length representing the operator up to unit phase. -/
def HasCliffordCircuit (A : Operator (RegisterSpace n)) (k : ℕ) : Prop :=
  ∃ gs : List (CliffordT.Instruction n), (∀ u ∈ gs, IsHSCNOT u) ∧ gs.length ≤ k ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧ A = c • CliffordT.denote gs

namespace HasCliffordCircuit

variable {A B : Operator (RegisterSpace n)} {k l : ℕ}

/-- A larger budget preserves realizability. -/
theorem mono (h : HasCliffordCircuit A k) (hle : k ≤ l) : HasCliffordCircuit A l := by
  obtain ⟨gs, hg, hk, hs⟩ := h
  exact ⟨gs, hg, hk.trans hle, hs⟩

/-- Placing the right factor first adds the two gate budgets. -/
theorem mul (ha : HasCliffordCircuit A k) (hb : HasCliffordCircuit B l) :
    HasCliffordCircuit (A * B) (k + l) := by
  obtain ⟨xs, hx, hk, a, ha, rfl⟩ := ha
  obtain ⟨ys, hy, hl, b, hb, rfl⟩ := hb
  refine ⟨ys ++ xs, fun u hu => (List.mem_append.mp hu).elim (hy u) (hx u),
    by rw [List.length_append]; lia, a * b, by rw [norm_mul, ha, hb, one_mul], ?_⟩
  rw [CliffordT.denote_append, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The empty circuit realizes the identity on any register. -/
theorem one : HasCliffordCircuit (1 : Operator (RegisterSpace n)) 0 :=
  ⟨[], by simp, le_rfl, 1, norm_one, by rw [one_smul, CliffordT.denote_nil]⟩

private lemma gate (u : CliffordT.Instruction n) (hu : IsHSCNOT u) :
    HasCliffordCircuit u.program.toOperator 1 :=
  ⟨[u], by simpa using hu, le_rfl, 1, norm_one, by
    rw [one_smul, CliffordT.denote_cons, CliffordT.denote_nil, one_mul]⟩

private lemma hgate (r : Fin 1 ↪ Fin n) :
    HasCliffordCircuit (Instruction.h r).program.toOperator 1 :=
  gate ⟨.h, r⟩ (.inl rfl)

private lemma cgate (r : Fin 2 ↪ Fin n) :
    HasCliffordCircuit (Instruction.cnot r).program.toOperator 1 :=
  gate ⟨.cnot, r⟩ (.inr (.inr rfl))

private lemma sgate (r : Fin 1 ↪ Fin n) :
    HasCliffordCircuit (Instruction.phaseGate .halfPi r).program.toOperator 1 :=
  gate ⟨.s, r⟩ (.inr (.inl rfl))

private lemma inverse_s (r : Fin 1 ↪ Fin n) :
    HasCliffordCircuit (Instruction.phaseGate .negHalfPi r).program.toOperator 3 := by
  let F := StraightLine.singleSiteLift (fun _ => Qubit) r
  change HasCliffordCircuit (F (Qubit.phaseShift (-Real.pi / 2))) 3
  have he : Qubit.phaseShift (-Real.pi / 2) = Qubit.S * Qubit.S * Qubit.S := by
    have h : Qubit.S * Qubit.phaseShift (-Real.pi / 2) = 1 := by
      rw [Qubit.S, Qubit.phaseShift_mul, neg_div, add_neg_cancel, Qubit.phaseShift_zero]
    calc
      _ = Qubit.S * Qubit.S * (Qubit.S * Qubit.S) * Qubit.phaseShift (-Real.pi / 2) := by
        rw [Qubit.S_mul_self, Qubit.pauliZ_mul_self, one_mul]
      _ = _ := by rw [mul_assoc, mul_assoc Qubit.S Qubit.S (Qubit.phaseShift _), h, mul_one]
  rw [he, map_mul, map_mul]
  exact ((sgate r).mul (sgate r)).mul (sgate r)

private lemma scalar (a : ℝ) :
    HasCliffordCircuit (Instruction.globalPhase (n := n) a).program.toOperator 0 :=
  ⟨[], by simp, le_rfl, Complex.exp (a * Complex.I), by simp [Complex.norm_exp], by
    rw [toOperator_globalPhase, CliffordT.denote_nil]⟩

private lemma axis (i : Fin n) (m : Fin 4) (xs : List (Instruction n))
    (h : HasCliffordCircuit (denote xs) (3 * xs.length)) :
    HasCliffordCircuit (denote (changeAxis i m xs)) (3 * (changeAxis i m xs).length) := by
  have hh := hgate (wire i)
  unfold changeAxis
  split_ifs
  · simp only [denote, StraightLine.denote_cons, StraightLine.denote_append,
      List.length_cons, List.length_append, List.length_nil]
    exact (((hh.mul h).mul hh).mono (by lia))
  · simp only [denote, StraightLine.denote_cons, StraightLine.denote_append,
      List.length_cons, List.length_append, List.length_nil]
    exact (((sgate _).mul ((hh.mul h).mul hh)).mul (inverse_s _)).mono (by lia)
  · exact h

private lemma parity (p : Fin n → Fin 4) (t : Fin n) (l : List (Fin n)) :
    HasCliffordCircuit (denote (parityCircuit p t (Real.pi / 4) l))
      (3 * (parityCircuit p t (Real.pi / 4) l).length) := by
  induction l with
  | nil =>
    rw [parityCircuit, rotationZ, show 2 * (Real.pi / 4) = Real.pi / 2 by ring]
    rw [denote, StraightLine.denote_pair]
    exact ((sgate _).mul (scalar _)).mono (by simp)
  | cons i l ih =>
    rw [parityCircuit]
    split
    · apply axis
      rw [denote, StraightLine.denote_cons, StraightLine.denote_append,
        StraightLine.denote_singleton, List.length_cons, List.length_append, List.length_singleton]
      exact (((cgate _).mul ih).mul (cgate _)).mono (by lia)
    · exact ih

end HasCliffordCircuit

/-- A Bloch quarter turn about a Pauli word. -/
def quarterTurn (p : Fin n → Fin 4) := rotation p (Real.pi / 4)

/-- Each Pauli quarter turn costs at most 18 gates per wire, up to a global phase. -/
theorem quarterTurn_cost (p : Fin n → Fin 4) :
    HasCliffordCircuit (quarterTurn p).toOperator (18 * n) := by
  rw [quarterTurn, ← denote_compile_rotation]
  by_cases h : weight p = 0
  · have he := (length_active p).trans h
    rw [compile, List.eq_nil_of_length_eq_zero he]
    exact (HasCliffordCircuit.scalar _).mono (Nat.zero_le _)
  have hc : HasCliffordCircuit (denote (compile p (Real.pi / 4)))
      (3 * (compile p (Real.pi / 4)).length) := by
    unfold compile
    cases active p with
    | nil => exact (HasCliffordCircuit.scalar _).mono (Nat.zero_le _)
    | cons t l => exact HasCliffordCircuit.axis _ _ _ (HasCliffordCircuit.parity p t l)
  apply hc.mono
  rw [(compile_cost ..).2.2]
  have := singleCost_le p
  have := weight_le p
  lia

open NormedSpace Complex

private lemma halfTurn (p : Fin n → Fin 4) :
    (quarterTurn p).toOperator * (quarterTurn p).toOperator = (-I) • toOperator p := by
  let : NormedAlgebra ℚ (Operator (RegisterSpace n)) := .restrictScalars ℚ ℂ _
  rw [quarterTurn, ← denote_compile_rotation, denote_compile,
    ← exp_add_of_commute (Commute.refl _), ← add_smul]
  let a := (Real.pi : ℂ) / 2 * I
  rw [show -I * ((Real.pi / 4 : ℝ) : ℂ) + -I * ((Real.pi / 4 : ℝ) : ℂ) = -a by
    unfold a; push_cast; ring]
  let P := toOperator p
  apply LinearMap.ext
  intro v
  have hp : P (P v) = v := LinearMap.congr_fun (toOperator_mul_self p) v
  have h₁ : P (v + P v) = v + P v := by rw [map_add, hp, add_comm]
  have h₂ : P (v - P v) = -(v - P v) := by rw [map_sub, hp, neg_sub]
  have ep : Complex.exp a = I := Complex.exp_pi_div_two_mul_I
  have en : Complex.exp (-a) = -I := by rw [Complex.exp_neg, ep, Complex.inv_I]
  have e₁ := Operator.exp_apply_of_eigenvector
    (T := -a • P) (v := v + P v) (z := -a) (by rw [LinearMap.smul_apply, h₁])
  have e₂ := Operator.exp_apply_of_eigenvector
    (T := -a • P) (v := v - P v) (z := a) (by rw [LinearMap.smul_apply, h₂, smul_neg, neg_smul,
      neg_neg])
  rw [en] at e₁
  rw [ep] at e₂
  apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
  change (2 : ℂ) • exp (-a • P) v = (2 : ℂ) • (-I) • P v
  rw [← map_smul, two_smul ℂ v, show v + v = v + P v + (v - P v) by abel,
    map_add, e₁, e₂]
  module

/-- A quarter turn fixes any commuting observable. -/
theorem quarterTurn_commute (p : Fin n → Fin 4) (X : Operator (RegisterSpace n))
    (h : Commute (toOperator p) X) : Commute (quarterTurn p).toOperator X := by
  rw [quarterTurn, ← denote_compile_rotation, denote_compile]
  exact (h.smul_left _).exp_left

/-- A quarter turn sends an anticommuting word X to −i P X. -/
theorem quarterTurn_anticommute (p : Fin n → Fin 4) (X : Operator (RegisterSpace n))
    (h : toOperator p * X = -(X * toOperator p)) :
    SemiconjBy (quarterTurn p).toOperator X ((-I) • (toOperator p * X)) := by
  let : NormedAlgebra ℚ (Operator (RegisterSpace n)) := .restrictScalars ℚ ℂ _
  let A := (-I * ((Real.pi / 4 : ℝ) : ℂ)) • toOperator p
  have ha : SemiconjBy X A (-A) := by
    rw [SemiconjBy, neg_mul, show A = _ • toOperator p from rfl, smul_mul_assoc, h,
      smul_neg, neg_neg, mul_smul_comm]
  have he : (quarterTurn p).toOperator * (X * (quarterTurn p).toOperator) = X := by
    rw [quarterTurn, ← denote_compile_rotation, denote_compile]
    change exp A * (X * exp A) = X
    rw [ha.exp_right.eq, ← mul_assoc, ← exp_add_of_commute (Commute.refl A).neg_right,
      add_neg_cancel, NormedSpace.exp_zero, one_mul]
  rw [SemiconjBy, ← smul_mul_assoc, ← halfTurn, mul_assoc, mul_assoc, he]

end QuantumProgram.PauliString
