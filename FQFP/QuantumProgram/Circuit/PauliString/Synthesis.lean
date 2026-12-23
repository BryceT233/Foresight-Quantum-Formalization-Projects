/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch4/Problem4_3.lean, Evolution.exists_pauliString_trotter_circuit_gateCount.
AxQM/Postulates/API/PauliTrotterExplicit.lean, exists_pauliTrotterStep_pow_op_sub_le_explicit.
Here exists_unitary_synthesis uses TauCeti's principal argument, the actual commutator
step count and a wire schedule for FQFP's emitted parametric instructions.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.Generator
public import FQFP.CQM.Qudit.Error.Readout
public import FQFP.QuantumProgram.Circuit.PauliString.CoefficientBound
public import FQFP.QuantumProgram.Circuit.PauliString.Simulation
public import FQFP.QuantumProgram.Circuit.StraightLine.Depth
import FQFP.Analysis.Normed.Algebra.Commutator

/-! # Synthesis of arbitrary register unitaries

Nielsen and Chuang, Problem 4.3(6). A single real Pauli expansion works at every
positive tolerance. The gate set has arbitrary phase rotations. A zero-wire scalar
contributes to list length but consumes no physical layer.
-/

public section

open Qudit Qudit.PauliString TrotterError

namespace QuantumProgram

attribute [local instance] LieRing.ofAssociativeRing

/-- Bound the error constant by the squared sum of term norms times the squared time. -/
theorem trotterErrorConstant_le_sq {H : Qudit} {m : ℕ}
    (h : Fin m → selfAdjoint (Operator H)) (t : ℝ) :
    trotterErrorConstant h t ≤ t ^ 2 * (∑ i, ‖(h i).val‖) ^ 2 := by
  let L := ∑ i, ‖(h i).val‖
  have hL (i : Fin m) : ‖upperSum (fun j => (h j).val) i‖ ≤ L :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))
  calc
    _ ≤ t ^ 2 / 2 * ∑ i, 2 * L * ‖(h i).val‖ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      exact (norm_commutator_le _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL i) zero_le_two) (norm_nonneg _))
    _ = _ := by rw [← Finset.mul_sum]; unfold L; ring

namespace PauliString

open Parametric

variable {n : ℕ}

/-- The commutator-selected count never exceeds the dimension-only worst-case budget
for a generator of norm at most π. -/
theorem trotterSteps_le_of_norm_le_pi (a : (Fin n → Fin 4) → ℝ)
    (A : Operator (RegisterSpace n)) (ha : ∑ i, (terms a i).val = A)
    (hA : ‖A‖ ≤ Real.pi) {ε : ℝ} (hε : 0 < ε) :
    trotterSteps (terms a) 1 ε ≤ ⌈(2 ^ n * Real.pi) ^ 2 / ε⌉₊ := by
  have hs : ∑ i, ‖(terms a i).val‖ ≤ 2 ^ n * Real.pi := by
    refine le_trans ?_ ((sum_abs_coeff_le a A ha).trans
      (mul_le_mul_of_nonneg_left hA (by positivity)))
    rw [← (words n).sum_comp (fun g => |a g|)]
    refine Finset.sum_le_sum fun i _ => ?_
    change ‖(a (words n i) : ℂ) • toOperator (words n i)‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_toOperator_le_one _)
  rw [trotterSteps, max_le_iff]
  refine ⟨Nat.ceil_pos.mpr (by positivity), Nat.ceil_mono (div_le_div_of_nonneg_right ?_ hε.le)⟩
  refine (trotterErrorConstant_le_sq _ _).trans ?_
  rw [one_pow, one_mul]
  exact pow_le_pow_left₀ (by positivity) hs _

/-- Scalar phases use no wires. Every other instruction uses one layer at most. -/
theorem depth_le_cnot_add_single (xs : List (Instruction n)) :
    StraightLine.depth Instruction.operands xs ≤ cnotCount xs + xs.countP isSingle := by
  let select := fun g : Instruction n => g.isCnot || isSingle g
  have hs : ∀ g, select g = false → StraightLine.gateSupport Instruction.operands g = ∅ := by
    intro g hg
    cases g with
    | scalarGate _ =>
      rw [StraightLine.gateSupport, Finset.map_eq_empty]
      exact Finset.eq_empty_of_forall_notMem fun i => Fin.elim0 i
    | h _ | cnot _ | phaseGate _ _ => exact Bool.noConfusion (show true = false from hg)
  refine (StraightLine.depth_le_countP _ select hs xs).trans_eq ?_
  unfold cnotCount
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    cases g <;> simp [List.countP_cons, select, Instruction.isCnot, isSingle] at ih ⊢ <;> lia

/-- For a supplied Pauli sum, the commutator-based step count gives the requested
operator error. The same instruction list has exact support-dependent gate counts
and a depth bound excluding zero-wire scalar phases. -/
theorem trotterGates_precision_and_cost {m : ℕ} (g : Fin m → Fin n → Fin 4)
    (c : Fin m → ℝ) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let h := fun i => term (g i) (c i)
    let r := trotterSteps h t ε
    let xs := trotterGates g c t r
    let nc := r * ∑ i, 2 * (weight (g i) - 1)
    let ns := r * ∑ i, singleCost (g i)
    denote xs = (trotterProgram h t r).toOperator ∧
      ‖denote xs - NormedSpace.exp ((-Complex.I * (t : ℂ)) • ∑ i, (h i).val)‖ ≤ ε ∧
      cnotCount xs = nc ∧ xs.countP isSingle = ns ∧ xs.length = nc + ns + r * m ∧
      StraightLine.depth Instruction.operands xs ≤ nc + ns := by
  intro h r xs nc ns
  obtain ⟨hc, hs, hl⟩ := trotterGates_cost g c t r
  refine ⟨denote_trotterGates g c t r, trotterGates_error_le g c t hε, hc, hs, ?_, ?_⟩
  · rwa [hc, hs] at hl
  · exact (depth_le_cnot_add_single xs).trans_eq (congrArg₂ (· + ·) hc hs)

/-- One Pauli expansion for all tolerances. The same list meets the accuracy, length
and parallel depth bounds, even for the scalar unitary on an empty register. -/
theorem exists_unitary_synthesis (U : unitary (Operator (RegisterSpace n))) :
    ∃ a : (Fin n → Fin 4) → ℝ, ∀ ε : ℝ, 0 < ε →
      let r := trotterSteps (terms a) 1 ε
      let xs := trotterGates (words n) (a ∘ words n) 1 r
      let b := 2 * (n - 1) + (4 * n + 1)
      r ≤ ⌈(2 ^ n * Real.pi) ^ 2 / ε⌉₊ ∧
      ‖denote xs - U.val‖ ≤ ε ∧
      xs.length ≤ r * (4 ^ n * (b + 1)) ∧
      StraightLine.depth Instruction.operands xs ≤ r * (4 ^ n * b) := by
  obtain ⟨A, hA, hu⟩ := Operator.exists_generator_norm_le_pi U
  obtain ⟨a, ha⟩ := exists_terms A
  refine ⟨a, fun ε he => ?_⟩
  intro r xs b
  obtain ⟨hc, hs, hl⟩ := trotterGates_cost_le (words n) (a ∘ words n) 1 r n
    (fun i => weight_le _)
  refine ⟨trotterSteps_le_of_norm_le_pi a A.val ha hA he, ?_, hl, ?_⟩
  · have h := trotterGates_error_le (words n) (a ∘ words n) 1 he
    change ‖denote xs - NormedSpace.exp
      ((-Complex.I * ((1 : ℝ) : ℂ)) • ∑ i, (terms a i).val)‖ ≤ ε at h
    rwa [Complex.ofReal_one, mul_one, ha, hu] at h
  · refine (depth_le_cnot_add_single xs).trans ((add_le_add hc hs).trans_eq ?_)
    rw [← Nat.left_distrib, ← Nat.left_distrib]

/-- A closed bound in n and ε, counting all emitted instructions including scalar phases.
The additive term pays for rounding the step count up to a positive integer. -/
theorem exists_unitary_synthesis_length (U : unitary (Operator (RegisterSpace n)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ xs : List (Instruction n), ‖denote xs - U.val‖ ≤ ε ∧
      (xs.length : ℝ) ≤ (16 ^ n * Real.pi ^ 2 / ε + 4 ^ n) * (6 * n + 2 : ℝ) := by
  obtain ⟨a, ha⟩ := exists_unitary_synthesis U
  obtain ⟨hr, hu, hl, _⟩ := ha ε he
  refine ⟨_, hu, ?_⟩
  have hb : 2 * (n - 1) + (4 * n + 1) + 1 ≤ 6 * n + 2 := by lia
  have h := hl.trans (Nat.mul_le_mul hr (Nat.mul_le_mul_left _ hb))
  refine (Nat.cast_le.mpr h : (_ : ℝ) ≤ _).trans ?_
  push_cast
  refine (mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (a := (2 ^ n * Real.pi) ^ 2 / ε) (by positivity)).le
    (by positivity)).trans_eq ?_
  rw [mul_pow, pow_right_comm (2 : ℝ) n 2, show (2 : ℝ) ^ 2 = 4 by norm_num,
    show (16 : ℝ) ^ n = 4 ^ n * 4 ^ n by rw [← mul_pow]; norm_num]
  ring

/-- Channel and readout guarantees for the same emitted list, with no dependence
on the number of measurement outcomes. -/
theorem synthesis_readout (xs : List (Instruction n)) (U : unitary (Operator (RegisterSpace n)))
    {ε : ℝ} (h : ‖denote xs - U.val‖ ≤ ε) :
    let Φ := (StraightLine.program Instruction.program xs).toChannel
    let Ψ := QuantumChannel.ofUnitary U
    (Φ.toSuperoperator - Ψ.toSuperoperator).diamondNorm ≤ 2 * ε ∧
    ∀ (ρ : Density (RegisterSpace n)) {ι : Type*} [Fintype ι] (M : POVM (RegisterSpace n) ι),
      (∑ i, |M.probability (Φ.map ρ) i - M.probability (Ψ.map ρ) i|) / 2 ≤ ε :=
  QuantumChannel.ofUnitary_error_le
    (StraightLine.program Instruction.program xs).unitaryOperator U h

end PauliString
end QuantumProgram
