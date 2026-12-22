/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/PauliTrotterCapstoneBudget.lean: lift a single-slice budget to the repeated circuit.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.PauliString.Decomposition

/-!
# Lie–Trotter simulation with explicit elementary gates

The input can list just the desired terms in any order. The plan retains the repeated
slice symbolically. Expanding it emits H, phase, CNOT and zero-wire scalar instructions
in execution order. Each supplied term is compiled even if its coefficient is zero.
-/

@[expose] public noncomputable section

open Qudit Qudit.PauliString QuantumProgram.Parametric NormedSpace

namespace QuantumProgram.PauliString

variable {n m : ℕ} {ι : Type*}

/-- Expand one indexed evolution with its signed time and real coefficient. -/
def emit (g : ι → Fin n → Fin 4) (c : ι → ℝ) (p : ι × ℝ) : List (Instruction n) :=
  compile (g p.1) (p.2 * c p.1)

/-- Expanding any structured product formula preserves its exact operator. -/
theorem denote_expand (g : ι → Fin n → Fin 4) (c : ι → ℝ) (p : StructuredCircuit (ι × ℝ)) :
    denote (p.expand (emit g c)) =
      p.denote (fun x => (hamiltonianGate (term (g x.1) (c x.1)) x.2).toOperator) := by
  rw [denote, StraightLine.denote_expand]
  exact congrArg (fun act => p.denote act) (funext fun x => denote_compile_term _ _ _)

/-- The CNOT count of any expanded formula can be evaluated without unrolling repeats. -/
theorem cnotCount_expand (g : ι → Fin n → Fin 4) (c : ι → ℝ) (p : StructuredCircuit (ι × ℝ)) :
    cnotCount (p.expand (emit g c)) = p.weightedCost (fun x => 2 * (weight (g x.1) - 1)) := by
  rw [cnotCount, StructuredCircuit.countP_expand]
  exact congrArg (fun price => p.weightedCost price) (funext fun x => (compile_cost _ _).1)

/-- The corresponding single-qubit count excludes all zero-wire scalar phases. -/
theorem singleCount_expand (g : ι → Fin n → Fin 4) (c : ι → ℝ) (p : StructuredCircuit (ι × ℝ)) :
    (p.expand (emit g c)).countP isSingle = p.weightedCost (fun x => singleCost (g x.1)) := by
  rw [StructuredCircuit.countP_expand]
  exact congrArg (fun price => p.weightedCost price) (funext fun x => (compile_cost _ _).2.1)

/-- Each executed Pauli term costs at most the budget for weight `k`, in any structured plan. -/
theorem expand_cost_le (g : ι → Fin n → Fin 4) (c : ι → ℝ) (p : StructuredCircuit (ι × ℝ))
    (k : ℕ) (hk : ∀ i, weight (g i) ≤ k) :
    let xs := p.expand (emit g c)
    let steps := p.weightedCost (fun _ => (1 : ℕ))
    cnotCount xs ≤ steps * (2 * (k - 1)) ∧
    xs.countP isSingle ≤ steps * (4 * k + 1) ∧
    xs.length ≤ steps * (2 * (k - 1) + (4 * k + 1) + 1) := by
  have hc (i : ι) := Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right (hk i) 1)
  have hs (i : ι) := (singleCost_le (g i)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (hk i)) 1)
  dsimp only
  rw [cnotCount_expand, singleCount_expand, StructuredCircuit.length_expand]
  refine ⟨p.weightedCost_le_of_forall (fun x => hc x.1),
    p.weightedCost_le_of_forall (fun x => hs x.1), p.weightedCost_le_of_forall ?_⟩
  intro x
  rw [emit, (compile_cost _ _).2.2]
  exact Nat.add_le_add_right (Nat.add_le_add (hc x.1) (hs x.1)) 1

/-- One ordered pass through the indices at the specified time per term. -/
def orderedSlice (s : ℝ) (l : List ι) : StructuredCircuit (ι × ℝ) :=
  l.foldr (fun i p => .seq (.gate (i, s)) p) .skip

private theorem denote_orderedSlice {M : Type*} [Monoid M] (act : ι × ℝ → M)
    (s : ℝ) (l : List ι) :
    (orderedSlice s l).denote act = (l.reverse.map fun i => act (i, s)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (orderedSlice s l).denote act * act (i, s) = _
    simp [ih]

private theorem weightedCost_orderedSlice (price : ι × ℝ → ℕ) (s : ℝ) (l : List ι) :
    (orderedSlice s l).weightedCost price = (l.map fun i => price (i, s)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (price (i, s) + ·) ih

/-- A compact plan for `r` passes through `m` terms, in increasing order. -/
def trotterPlan (m : ℕ) (t : ℝ) (r : ℕ) : StructuredCircuit (Fin m × ℝ) :=
  .repeat r (orderedSlice (t / r) (List.finRange m))

/-- The budget of a repeated plan is the sum of its individual prices times the step count. -/
theorem weightedCost_trotterPlan (price : Fin m × ℝ → ℕ) (t : ℝ) (r : ℕ) :
    (trotterPlan m t r).weightedCost price = r * ∑ i, price (i, t / r) := by
  rw [trotterPlan, StructuredCircuit.weightedCost, weightedCost_orderedSlice,
    ← List.ofFn_eq_map, List.sum_ofFn, smul_eq_mul]

variable (g : Fin m → Fin n → Fin 4) (c : Fin m → ℝ)

/-- Elementary instructions implementing `r` Lie–Trotter slices. -/
def trotterGates (t : ℝ) (r : ℕ) : List (Instruction n) :=
  (trotterPlan m t r).expand (emit g c)

/-- The compiler realizes the same ordered term evolutions as the abstract program. -/
theorem denote_trotterGates (t : ℝ) (r : ℕ) :
    denote (trotterGates g c t r) =
      (trotterProgram (fun i => term (g i) (c i)) t r).toOperator := by
  rw [trotterGates, denote_expand, trotterPlan, StructuredCircuit.denote, denote_orderedSlice,
    toOperator_trotterProgram]
  rfl

/-- Gate counts in terms of actual supports. The length also includes one scalar
instruction per term per step. -/
theorem trotterGates_cost (t : ℝ) (r : ℕ) :
    let xs := trotterGates g c t r
    cnotCount xs = r * ∑ i, 2 * (weight (g i) - 1) ∧
    xs.countP isSingle = r * ∑ i, singleCost (g i) ∧
    xs.length = cnotCount xs + xs.countP isSingle + r * m := by
  dsimp only [trotterGates]
  rw [cnotCount_expand, singleCount_expand, StructuredCircuit.length_expand,
    weightedCost_trotterPlan, weightedCost_trotterPlan, weightedCost_trotterPlan]
  simp only [emit, fun g a => (compile_cost g a).2.2, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_add, and_self]

/-- Uniform gate bounds for a list of terms of weight at most `k`. -/
theorem trotterGates_cost_le (t : ℝ) (r k : ℕ) (hk : ∀ i, weight (g i) ≤ k) :
    let xs := trotterGates g c t r
    cnotCount xs ≤ r * (m * (2 * (k - 1))) ∧
    xs.countP isSingle ≤ r * (m * (4 * k + 1)) ∧
    xs.length ≤ r * (m * (2 * (k - 1) + (4 * k + 1) + 1)) := by
  simpa only [trotterGates, weightedCost_trotterPlan, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, mul_assoc] using
    expand_cost_le g c (trotterPlan m t r) k hk

/-- The selected elementary circuit approximates the specified sum. No independence,
distinctness or nonzero coefficient assumption on the Pauli terms is needed. -/
theorem trotterGates_error_le (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let h := fun i => term (g i) (c i)
    ‖denote (trotterGates g c t (trotterSteps h t ε)) -
      exp ((-Complex.I * (t : ℂ)) • ∑ i, (h i).val)‖ ≤ ε := by
  intro h
  rw [denote_trotterGates]
  exact trotterSimulation_error_le h t hε

/-- Every self-adjoint register Hamiltonian has a single Pauli expansion whose elementary
circuits satisfy the requested tolerance for all times. The chosen step count uses the
actual commutators of that expansion. Gate bounds count scalar phases only in the length. -/
theorem exists_elementary_simulation (A : selfAdjoint (Operator (RegisterSpace n))) :
    ∃ a : (Fin n → Fin 4) → ℝ, ∀ t ε : ℝ, 0 < ε →
      let r := trotterSteps (terms a) t ε
      let xs := trotterGates (words n) (a ∘ words n) t r
      ‖denote xs - exp ((-Complex.I * (t : ℂ)) • A.val)‖ ≤ ε ∧
      cnotCount xs ≤ r * (4 ^ n * (2 * (n - 1))) ∧
      xs.countP isSingle ≤ r * (4 ^ n * (4 * n + 1)) ∧
      xs.length ≤ r * (4 ^ n * (2 * (n - 1) + (4 * n + 1) + 1)) := by
  obtain ⟨a, ha⟩ := exists_terms A
  refine ⟨a, fun t ε hε => ?_⟩
  intro r xs
  refine ⟨?_, trotterGates_cost_le (words n) (a ∘ words n) t r n (fun i => weight_le _)⟩
  rw [← ha]
  exact trotterGates_error_le (words n) (a ∘ words n) t hε

end QuantumProgram.PauliString
