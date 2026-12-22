/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/CircuitBudget.lean, CircuitBudget.comp, mono and listProd_uniform.
GateResources uses the same componentwise budget rules on actual emitted instructions.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.MultiControl
public import FQFP.QuantumProgram.Circuit.CliffordT.Objective
public import FQFP.QuantumProgram.Circuit.PauliString.Simulation

/-! # Simultaneous gate counts for structured circuits and their expansions

Counts refer to the current instruction set. A T gate also counts as single-qubit.
A native Toffoli contributes no T gates until decomposed. Total length includes
swaps and zero-wire phases. Depth and peak workspace are not additive gate counts.
-/

@[expose] public section

namespace QuantumProgram

/-- Projections of the native resource vector. -/
inductive GateResource where
  | total
  | single
  | cnot
  | t
  | toffoli
  deriving DecidableEq, Repr

/-- Addition, repeated execution and budget comparison are pointwise. -/
abbrev GateResources := GateResource → ℕ

namespace GateResources

variable {G T : Type*}

/-- Charge one unit in every selected component. -/
def price (select : GateResource → G → Bool) (g : G) : GateResources :=
  fun r => if select r g then 1 else 0

/-- Count all selected resources in the same list traversal. -/
def count (select : GateResource → G → Bool) (xs : List G) : GateResources :=
  StraightLine.weightedCost (price select) xs

/-- Read any individual count using the existing scalar interface. -/
theorem count_apply (select : GateResource → G → Bool) (xs : List G) (r : GateResource) :
    count select xs r = xs.countP (select r) := by
  rw [← StraightLine.weightedCost_eq_countP]
  simpa only [List.map_map] using!
    map_list_sum (Pi.evalAddMonoidHom (fun _ => ℕ) r) (xs.map (price select))

/-- Sequence composition adds the full vectors. -/
theorem count_append (select : GateResource → G → Bool) (xs ys : List G) :
    count select (xs ++ ys) = count select xs + count select ys :=
  StraightLine.weightedCost_append ..

/-- All component bounds propagate through sequences and symbolic repeats together. -/
theorem count_expand_le (p : StructuredCircuit G) (select : GateResource → T → Bool)
    (emit : G → List T) {budget : G → GateResources}
    (h : ∀ g, count select (emit g) ≤ budget g) :
    count select (p.expand emit) ≤ p.weightedCost budget :=
  p.weightedCost_expand_le (price select) emit h

end GateResources

namespace CliffordT

variable {n : ℕ}

/-- Inspect the arity and the native name before any gate-set conversion. -/
def selected : GateResource → Instruction n → Bool
  | .total => fun _ => true
  | .single => fun g => g.arity == 1
  | .cnot => Instruction.isGate .cnot
  | .t => Instruction.isGate .t
  | .toffoli => Instruction.isGate .toffoli

/-- The T coordinate agrees with the existing optimization objective. -/
theorem resources_t (xs : List (Instruction n)) :
    GateResources.count selected xs .t = tCount xs :=
  GateResources.count_apply ..

/-- Every instruction in the borrowed-wire implementation is a native Toffoli. -/
theorem borrowedMultiControlledX_resources (k : ℕ) (hk : 3 ≤ k) :
    GateResources.count selected (borrowedMultiControlledX k hk) =
      fun r => match r with
        | .total | .toffoli => if k = 3 then 4 else if k = 4 then 10 else 8 * (k - 3)
        | _ => 0 := by
  funext r
  rw [GateResources.count_apply, ← borrowedMultiControlledX_length_eq hk]
  have hall := borrowedMultiControlledX_toffoli hk
  generalize borrowedMultiControlledX k hk = xs at *
  induction xs with
  | nil => cases r <;> rfl
  | cons g xs ih =>
    have hg := hall g (by simp)
    obtain ⟨gate, wires⟩ := g
    cases gate <;> simp [Instruction.isGate] at hg
    specialize ih fun g h => hall g (List.mem_cons_of_mem _ h)
    rw [List.countP_cons, ih]
    cases r <;> simp [selected, Instruction.isGate]

end CliffordT

namespace PauliString

open Qudit.PauliString Parametric

variable {n m : ℕ}

/-- Parametric rotations remain native even at angles admitting a T decomposition. -/
def selected : GateResource → Instruction n → Bool
  | .total => fun _ => true
  | .single => isSingle
  | .cnot => Instruction.isCnot
  | .t | .toffoli => fun _ => false

/-- Exact resource vector of a repeated Pauli simulation before optimization. -/
theorem trotterGates_resources (g : Fin m → Fin n → Fin 4) (c : Fin m → ℝ)
    (t : ℝ) (r : ℕ) :
    GateResources.count selected (trotterGates g c t r) =
      let nc := r * ∑ i, 2 * (weight (g i) - 1)
      let ns := r * ∑ i, singleCost (g i)
      fun k => match k with
        | .total => nc + ns + r * m
        | .single => ns
        | .cnot => nc
        | .t | .toffoli => 0 := by
  obtain ⟨hc, hs, hl⟩ := trotterGates_cost g c t r
  rw [hc, hs] at hl
  funext k
  rw [GateResources.count_apply]
  cases k
  · simpa [selected] using hl
  · exact hs
  · exact hc
  · simp [selected]
  · simp [selected]

end PauliString
end QuantumProgram
