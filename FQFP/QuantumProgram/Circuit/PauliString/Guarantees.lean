/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Resources
public import FQFP.QuantumProgram.Circuit.PauliString.Synthesis

/-! # Accuracy and resource guarantees for a single emitted circuit -/

public section

open Qudit Qudit.PauliString

namespace QuantumProgram

namespace StraightLine

variable {G : Type*} {H : Qudit} {act : G → UnitaryProgram H} {xs : List G}
  {U : unitary (Operator H)} {ε : ℝ}

/-- The operator and channel errors of a particular compilation against its target. -/
structure Accuracy (act : G → UnitaryProgram H) (xs : List G)
    (U : unitary (Operator H)) (ε : ℝ) : Prop where
  /-- Phase-sensitive bound, also valid before coherent control. -/
  operator : ‖denote act xs - U.val‖ ≤ ε
  /-- Bound allowing an entangled reference system. -/
  diamond : ((program act xs).toChannel.toSuperoperator -
    (QuantumChannel.ofUnitary U).toSuperoperator).diamondNorm ≤ 2 * ε

/-- Lift an operator estimate on the emitted instructions. -/
theorem Accuracy.of_operator (h : ‖denote act xs - U.val‖ ≤ ε) : Accuracy act xs U ε :=
  ⟨h, (QuantumChannel.diamondNorm_ofUnitary_sub_le (program act xs).unitaryOperator U).trans
    (mul_le_mul_of_nonneg_left h zero_le_two)⟩

/-- Each observed total variation distance brackets the half diamond distance
against the same budget, independently of the size of the outcome alphabet. -/
theorem Accuracy.readout (h : Accuracy act xs U ε) (ρ : Density H)
    {ι : Type*} [Fintype ι] (M : POVM H ι) :
    let Φ := (program act xs).toChannel
    let Ψ := QuantumChannel.ofUnitary U
    (Φ.toSuperoperator - Ψ.toSuperoperator).diamondNorm / 2 ∈
      Set.Icc ((∑ i, |M.probability (Φ.map ρ) i - M.probability (Ψ.map ρ) i|) / 2) ε :=
  ⟨QuantumChannel.readout_le_half_diamondNorm _ _ ρ M,
    (div_le_iff₀ zero_lt_two).mpr (by rw [mul_comm]; exact h.diamond)⟩

/-- One observed discrepancy suffices to refute the entire compilation budget. -/
theorem not_accuracy_of_readout (ρ : Density H) {ι : Type*} [Fintype ι] (M : POVM H ι)
    (h : ε < (∑ i, |M.probability ((program act xs).toChannel.map ρ) i -
      M.probability ((QuantumChannel.ofUnitary U).map ρ) i|) / 2) :
    ¬ Accuracy act xs U ε := fun ha =>
  h.not_ge ((ha.readout ρ M).1.trans (ha.readout ρ M).2)

end StraightLine

namespace PauliString

open Parametric

variable {n m : ℕ} (g : Fin m → Fin n → Fin 4) (c : Fin m → ℝ)

private theorem rotation_sum (h : Fin m → selfAdjoint (Operator (RegisterSpace n))) (t : ℝ) :
    (hamiltonianRotation (∑ i, h i) t).val =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • ∑ i, (h i).val) := by
  have total : (∑ i, h i).val = ∑ i, (h i).val :=
    map_sum (selfAdjoint (Operator (RegisterSpace n))).subtype h Finset.univ
  rw [hamiltonianRotation_val, hamiltonianGenerator, total, ← Complex.coe_smul, smul_smul,
    mul_comm (t : ℂ)]

/-- Native simulation with exact gate counts. Scalar phases consume no wire layer.
Use `Accuracy.readout` on the first component for an arbitrary finite POVM. -/
theorem trotterGates_guarantees (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let h := fun i => term (g i) (c i)
    let r := trotterSteps h t ε
    let xs := trotterGates g c t r
    let nc := r * ∑ i, 2 * (weight (g i) - 1)
    let ns := r * ∑ i, singleCost (g i)
    StraightLine.Accuracy Instruction.program xs (hamiltonianRotation (∑ i, h i) t) ε ∧
      denote xs = (trotterProgram h t r).toOperator ∧
      GateResources.count selected xs = (fun k => match k with
        | .total => nc + ns + r * m
        | .single => ns
        | .cnot => nc
        | .t | .toffoli => 0) ∧
      StraightLine.depth Instruction.operands xs ≤ nc + ns := by
  intro h r xs nc ns
  obtain ⟨he, ha, _, _, _, hd⟩ := trotterGates_precision_and_cost g c t hε
  refine ⟨.of_operator ?_, he, trotterGates_resources g c t r, hd⟩
  rw [rotation_sum]
  exact ha

/-- Only the blocks emitted at the chosen slice time need certificates.
This allows compilation from a finite table of separately verified gate lists. -/
theorem trotterPlan_guarantees_of_slice {G : Type*} (act : G → UnitaryProgram (RegisterSpace n))
    (select : GateResource → G → Bool) (emit : Fin m × ℝ → List G)
    (δ : Fin m → ℝ) (budget : Fin m → GateResources) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let h := fun i => term (g i) (c i)
    let r := trotterSteps h t ε
    let xs := (trotterPlan m t r).expand emit
    (∀ i, ‖StraightLine.denote act (emit (i, t / r)) -
      (hamiltonianGate (h i) (t / r)).toOperator‖ ≤ δ i) →
    (∀ i, GateResources.count select (emit (i, t / r)) ≤ budget i) →
    StraightLine.Accuracy act xs (hamiltonianRotation (∑ i, h i) t) (r * (∑ i, δ i) + ε) ∧
      GateResources.count select xs ≤ r • ∑ i, budget i := by
  intro h r xs hs hc
  constructor
  · apply StraightLine.Accuracy.of_operator
    rw [rotation_sum]
    let err := fun x : Fin m × ℝ =>
      ‖StraightLine.denote act (emit x) - (hamiltonianGate (h x.1) x.2).toOperator‖
    refine (trotterPlan_expand_error_le g c act emit err (fun _ => le_rfl) t hε).trans ?_
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ => hs i)) (Nat.cast_nonneg r)) _
  · unfold xs GateResources.count
    rw [StructuredCircuit.weightedCost_expand, weightedCost_trotterPlan_eq_nsmul]
    exact nsmul_le_nsmul_right (Finset.sum_le_sum (fun i _ => hc i)) r

/-- Local synthesis errors and resource vectors compose over the very same expansion.
The simulation error is charged once, the block budgets once per slice. -/
theorem trotterPlan_guarantees {G : Type*} (act : G → UnitaryProgram (RegisterSpace n))
    (select : GateResource → G → Bool) (emit : Fin m × ℝ → List G)
    (δ : Fin m × ℝ → ℝ) (budget : Fin m × ℝ → GateResources)
    (hs : ∀ x, ‖StraightLine.denote act (emit x) -
      (hamiltonianGate (term (g x.1) (c x.1)) x.2).toOperator‖ ≤ δ x)
    (hc : ∀ x, GateResources.count select (emit x) ≤ budget x)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let h := fun i => term (g i) (c i)
    let r := trotterSteps h t ε
    let xs := (trotterPlan m t r).expand emit
    StraightLine.Accuracy act xs (hamiltonianRotation (∑ i, h i) t)
      (r * (∑ i, δ (i, t / r)) + ε) ∧
      GateResources.count select xs ≤ r • ∑ i, budget (i, t / r) := by
  intro h r xs
  exact trotterPlan_guarantees_of_slice g c act select emit
    (fun i => δ (i, t / r)) (fun i => budget (i, t / r)) t hε
    (fun i => hs (i, t / r)) (fun i => hc (i, t / r))

end PauliString
end QuantumProgram
