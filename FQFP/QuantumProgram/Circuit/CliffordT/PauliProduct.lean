/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Basis
public import FQFP.QuantumProgram.Circuit.StraightLine.Template

/-!
# Contracting Pauli products by CNOT conjugation
-/

@[expose] public section

namespace QuantumProgram.CliffordT

variable {n : ℕ}

private theorem undo_conjugation {c p a b : Instruction n}
    (hc : c.program.toOperator * c.program.toOperator = 1)
    (he : denote [c, p, c] = denote [a, b]) :
    denote [p] = denote [c, a, b, c] := by
  simp only [denote_cons, denote_nil, one_mul] at he ⊢
  rw [mul_assoc _ b.program.toOperator, ← he, ← mul_assoc, ← mul_assoc,
    hc, one_mul, mul_assoc, hc, mul_one]

/-- Conjugate equal X or Z factors on both CNOT operands. -/
def contractPauliProduct? : StraightLine.RewriteRule (Instruction n)
  | ⟨.cnot, r⟩, [a, b, c] =>
    if c = ⟨.cnot, r⟩ then
      if a = ⟨.x, Parametric.controlWire r⟩ ∧ b = ⟨.x, Parametric.targetWire r⟩ then some [a]
      else if a = ⟨.z, Parametric.controlWire r⟩ ∧ b = ⟨.z, Parametric.targetWire r⟩ then some [b]
      else none
    else none
  | _, _ => none

private theorem contractPauliProduct?_rel {R : List (Instruction n) → List (Instruction n) → Prop}
    (left : ∀ (c a b : Instruction n), denote [a] = denote [c, a, b, c] →
      R [a] [c, a, b, c])
    (right : ∀ (c a b : Instruction n), denote [b] = denote [c, a, b, c] →
      R [b] [c, a, b, c])
    (g : Instruction n) (xs ys : List (Instruction n))
    (hit : contractPauliProduct? g xs = some ys) :
    R ys (g :: xs) := by
  unfold contractPauliProduct? at hit
  split at hit
  · split at hit
    · subst_vars
      split at hit
      · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
        obtain rfl := Option.some.inj hit
        exact left _ _ _ (undo_conjugation (cnot_mul_self _) (denote_cnot_control_x_cnot _))
      · split at hit
        · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
          obtain rfl := Option.some.inj hit
          exact right _ _ _ (undo_conjugation (cnot_mul_self _) (denote_cnot_target_z_cnot _))
        · contradiction
    · contradiction
  · contradiction

theorem contractPauliProduct?_spec (counted : Instruction n → Bool)
    (g : Instruction n) (xs ys : List (Instruction n))
    (hit : contractPauliProduct? g xs = some ys) :
    StraightLine.RefinesCost Instruction.program counted ys (g :: xs) := by
  refine contractPauliProduct?_rel (R := StraightLine.RefinesCost Instruction.program counted)
    ?_ ?_ g xs ys hit
  all_goals
    intro c a b he
    refine ⟨he, by simp, ?_⟩
    simp only [List.countP_cons, List.countP_nil]
    lia

theorem weightedCost_contractPauliProduct_le (price : Instruction n → ℕ)
    (g : Instruction n) (xs ys : List (Instruction n))
    (hit : contractPauliProduct? g xs = some ys) :
    StraightLine.weightedCost price ys ≤ StraightLine.weightedCost price (g :: xs) := by
  refine contractPauliProduct?_rel (R := fun us vs =>
    StraightLine.weightedCost price us ≤ StraightLine.weightedCost price vs) ?_ ?_ g xs ys hit
  all_goals
    intro c a b _
    simp only [StraightLine.weightedCost_cons]
    lia

end QuantumProgram.CliffordT
