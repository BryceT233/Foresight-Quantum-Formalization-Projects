/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.Analysis.Normed.Algebra.ProductFormula.Basic
import FQFP.CQM.Qudit.Channel.Capacity.Blocking
import FQFP.QuantumProgram.Circuit.TimeEvolution

/-!
# Physical block sizes, positive Suzuki orders, and promised input spaces
-/

open CategoryTheory MonoidalCategory Qudit QuantumProgram TrotterError

example (H : Qudit) : tensorCopies H 1 = H ⊗ (𝟙_ Qudit) := rfl

example {H : Qudit} (ρ : Density H) : (ρ.tensorCopies 1).map (ρ_ H).hom = ρ :=
  ρ.tensorCopies_one_map

example {H K : Qudit} (Φ : QuantumChannel H K) :
    Φ.tensorCopies 0 = QuantumChannel.id (𝟙_ Qudit) ∧
      Φ.tensorCopies 1 = Φ.tensor (QuantumChannel.id (𝟙_ Qudit)) := ⟨rfl, rfl⟩

example {Γ : ℕ} (H : Fin Γ → ℝ) (t : ℝ) (k : ℕ+) :
    suzuki k H t = (suzukiData k Γ).eval H t := by
  fail_if_success have _ := suzuki 0 H t
  rfl

example {k m : ℕ} (H : selfAdjoint (Operator (qubitMemory k)))
    (W : UnitaryProgram (qubitMemory (k + m))) (t ε : ℝ) :
    Prop := by
  fail_if_success exact ApproximatesTimeEvolution H.val t ε ⊤ W
  fail_if_success exact ApproximatesTimeEvolution H t ε (2 : Operator (qubitMemory k)) W
  exact ApproximatesTimeEvolution H t ε ⊤ W
