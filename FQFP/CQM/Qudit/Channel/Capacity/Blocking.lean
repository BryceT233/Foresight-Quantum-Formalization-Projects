/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Capacity.Dimension

/-!
# Reblocking operational quantum codes

A code using a block channel repeatedly can be used directly on its individual sites.
Reassociation of the tensor factors transports both encoder and decoder exactly.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace Qudit.QuantumChannel

variable {H K L M S T : Qudit}

/-- Reassociating three parallel channels is an exact simulation. -/
lemma emulates_tensor_assoc (Φ : QuantumChannel H K) (Ψ : QuantumChannel L M)
    (Γ : QuantumChannel S T) :
    (Φ.tensor (Ψ.tensor Γ)).Emulates ((Φ.tensor Ψ).tensor Γ) := by
  let i := α_ (⟨H⟩ : CausalQudit) ⟨L⟩ ⟨S⟩
  let j := α_ (⟨K⟩ : CausalQudit) ⟨M⟩ ⟨T⟩
  refine ⟨i.hom, j.inv, ?_⟩
  change (i.hom ≫ (Φ.asHom ⊗ₘ (Ψ.asHom ⊗ₘ Γ.asHom))) ≫ j.inv = _
  rw [← associator_naturality, Category.assoc, j.hom_inv_id, Category.comp_id]
  rfl

/-- Splitting a register into two consecutive blocks adds their physical site counts. -/
theorem tensorCopies_emulates_tensor (Φ : QuantumChannel H K) (a b : ℕ) :
    (Φ.tensorCopies (a + b)).Emulates ((Φ.tensorCopies a).tensor (Φ.tensorCopies b)) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    let i := λ_ (⟨Qudit.tensorCopies H b⟩ : CausalQudit)
    let j := λ_ (⟨Qudit.tensorCopies K b⟩ : CausalQudit)
    refine ⟨i.hom, j.inv, ?_⟩
    change (i.hom ≫ (Φ.tensorCopies b).asHom) ≫ j.inv = 𝟙 _ ⊗ₘ (Φ.tensorCopies b).asHom
    simp [i, j]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ((Emulates.refl Φ).tensor ih).trans (emulates_tensor_assoc Φ _ _)

/-- Regrouping independent uses into blocks multiplies their physical site counts. -/
theorem tensorCopies_emulates_blocks (Φ : QuantumChannel H K) (n m : ℕ) :
    (Φ.tensorCopies (n * m)).Emulates ((Φ.tensorCopies n).tensorCopies m) := by
  induction m with
  | zero =>
    rw [Nat.mul_zero]
    exact Emulates.refl (id (𝟙_ Qudit))
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm]
    exact (Φ.tensorCopies_emulates_tensor n (n * m)).trans ((Emulates.refl _).tensor ih)

/-- Dividing the block rate by its positive size gives a rate per physical use. -/
theorem AchievesRate.of_tensorCopies {Φ : QuantumChannel H K} {R : ℝ} {n : ℕ} (hn : 0 < n)
    (h : (Φ.tensorCopies n).AchievesRate R) : Φ.AchievesRate (R / n) := by
  intro ε hε
  obtain ⟨m, d, Ψ, hm, he, hr, hδ⟩ := h ε hε
  refine ⟨n * m, d, Ψ, Nat.mul_pos hn hm, (Φ.tensorCopies_emulates_blocks n m).trans he, ?_, hδ⟩
  rwa [Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

/-- Capacity of a parallel block is at most the single-use capacity times its site count. -/
theorem quantumCapacity_tensorCopies_le (Φ : QuantumChannel H K) (n : ℕ) :
    (Φ.tensorCopies n).quantumCapacity ≤ Φ.quantumCapacity * n := by
  cases n with
  | zero =>
    change (id (𝟙_ Qudit)).quantumCapacity ≤ _
    simp [quantumCapacity_id, state_tensorUnit]
  | succ n =>
    refine (Φ.tensorCopies (n + 1)).quantumCapacity_le_iff.mpr
      ⟨mul_nonneg Φ.zero_le_quantumCapacity (by positivity), fun R h ↦ ?_⟩
    exact (div_le_iff₀ (by positivity : 0 < ((n + 1 : ℕ) : ℝ))).mp
      (h.of_tensorCopies (Nat.succ_pos n)).le_quantumCapacity

end Qudit.QuantumChannel
