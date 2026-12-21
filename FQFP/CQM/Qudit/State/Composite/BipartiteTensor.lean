/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Dilation.Tensor

/-!
# Tensoring bipartite resources

Given two shared systems, Alice keeps the first factor of each and Bob the second.
The interchange isometry groups each party's factors together. Taking either marginal
then agrees with taking that party's marginal separately on both resources.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory DaggerCategory

namespace Qudit

variable {A B C D : Qudit}

namespace QuantumChannel

/-- Regrouping two pairs implements both pairs of partial traces in parallel. -/
theorem hasMarginals_tensorμ (A B C D : Qudit) :
    CQM.HasMarginals (ofIsometry (tensorμ A B C D)).asHom
      ((partialTraceRight A B).tensor (partialTraceRight C D)).asHom
      ((partialTraceLeft A B).tensor (partialTraceLeft C D)).asHom := by
  have h := (partialTraceRightDilation A B).hasMarginals_tensor (partialTraceRightDilation C D)
  rw [complementary_partialTraceRightDilation, complementary_partialTraceRightDilation] at h
  simpa only [partialTraceRightDilation, id_tensorHom_id, Category.id_comp] using h

/-- Forgetting Bob's joint system amounts to forgetting both of his factors. -/
theorem partialTraceRight_comp_tensorμ (A B C D : Qudit) :
    (partialTraceRight (A ⊗ C) (B ⊗ D)).comp (ofIsometry (tensorμ A B C D)) =
      (partialTraceRight A B).tensor (partialTraceRight C D) :=
  (hasMarginals_iff.mp (hasMarginals_tensorμ A B C D)).1

/-- Forgetting Alice's joint system amounts to forgetting both of her factors. -/
theorem partialTraceLeft_comp_tensorμ (A B C D : Qudit) :
    (partialTraceLeft (A ⊗ C) (B ⊗ D)).comp (ofIsometry (tensorμ A B C D)) =
      (partialTraceLeft A B).tensor (partialTraceLeft C D) :=
  (hasMarginals_iff.mp (hasMarginals_tensorμ A B C D)).2

end QuantumChannel

namespace Density

/-- Two independent bipartite resources, with each party's systems grouped together. -/
def bipartiteTensor (ρ : Density (A ⊗ B)) (σ : Density (C ⊗ D)) :
    Density ((A ⊗ C) ⊗ (B ⊗ D)) :=
  (ρ.tensor σ).map (tensorμ A B C D)

/-- Alice receives the product of her two marginal states. -/
theorem partialTraceRight_bipartiteTensor (ρ : Density (A ⊗ B)) (σ : Density (C ⊗ D)) :
    (ρ.bipartiteTensor σ).partialTraceRight = ρ.partialTraceRight.tensor σ.partialTraceRight := by
  rw [bipartiteTensor, ← QuantumChannel.map_partialTraceRight, ← QuantumChannel.map_ofIsometry,
    ← QuantumChannel.map_comp, QuantumChannel.partialTraceRight_comp_tensorμ,
    QuantumChannel.map_tensor, QuantumChannel.map_partialTraceRight,
    QuantumChannel.map_partialTraceRight]

/-- Bob receives the product of his two marginal states. -/
theorem partialTraceLeft_bipartiteTensor (ρ : Density (A ⊗ B)) (σ : Density (C ⊗ D)) :
    (ρ.bipartiteTensor σ).partialTraceLeft = ρ.partialTraceLeft.tensor σ.partialTraceLeft := by
  rw [bipartiteTensor, ← QuantumChannel.map_partialTraceLeft, ← QuantumChannel.map_ofIsometry,
    ← QuantumChannel.map_comp, QuantumChannel.partialTraceLeft_comp_tensorμ,
    QuantumChannel.map_tensor, QuantumChannel.map_partialTraceLeft,
    QuantumChannel.map_partialTraceLeft]

end Density

namespace UnitState

/-- A pure bipartite resource together with an independent pure resource shared
by the same parties. -/
def bipartiteTensor (ψ : UnitState (A ⊗ B)) (φ : UnitState (C ⊗ D)) :
    UnitState ((A ⊗ C) ⊗ (B ⊗ D)) :=
  (ψ.tensor φ).map (tensorμ A B C D)

/-- Grouping pure states and grouping their density operators give the same state. -/
theorem pure_bipartiteTensor (ψ : UnitState (A ⊗ B)) (φ : UnitState (C ⊗ D)) :
    Density.pure (ψ.bipartiteTensor φ) = (Density.pure ψ).bipartiteTensor (Density.pure φ) := by
  rw [Density.bipartiteTensor, Density.tensor_pure, Density.map_pure, bipartiteTensor]

/-- Alice's reduced density operator is the product of the original reductions. -/
theorem partialTraceRight_pure_bipartiteTensor (ψ : UnitState (A ⊗ B))
    (φ : UnitState (C ⊗ D)) :
    (Density.pure (ψ.bipartiteTensor φ)).partialTraceRight =
      (Density.pure ψ).partialTraceRight.tensor (Density.pure φ).partialTraceRight := by
  rw [pure_bipartiteTensor, Density.partialTraceRight_bipartiteTensor]

/-- Bob's reduced density operator is the product of the original reductions. -/
theorem partialTraceLeft_pure_bipartiteTensor (ψ : UnitState (A ⊗ B))
    (φ : UnitState (C ⊗ D)) :
    (Density.pure (ψ.bipartiteTensor φ)).partialTraceLeft =
      (Density.pure ψ).partialTraceLeft.tensor (Density.pure φ).partialTraceLeft := by
  rw [pure_bipartiteTensor, Density.partialTraceLeft_bipartiteTensor]

end UnitState

end Qudit
