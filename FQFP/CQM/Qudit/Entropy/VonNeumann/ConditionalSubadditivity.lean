/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch11/Theorem11_16.lean and AxQM/NC/Ch11/Problem11_4.lean
Adapt vonNeumannEntropy_cond_subadditive_first, vonNeumannEntropy_joint_cond_subadditive,
vonNeumannEntropy_cond_subadditive_second and condEntropy_add_le_add as the three
conditionalEntropy_subadditive results and conditionalEntropy_strongSubadditivity.
Use FQFP's data processing and dilation theorems for the second argument.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Entropy.VonNeumann.StrongSubadditivity
public import FQFP.CQM.Qudit.Entropy.VonNeumann.DataProcessing
import FQFP.CQM.Qudit.Entropy.VonNeumann.Exchange
import FQFP.CQM.Qudit.Channel.Dilation.Extension

/-!
# Subadditivity of conditional entropy

Nielsen and Chuang, Theorem 11.16 and Problem 11.4(1). The order of the
registers keeps the conditioning systems adjacent. Weak monotonicity follows
by realizing the third register as a channel on a purification of the first two.
-/

public section

open CategoryTheory MonoidalCategory

namespace Qudit.Density

variable {A B C D : Qudit}

/-- First argument, `S(AB|C) ≤ S(A|C) + S(B|C)` for registers in order ACB. -/
theorem conditionalEntropy_subadditive_first (ρ : Density (A ⊗ (C ⊗ B))) :
    ρ.vonNeumannEntropy - ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy ≤
      (ρ.map (α_ A C B).inv).partialTraceRight.conditionalEntropy +
        (ρ.partialTraceLeft.vonNeumannEntropy -
          ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy) := by
  rw [conditionalEntropy, partialTraceLeft_partialTraceRight_map_associator_inv]
  linarith [ρ.vonNeumannEntropy_strongSubadditivity]

/-- Joint subadditivity, `S(AB|CD) ≤ S(A|C) + S(B|D)` for registers in order ACDB. -/
theorem conditionalEntropy_subadditive_joint (ρ : Density (A ⊗ (C ⊗ (D ⊗ B)))) :
    ρ.vonNeumannEntropy -
      (ρ.partialTraceLeft.map (α_ C D B).inv).partialTraceRight.vonNeumannEntropy ≤
      (ρ.map (α_ A C (D ⊗ B)).inv).partialTraceRight.conditionalEntropy +
        (ρ.partialTraceLeft.partialTraceLeft.vonNeumannEntropy -
          ρ.partialTraceLeft.partialTraceLeft.partialTraceRight.vonNeumannEntropy) := by
  rw [conditionalEntropy, partialTraceLeft_partialTraceRight_map_associator_inv]
  linarith [ρ.vonNeumannEntropy_strongSubadditivity,
    ρ.partialTraceLeft.vonNeumannEntropy_strongSubadditivity]

/-- Strong subadditivity with a common conditioning register D. -/
theorem conditionalEntropy_strongSubadditivity (ρ : Density (A ⊗ ((B ⊗ D) ⊗ C))) :
    let s := ρ.partialTraceLeft.partialTraceRight.partialTraceLeft.vonNeumannEntropy
    ρ.vonNeumannEntropy - s + ρ.partialTraceLeft.partialTraceRight.conditionalEntropy ≤
      ((ρ.map (α_ A (B ⊗ D) C).inv).partialTraceRight.vonNeumannEntropy - s) +
        (ρ.partialTraceLeft.vonNeumannEntropy - s) := by
  dsimp only [conditionalEntropy]
  linarith [ρ.vonNeumannEntropy_strongSubadditivity]

open QuantumChannel

/-- Weak monotonicity, `0 ≤ S(A|B) + S(A|C)`, including singular marginals. -/
theorem conditionalEntropy_add_nonneg (ρ : Density ((A ⊗ B) ⊗ C)) :
    0 ≤ ρ.partialTraceRight.conditionalEntropy +
      (((QuantumChannel.partialTraceRight A B).tensor
        (QuantumChannel.id C)).map ρ).conditionalEntropy := by
  let σ := ρ.partialTraceRight
  obtain ⟨Φ, hΦ⟩ := exists_channel_of_extension σ.purify ρ σ.partialTraceRight_pure_purify
  have h := conditionalEntropy_le_map_right
    (((QuantumChannel.partialTraceRight A B).tensor (QuantumChannel.id (A ⊗ B))).map
       (pure σ.purify)) Φ
  rw [← QuantumChannel.map_comp, ← tensor_comp, id_comp, comp_id,
    ← comp_id (QuantumChannel.partialTraceRight A B), ← id_comp Φ, tensor_comp,
    QuantumChannel.map_comp, hΦ, comp_id] at h
  have he := (partialTraceRightDilation A B).entropy_complementary_eq_joint σ.purify
  rw [complementary_partialTraceRightDilation, partialTraceRight_pure_purify,
    map_partialTraceLeft] at he
  rw [conditionalEntropy, entropy_reference_output, ← he] at h
  change 0 ≤ σ.conditionalEntropy + _
  rw [conditionalEntropy]
  linarith

private lemma discard_middle :
    ((QuantumChannel.id A).tensor (QuantumChannel.partialTraceLeft B C)).comp
      (ofIsometry (α_ A B C).hom) =
      (QuantumChannel.partialTraceRight A B).tensor (QuantumChannel.id C) := by
  apply QuantumChannel.ext
  change Superoperator.tensor (LinearMap.id : Superoperator A A)
      (Operator.partialTraceLeft : Superoperator (B ⊗ C) C) ∘ₗ
    Superoperator.conjugate (H := (A ⊗ B) ⊗ C) (K := A ⊗ (B ⊗ C))
      (TensorProduct.assocIsometry ℂ A.state B.state C.state).toLinearMap =
    Superoperator.tensor (Operator.partialTraceRight : Superoperator (A ⊗ B) A)
      (LinearMap.id : Superoperator C C)
  rw [← Superoperator.relabel_eq_conjugate (H := (A ⊗ B) ⊗ C) (K := A ⊗ (B ⊗ C))]
  apply Operator.tensor_ext_threefold
  intro X Y Z
  simp only [LinearMap.comp_apply, Superoperator.relabel_assoc_tensor, Superoperator.tensor_apply,
    Operator.partialTraceLeft_tensor, Operator.partialTraceRight_tensor, LinearMap.id_apply,
    Operator.tensor_smul_left, Operator.tensor_smul_right]

/-- Second argument, `S(A|BC) ≤ S(A|B) + S(A|C)`. Neither summand needs to be positive. -/
theorem conditionalEntropy_subadditive_second (ρ : Density (A ⊗ (B ⊗ C))) :
    ρ.conditionalEntropy ≤ (ρ.map (α_ A B C).inv).partialTraceRight.conditionalEntropy +
      (((QuantumChannel.id A).tensor
        (QuantumChannel.partialTraceLeft B C)).map ρ).conditionalEntropy := by
  have hw := (ρ.map (α_ A B C).inv).conditionalEntropy_add_nonneg
  rw [← discard_middle, QuantumChannel.map_comp, map_ofIsometry,
    ← Density.map_comp] at hw
  simp only [Iso.inv_hom_id, Density.map_id] at hw
  linarith [ρ.conditionalEntropy_le_partialTraceRight,
    ρ.conditionalEntropy_le_map_right (QuantumChannel.partialTraceLeft B C)]

end Qudit.Density
