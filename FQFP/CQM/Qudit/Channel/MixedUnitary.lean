/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/RandomUnitaryChannel.lean: IsUnital, IsRandomUnitary,
isUnital_of_isRandomUnitary and isRandomUnitary_comp. We use equality of bundled
channels and the existing randomUnitaryOfDistribution construction.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Majorization
public import FQFP.CQM.Qudit.Classical.Distribution
import FQFP.CQM.Qudit.Measurement.POVM

/-! # Unital and random unitary channels

Unitality is stated on the identity operator, so it makes sense in dimension zero.
A single finite distribution must implement the channel on every input. In the
majorization criterion the distribution may instead depend on the pair of states.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Convexity

namespace Qudit

variable {H K : Qudit}

namespace QuantumChannel

/-- A channel preserving the identity operator. -/
def IsUnital (Φ : QuantumChannel H H) : Prop := Φ.toSuperoperator 1 = 1

/-- Existence of a finite mixture of unitary conjugations realizing the whole channel. -/
def IsRandomUnitary (Φ : QuantumChannel H H) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : StdSimplex ℝ ι) (U : ι → unitary (Operator H)),
    Φ = randomUnitaryOfDistribution p U

/-- A decomposition can be supplied on a finite alphabet in any universe. -/
theorem isRandomUnitary_randomUnitaryOfDistribution {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ ι) (U : ι → unitary (Operator H)) :
    (randomUnitaryOfDistribution p U).IsRandomUnitary := by
  let e := Fintype.equivFin ι
  refine ⟨_, inferInstance, StdSimplex.mapEquiv e p, U ∘ e.symm, ?_⟩
  apply QuantumChannel.ext
  rw [toSuperoperator_randomUnitaryOfDistribution, toSuperoperator_randomUnitaryOfDistribution]
  simp only [StdSimplex.weights_mapEquiv, Function.comp_apply]
  exact (Equiv.sum_comp e.symm (fun i => (p.weights i : ℂ) •
    (ofUnitary (U i)).toSuperoperator)).symm

/-- Deterministic unitary evolution is a one-point mixture. -/
theorem isRandomUnitary_ofUnitary (U : unitary (Operator H)) : (ofUnitary U).IsRandomUnitary := by
  refine ⟨Unit, inferInstance, .uniform Unit, fun _ => U, ?_⟩
  apply QuantumChannel.ext
  simp [toSuperoperator_randomUnitaryOfDistribution]

variable {Φ Ψ : QuantumChannel H H}

/-- Finite unitary mixtures preserve the identity. -/
theorem IsRandomUnitary.isUnital (h : Φ.IsRandomUnitary) : Φ.IsUnital := by
  obtain ⟨ι, _, p, U, rfl⟩ := h
  have he (i : ι) : (ofUnitary (U i)).toSuperoperator 1 = 1 := by
    change (U i).val * 1 * star (U i).val = 1
    rw [mul_one, Unitary.mul_star_self_of_mem (U i).property]
  rw [IsUnital, toSuperoperator_randomUnitaryOfDistribution, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, he, ← Finset.sum_smul, ← Complex.ofReal_sum,
    p.total_of_fintype, Complex.ofReal_one, one_smul]

/-- A unital channel fixes the normalized identity whenever it exists. -/
theorem IsUnital.map_maximallyMixed (h : Φ.IsUnital) (hn : Module.finrank ℂ H.state ≠ 0) :
    Φ.map (Density.maximallyMixed H hn) = Density.maximallyMixed H hn := by
  apply Density.ext
  rw [op_map, Density.op_maximallyMixed, map_smul, h]

/-- Sequential composition preserves unitality. -/
theorem IsUnital.comp (h : Φ.IsUnital) (g : Ψ.IsUnital) : (Φ.comp Ψ).IsUnital := by
  change Φ.toSuperoperator (Ψ.toSuperoperator 1) = 1
  rw [g, h]

/-- In a sequence the later unitary multiplies on the left. -/
theorem IsRandomUnitary.comp (h : Φ.IsRandomUnitary) (g : Ψ.IsRandomUnitary) :
    (Φ.comp Ψ).IsRandomUnitary := by
  obtain ⟨ι, _, p, U, rfl⟩ := h
  obtain ⟨κ, _, q, V, rfl⟩ := g
  refine ⟨ι × κ, inferInstance, p.prod q, fun x => U x.1 * V x.2, ?_⟩
  apply QuantumChannel.ext
  rw [toSuperoperator_comp_randomUnitaryOfDistribution,
    toSuperoperator_randomUnitaryOfDistribution, Fintype.sum_prod_type]
  rfl

private theorem tensor_one :
    Operator.tensor (1 : Operator H) (1 : Operator K) = 1 :=
  map_one (Operator.tensorOneHom H K)

/-- Parallel composition preserves unitality on the full joint system. -/
theorem IsUnital.tensor {Ξ : QuantumChannel K K} (h : Φ.IsUnital) (g : Ξ.IsUnital) :
    (Φ.tensor Ξ).IsUnital := by
  change (Φ.toSuperoperator.tensor Ξ.toSuperoperator) 1 = 1
  rw [← tensor_one, Superoperator.tensor_apply, h, g]

private def tensorUnitary (U : unitary (Operator H)) (V : unitary (Operator K)) :
    unitary (Operator (H ⊗ K)) :=
  ⟨Operator.tensor U.val V.val, by
    have hs : star (Operator.tensor U.val V.val) = Operator.tensor (star U.val) (star V.val) :=
      Operator.adjoint_tensor _ _
    rw [Unitary.mem_iff, hs, Operator.tensor_mul_tensor, Operator.tensor_mul_tensor,
      U.property.1, V.property.1, U.property.2, V.property.2, tensor_one]
    exact ⟨rfl, rfl⟩⟩

/-- Independent finite mixtures give a single random unitary channel on a joint input,
including entangled states. -/
theorem IsRandomUnitary.tensor {Ξ : QuantumChannel K K} (h : Φ.IsRandomUnitary)
    (g : Ξ.IsRandomUnitary) : (Φ.tensor Ξ).IsRandomUnitary := by
  obtain ⟨ι, _, p, U, rfl⟩ := h
  obtain ⟨κ, _, q, V, rfl⟩ := g
  refine ⟨ι × κ, inferInstance, p.prod q, fun x => tensorUnitary (U x.1) (V x.2), ?_⟩
  apply QuantumChannel.ext
  change Superoperator.tensor (randomUnitaryOfDistribution p U).toSuperoperator
    (randomUnitaryOfDistribution q V).toSuperoperator = _
  simp only [toSuperoperator_randomUnitaryOfDistribution, Superoperator.tensor_sum_left]
  simp only [Superoperator.tensor_sum_right, Fintype.sum_prod_type, StdSimplex.weights_prod,
    Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← Superoperator.tensorBilinear_apply, LinearMap.map_smul₂, map_smul,
    smul_smul]
  exact congrArg (_ • ·) (Superoperator.conjugate_tensor (U i).val (V j).val).symm

/-- Measuring the images of the input eigenbasis in the output eigenbasis gives a
doubly stochastic matrix. Trace preservation supplies the column sums and unitality
supplies the row sums. This compares one state pair at a time. -/
theorem IsUnital.majorize_map (h : Φ.IsUnital) (ρ : Density H) : (Φ.map ρ).Majorize ρ := by
  let b := (Φ.map ρ).eigenbasis
  let σ := fun j => Φ.map (Density.pure (UnitState.ofBasis ρ.eigenbasis j))
  let D := Matrix.of fun i j => (POVM.ofBasis b).probability (σ j) i
  have hD : D ∈ doublyStochastic ℝ _ := by
    refine mem_doublyStochastic_iff_sum.mpr
      ⟨fun i j => (POVM.ofBasis b).probability_nonneg (σ j) i, ?_,
        fun j => (POVM.ofBasis b).sum_probability (σ j)⟩
    intro i
    have hs : ∑ j, (σ j).op = 1 := by
      change ∑ j, Φ.toSuperoperator ((POVM.ofBasis ρ.eigenbasis).op j) = 1
      rw [← map_sum, POVM.sum_op, h]
    simp only [D, Matrix.of_apply, POVM.probability_ofBasis, ← Complex.re_sum,
      ← inner_sum, ← LinearMap.sum_apply, hs, one_apply_eq_self,
      OrthonormalBasis.inner_eq_one, Complex.one_re]
  refine majorize_iff_exists_doublyStochastic.mpr ⟨D, hD, ?_⟩
  funext i
  have he : (Φ.map ρ).op = ∑ j, (ρ.eigenvalue j : ℂ) • (σ j).op := by
    rw [op_map, ρ.op_eq_sum_eigenvalue_smul_outer, map_sum]
    simp only [map_smul]
    rfl
  symm
  calc
    _ = (inner ℂ (b i) ((Φ.map ρ).op (b i))).re := by
      simp only [b, Density.apply_eigenbasis, inner_smul_right, OrthonormalBasis.inner_eq_one,
        mul_one, Complex.ofReal_re]
    _ = _ := by
      simp only [he, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
        Complex.re_sum, Complex.re_ofReal_mul, Matrix.mulVec, dotProduct, D, Matrix.of_apply,
        POVM.probability_ofBasis, mul_comm]

/-- The output spectrum is majorized by the input spectrum. -/
theorem IsRandomUnitary.majorize_map (h : Φ.IsRandomUnitary) (ρ : Density H) :
    (Φ.map ρ).Majorize ρ :=
  h.isUnital.majorize_map ρ

end QuantumChannel

/-- State conversion by a random unitary channel, without exposing a chosen ensemble. -/
theorem Density.majorize_iff_exists_isRandomUnitary (ρ σ : Density H) :
    ρ.Majorize σ ↔ ∃ Φ : QuantumChannel H H, Φ.IsRandomUnitary ∧ Φ.map σ = ρ := by
  constructor
  · intro h
    obtain ⟨ι, _, p, U, rfl⟩ := (majorize_iff_exists_randomUnitary ρ σ).mp h
    exact ⟨_, QuantumChannel.isRandomUnitary_randomUnitaryOfDistribution p U, rfl⟩
  · rintro ⟨Φ, h, rfl⟩
    exact h.majorize_map σ

end Qudit
