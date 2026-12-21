/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.ResourceTheory.LOCC
public import FQFP.CQM.Qudit.Channel.MeasurePrepare
public import FQFP.CQM.Qudit.State.TensorPower
public import FQFP.CQM.Qudit.Classical.Distribution

/-!
# Preparing separable states by local operations and classical communication

Alice samples a finite label, prepares the corresponding local state and sends the
label to Bob. Bob prepares his factor. Forgetting the label yields the prescribed
mixture of product states, even if the input to the protocol was entangled.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Convexity
open scoped ComplexOrder

namespace Qudit

variable {A B C D : Qudit} {ι : Type*} [Fintype ι]

namespace POVM

/-- A state-independent measurement sampling a classical distribution. -/
def ofDistribution (A : Qudit) (p : StdSimplex ℝ ι) : POVM A ι where
  op i := (p.weights i : ℂ) • (1 : Operator A)
  positive i := LinearMap.isPositive_one.smul_of_nonneg (by exact_mod_cast p.weights_nonneg i)
  sum_op := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, p.total_of_fintype, Complex.ofReal_one, one_smul]

lemma probability_ofDistribution (p : StdSimplex ℝ ι) (ρ : Density A) (i : ι) :
    (ofDistribution A p).probability ρ i = p.weights i := by
  apply Complex.ofReal_injective
  rw [probability_eq_trace, ofDistribution]
  simp only [smul_mul_assoc, one_mul, Density.trace_smul_op]

end POVM

namespace LOCCProtocol

/-- Bob replaces his local state without sending information back to Alice. -/
def prepareBob (A B : Qudit) (σ : Density D) : LOCCProtocol A B A D :=
  .bobMeasure 1 ((POVM.ofDistribution B (.single 0)).measurePrepareInstrument (fun _ => σ))
    (fun _ => .terminal)

/-- Only Bob's system is discarded and prepared anew. -/
lemma toChannel_prepareBob (A B : Qudit) (σ : Density D) :
    (prepareBob A B σ).toChannel =
      (QuantumChannel.id A).tensor (QuantumChannel.replacement B σ) := by
  let M := POVM.ofDistribution B (.single (0 : Fin 1))
  rw [prepareBob, toChannel]
  change ((M.measurePrepareInstrument (fun _ => σ)).tensorLeft (QuantumChannel.id A)).toChannel =
    _
  rw [Instrument.toChannel_tensorLeft]
  exact congrArg ((QuantumChannel.id A).tensor ·) (M.measurePrepare_const σ)

/-- Prepare a finite mixture of product states with one classical message from Alice. -/
def prepareProductMixture (A B : Qudit) (p : StdSimplex ℝ ι)
    (ρ : ι → Density C) (σ : ι → Density D) : LOCCProtocol A B C D :=
  let e := Fintype.equivFin ι
  let M := POVM.ofDistribution A (StdSimplex.mapEquiv e p)
  .aliceMeasure _ (M.measurePrepareInstrument (ρ ∘ e.symm))
    (fun i => prepareBob C B (σ (e.symm i)))

/-- Forgetting the transcript implements replacement by the specified mixture. -/
theorem toChannel_prepareProductMixture (A B : Qudit) (p : StdSimplex ℝ ι)
    (ρ : ι → Density C) (σ : ι → Density D) :
    (prepareProductMixture A B p ρ σ).toChannel = QuantumChannel.replacement (A ⊗ B)
      (Density.mixtureOfDistribution p (fun i => (ρ i).tensor (σ i))) := by
  let e := Fintype.equivFin ι
  let M := POVM.ofDistribution A (StdSimplex.mapEquiv e p)
  let I := M.measurePrepareInstrument (ρ ∘ e.symm)
  rw [prepareProductMixture, toChannel]
  simp only [toChannel_prepareBob]
  apply QuantumChannel.ext
  apply Operator.tensor_ext
  intro X Y
  rw [QuantumChannel.replacement_apply, Operator.trace_tensor]
  change (∑ i, Superoperator.tensor LinearMap.id
      (QuantumChannel.replacement B (σ (e.symm i))).toSuperoperator ∘ₗ
      Superoperator.tensor (I.branch i) LinearMap.id) (Operator.tensor X Y) =
    (X.trace * Y.trace) • ∑ i, (p.weights i : ℂ) • ((ρ i).tensor (σ i)).op
  rw [LinearMap.sum_apply, ← e.symm.sum_comp, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [LinearMap.comp_apply, Superoperator.tensor_apply, LinearMap.id_apply,
    QuantumChannel.replacement_apply, I, POVM.measurePrepareInstrument_branch, M,
    POVM.ofDistribution, StdSimplex.weights_mapEquiv, Function.comp_apply,
    smul_mul_assoc, one_mul, Operator.trace, map_smul, smul_eq_mul, Density.op_tensor,
    Operator.tensor_smul_left, Operator.tensor_smul_right, smul_smul]
  congr 1
  ring

end LOCCProtocol

namespace Density.IsSeparable

variable {ρ : Density (C ⊗ D)} (hρ : ρ.IsSeparable)

include hρ in
/-- Local operations and classical communication can replace any input by a separable state. -/
theorem exists_LOCC_replacement (A B : Qudit) :
    ∃ P : LOCCProtocol A B C D, P.toChannel = QuantumChannel.replacement (A ⊗ B) ρ := by
  obtain ⟨ι, _, w, hw, hs, τ, υ, rfl⟩ := (isSeparable_iff_exists_mixture ρ).mp hρ
  exact ⟨_, LOCCProtocol.toChannel_prepareProductMixture A B (.ofWeights w hw hs) τ υ⟩

include hρ in
/-- With the transcript discarded, a separable state requires no shared resource. -/
theorem exists_LOCC_preparation :
    ∃ P : LOCCProtocol (𝟙_ Qudit) (𝟙_ Qudit) C D,
      P.toChannel.map (tensorUnit.tensor tensorUnit) = ρ := by
  obtain ⟨P, hp⟩ := hρ.exists_LOCC_replacement (𝟙_ Qudit) (𝟙_ Qudit)
  exact ⟨P, by rw [hp, QuantumChannel.map_replacement]⟩

end Density.IsSeparable

end Qudit
