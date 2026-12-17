/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for the one-shot block and the repeat-until-success triple.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Gate/RUSBlock.lean
Qhl/Examples/RUSTriple.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Circuit.HeraldedBlock
public import FQFP.QuantumProgram.Logic.PrimitiveRules
import FQFP.CQM.Qudit.Channel.Process.Dual

/-!
# Effects of a heralded ancilla measurement
-/

@[expose] public section

open CategoryTheory MonoidalCategory DaggerCategory Qudit
open scoped TensorProduct ENNReal NNReal

namespace QuantumProgram.RepeatUntilSuccess

noncomputable section

/-- The precondition observes the data projector and accepts any ancilla state. -/
def dataEffect (ψ : UnitState Qubit) : Set.Icc (0 : Operator Memory) 1 :=
  let E := pureEffect ψ
  ⟨Operator.oneTensorHom Qubit Qubit E.val, LinearMap.nonneg_iff_isPositive.mpr
    (Operator.isPositive_tensor LinearMap.isPositive_one (Density.pure ψ).positive), by
    change Operator.oneTensorHom Qubit Qubit E.val ≤ 1
    rw [← map_one (Operator.oneTensorHom Qubit Qubit), ← sub_nonneg, ← map_sub]
    exact LinearMap.nonneg_iff_isPositive.mpr
      (Operator.isPositive_tensor LinearMap.isPositive_one (LinearMap.le_def.mp E.property.2))⟩

/-- The target data projector in the successful ancilla sector. -/
def targetEffect (V : Qubit ⟶ Qubit) [IsUnitary V] (ψ : UnitState Qubit) :
    Set.Icc (0 : Operator Memory) 1 :=
  pureEffect ((UnitState.ofBasis (ZBasis 2) 0).tensor (ψ.map V))

/-- The dual of reset, a heralded circuit and ancilla readout acts on the reduced data.
Each branch effect is pulled back along its outcome map and weighted by its probability. -/
theorem reset_measure_effect (U : UnitaryProgram Memory) (f : Fin 2 → (Qubit ⟶ Memory))
    (p : Fin 2 → ℂ) (h : ∀ i ρ, measurement.branch i
      (U.toChannel.toSuperoperator (reset.toSuperoperator ρ)) =
        p i • Superoperator.conjugate (f i).hom (Operator.partialTraceLeft ρ))
    (E : Fin 2 → Set.Icc (0 : Operator Memory) 1) :
    (channelEffect reset (channelEffect U.toChannel (instrumentEffect measurement E)) :
      Operator Memory) = Operator.oneTensorHom Qubit Qubit
        (∑ i, p i • Superoperator.conjugate (f i).hom.adjoint (E i)) := by
  apply Operator.ext_trace
  intro ρ
  simp only [channelEffect, QuantumChannel.pullbackEffect, instrumentEffect, CPMap.trace_dual]
  change ((∑ i, (measurement.branchCPMap i).dual.toSuperoperator (E i)) *
    U.toChannel.toSuperoperator (reset.toSuperoperator ρ)).trace =
      LinearMap.trace ℂ Memory.state (TensorProduct.map LinearMap.id _ * ρ)
  apply Eq.trans _ (LinearMap.trace_mul_partialTraceLeft ρ _)
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Operator.trace, map_sum, smul_mul_assoc, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine ((measurement.branchCPMap i).trace_dual _ _).trans ?_
  change ((E i : Operator Memory) * measurement.branch i
    (U.toChannel.toSuperoperator (reset.toSuperoperator ρ))).trace = _
  rw [h, mul_smul_comm, Operator.trace, map_smul]
  exact congrArg (p i * ·) (Superoperator.trace_conjugate_adjoint _ _ _).symm

/-- The data effect measures the reduced input. -/
theorem expectation_dataEffect {S : Type*} (s : CQState S Memory) (ψ : UnitState Qubit) :
    s.expectation (dataEffect ψ) =
      (s.map (QuantumChannel.partialTraceLeft Qubit Qubit)).expectation (Density.pure ψ).op :=
  congrArg Complex.re (LinearMap.trace_mul_partialTraceLeft s.op (Density.pure ψ).op).symm

/-- The successful output isometry pulls the desired projector back to the input projector. -/
theorem pull_targetEffect (V : Qubit ⟶ Qubit) [IsUnitary V] (ψ : UnitState Qubit) :
    Superoperator.conjugate (outputMap V 0).hom.adjoint (targetEffect V ψ) =
      (Density.pure ψ).op := by
  let f := outputMap V 0
  change Superoperator.conjugate f.hom.adjoint (Operator.outer (f.hom ψ) (f.hom ψ)) = _
  rw [Superoperator.conjugate_outer, hom_adjoint_apply_of_isIsometry]
  rfl

/-- In the retry sector the data effect pulls back to the original data projector. -/
theorem pull_dataEffect (V : Qubit ⟶ Qubit) (ψ : UnitState Qubit) :
    Superoperator.conjugate (outputMap V 1).hom.adjoint (dataEffect ψ) =
      (Density.pure ψ).op := by
  let f := insert 1
  let E := (Density.pure ψ).op
  ext x : 1
  change f.hom.adjoint (Operator.tensor 1 E (f.hom.adjoint.adjoint x)) = E x
  rw [LinearMap.adjoint_adjoint]
  exact hom_adjoint_apply_of_isIsometry f (E x)

/-- The data projector has expectation one with any normalized ancilla and the specified data. -/
theorem expectation_dataEffect_tensor {S : Type*} (σ : S) (ρ : Density Qubit)
    (ψ : UnitState Qubit) :
    let input := ρ.tensor (Density.pure ψ)
    (CQState.mk σ input.op input.positive).expectation (dataEffect ψ) = 1 := by
  dsimp only
  rw [expectation_dataEffect]
  change ((Density.pure ψ).op * (ρ.tensor (Density.pure ψ)).partialTraceLeft.op).trace.re = 1
  rw [Density.partialTraceLeft_tensor, Density.pure_mul_self, Density.trace_one, Complex.one_re]

end

end QuantumProgram.RepeatUntilSuccess
