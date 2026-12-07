/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for the two ancilla branches of a heralded gate.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Gate/HeraldedBlock.lean
Qhl/Gate/RUSBlock.lean (reset, ancilla measurement, and branch isometries)

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Circuit.Unitary
public import FQFP.CQM.Qudit.Measurement.Instrument

/-!
# Ancilla measurement and the two branches of a heralded gate
-/

@[expose] public section

open CategoryTheory MonoidalCategory DaggerCategory Qudit
open scoped TensorProduct ENNReal NNReal

namespace QuantumProgram.RepeatUntilSuccess

noncomputable section

/-- The ancilla followed by the data qubit. -/
abbrev Memory := Qubit ⊗ Qubit

/-- The computational basis ket of the ancilla. -/
abbrev ket (i : Fin 2) := ZBasis 2 i

/-- Project onto an ancilla outcome. -/
def proj (i : Fin 2) : Operator Qubit := Operator.outer (ket i) (ket i)

private theorem proj_basis (i j : Fin 2) :
    proj i (ket j) = if i = j then ket i else 0 := by
  simp [proj, Operator.outer_apply, ket, OrthonormalBasis.inner_eq_ite, ite_smul]

private theorem proj_adjoint (i : Fin 2) : (proj i).adjoint = proj i := Operator.adjoint_outer ..

/-- Inserting an ancilla basis state leaves the data untouched. -/
def insert (i : Fin 2) : Qubit ⟶ Memory :=
  ofLinearIsometry (H := Qubit) (K := Memory)
    ⟨TensorProduct.mk ℂ Qubit.state Qubit.state (ket i), fun x => by
      change ‖ket i ⊗ₜ[ℂ] x‖ = ‖x‖
      simp [ket, TensorProduct.norm_tmul]⟩

instance (i : Fin 2) : IsIsometry (insert i) := by unfold insert; infer_instance

/-- Erase the ancilla by partial trace and reinsert the zero ket. -/
def reset : QuantumChannel Memory Memory :=
  (QuantumChannel.ofIsometry (insert 0)).comp (QuantumChannel.partialTraceLeft Qubit Qubit)

/-- The two possible ancilla projectors tensored with the data identity. -/
def selectAncilla (i : Fin 2) : Operator Memory := Operator.tensor (proj i) 1

/-- The ancilla projector selects exactly its basis sector. -/
theorem select_basis (i j : Fin 2) (x : Qubit.state) :
    selectAncilla i (ket j ⊗ₜ[ℂ] x) = if i = j then ket j ⊗ₜ[ℂ] x else 0 := by
  by_cases h : i = j <;> simp [selectAncilla, proj_basis, h]

/-- Computational-basis measurement retaining both qubits and the unnormalized branch weights. -/
def measurement : Instrument Memory Memory (Fin 2) :=
  Instrument.ofOperators selectAncilla (by
    have adj (i : Fin 2) : (selectAncilla i).adjoint = selectAncilla i := by
      unfold selectAncilla Operator.tensor
      rw [TensorProduct.adjoint_map, proj_adjoint, LinearMap.adjoint_one]
    rw [Fin.sum_univ_two, adj, adj]
    apply ((ZBasis 2).tensorProduct (ZBasis 2)).toBasis.ext
    rintro ⟨i, j⟩
    simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.tensorProduct_apply]
    change selectAncilla 0 (selectAncilla 0 (ket i ⊗ₜ[ℂ] ket j)) +
      selectAncilla 1 (selectAncilla 1 (ket i ⊗ₜ[ℂ] ket j)) = ket i ⊗ₜ[ℂ] ket j
    fin_cases i <;> simp [select_basis])

/-- After the reset, each measured branch acts on the reduced data by this isometry. -/
def outputMap (V : Qubit ⟶ Qubit) (i : Fin 2) : Qubit ⟶ Memory :=
  if i = 0 then V ≫ insert 0 else insert 1

instance (V : Qubit ⟶ Qubit) [IsUnitary V] (i : Fin 2) : IsIsometry (outputMap V i) := by
  unfold outputMap
  split <;> infer_instance

/-- A scalar multiple of an outcome isometry contributes its squared modulus after reset. -/
theorem branch_after_reset_of_select (U : UnitaryProgram Memory) (i : Fin 2)
    (f : Qubit ⟶ Memory) (c : ℂ)
    (h : selectAncilla i ∘ₗ U.denoteHom.hom ∘ₗ (insert 0).hom = c • f.hom)
    (A : Operator Memory) :
    measurement.branch i (U.toChannel.toSuperoperator (reset.toSuperoperator A)) =
      (‖c‖ ^ 2 : ℂ) • Superoperator.conjugate f.hom (Operator.partialTraceLeft A) := by
  let ρ := Operator.partialTraceLeft A
  change Superoperator.conjugate (selectAncilla i)
    (Superoperator.conjugate U.denoteHom.hom (Superoperator.conjugate (insert 0).hom ρ)) = _
  change (Superoperator.conjugate (selectAncilla i) ∘ₗ
    (Superoperator.conjugate U.denoteHom.hom ∘ₗ
      Superoperator.conjugate (insert 0).hom)) ρ = _
  rw [← Superoperator.conjugate_comp, ← Superoperator.conjugate_comp, h]
  simp only [Superoperator.conjugate_apply, map_smulₛₗ,
    LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, Complex.conj_mul', ρ]

end

end QuantumProgram.RepeatUntilSuccess

namespace QuantumProgram

open RepeatUntilSuccess (Memory outputMap selectAncilla measurement reset)

/-- Outcome zero applies the target and outcome one preserves the input data. -/
structure HeraldedBlock (W : UnitaryProgram Memory) (V : Qubit ⟶ Qubit) (α β : ℂ) : Prop where
  /-- Coherent action before measuring the ancilla. -/
  decomp (x : Qubit.state) : W.denoteHom.hom ((RepeatUntilSuccess.insert 0).hom x) =
    α • (ZBasis 2 0 ⊗ₜ[ℂ] V.hom x) + β • (ZBasis 2 1 ⊗ₜ[ℂ] x)

namespace HeraldedBlock

variable {W : UnitaryProgram Memory} {V : Qubit ⟶ Qubit} {α β : ℂ}

/-- The two branch probabilities sum to one by unitarity of the block and target. -/
theorem prob_add [IsUnitary V] (h : HeraldedBlock W V α β) : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
  have he := congrArg (fun y => ‖y‖ ^ 2) (h.decomp (ZBasis 2 0))
  simp only [pow_two] at he ⊢
  rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (𝕜 := ℂ) (by
    simp [inner_smul_left, inner_smul_right,
      TensorProduct.inner_tmul ℂ (ZBasis 2 0) (ZBasis 2 1)
        (V.hom (ZBasis 2 0)) (ZBasis 2 0)])] at he
  simpa [norm_smul, TensorProduct.norm_tmul (𝕜 := ℂ) (ZBasis 2 0) (V.hom (ZBasis 2 0)),
    TensorProduct.norm_tmul (𝕜 := ℂ) (ZBasis 2 1) (ZBasis 2 0)] using he.symm

/-- The Born weight of a retry as a probability in the unit interval. -/
noncomputable def retryProb [IsUnitary V] (h : HeraldedBlock W V α β) : Set.Icc (0 : ℝ) 1 :=
  ⟨‖β‖ ^ 2, sq_nonneg _, by linarith only [h.prob_add, sq_nonneg ‖α‖]⟩

/-- The measured branch on any input operator, including inputs correlated with the ancilla. -/
theorem branch_after_reset (h : HeraldedBlock W V α β) (i : Fin 2) (A : Operator Memory) :
    measurement.branch i (W.toChannel.toSuperoperator (reset.toSuperoperator A)) =
      ((if i = 0 then ‖α‖ ^ 2 else ‖β‖ ^ 2 : ℝ) : ℂ) •
        Superoperator.conjugate (outputMap V i).hom (Operator.partialTraceLeft A) := by
  let c := if i = 0 then α else β
  have hs : selectAncilla i ∘ₗ W.denoteHom.hom ∘ₗ (RepeatUntilSuccess.insert 0).hom =
      c • (outputMap V i).hom := by
    ext x : 1
    simp only [LinearMap.comp_apply, h.decomp, map_smul, map_add, RepeatUntilSuccess.select_basis]
    fin_cases i <;> simp [c, outputMap] <;> rfl
  rw [RepeatUntilSuccess.branch_after_reset_of_select _ _ _ _ hs, ← Complex.ofReal_pow]
  fin_cases i <;> rfl

end HeraldedBlock

end QuantumProgram
