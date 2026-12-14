/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/MeasurementReindex.lean: relabel outcomes and conditional states.
AxQM/Postulates/API/DeferredMeasurementReindex.lean: commute evolution through a branch.
AxQM/Core/QtowerPermMeasurement.lean: specialize to a permutation of basis vectors.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.Luders

/-! # Deferring channels past measurements with classical relabelling -/

@[expose] public noncomputable section

open CategoryTheory DaggerCategory

namespace Qudit

variable {H K L R : Qudit} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Relabel the effects without choosing any state-update rule. -/
def POVM.reindex (M : POVM H ι) (e : κ ≃ ι) : POVM H κ where
  op i := M.op (e i)
  positive i := M.positive (e i)
  sum_op := (Equiv.sum_comp e M.op).trans M.sum_op

lemma POVM.probability_reindex (M : POVM H ι) (e : κ ≃ ι) (ρ : Density H) (i : κ) :
    (M.reindex e).probability ρ i = M.probability ρ (e i) := rfl

namespace Instrument

/-- Change outcome names, retaining each completely positive operation. -/
def reindex (I : Instrument H K ι) (e : κ ≃ ι) : Instrument H K κ where
  operation i := I.operation (e i)
  tracePreserving := by
    rw [Equiv.sum_comp e I.branch]
    exact I.tracePreserving

lemma branch_reindex (I : Instrument H K ι) (e : κ ≃ ι) (i : κ) :
    (I.reindex e).branch i = I.branch (e i) := rfl

lemma probability_reindex (I : Instrument H K ι) (e : κ ≃ ι) (ρ : Density H) (i : κ) :
    (I.reindex e).probability ρ i = I.probability ρ (e i) := rfl

lemma conditional_reindex (I : Instrument H K ι) (e : κ ≃ ι) (ρ : Density H) (i : κ)
    (hp : 0 < I.probability ρ (e i)) :
    (I.reindex e).conditional ρ i hp = I.conditional ρ (e i) hp := rfl

/-- The branch identity for moving a channel through an instrument. The new
measurement can act on a different space and the continuation can depend on the result. -/
def Defers (I : Instrument H K ι) (Φ : QuantumChannel L H) (J : Instrument L R κ)
    (e : ι ≃ κ) (Ψ : ι → QuantumChannel R K) : Prop :=
  ∀ i A, I.branch i (Φ.toSuperoperator A) = (Ψ i).toSuperoperator (J.branch (e i) A)

namespace Defers

variable {I : Instrument H K ι} {Φ : QuantumChannel L H} {J : Instrument L R κ}
  {e : ι ≃ κ} {Ψ : ι → QuantumChannel R K}

/-- The new continuation acts on the relabelled, unnormalized branch. -/
lemma branch (h : I.Defers Φ J e Ψ) (i : ι) (A : Operator L) :
    I.branch i (Φ.toSuperoperator A) = ((J.reindex e).postprocess Ψ).branch i A :=
  h i A

/-- The continuation preserves the branch probability, including impossible outcomes. -/
lemma probability (h : I.Defers Φ J e Ψ) (ρ : Density L) (i : ι) :
    I.probability (Φ.map ρ) i = J.probability ρ (e i) := by
  unfold Instrument.probability
  rw [QuantumChannel.op_map, h i, (Ψ i).tracePreserving]

/-- The normalized conditional state is transported by the continuation. -/
lemma conditional (h : I.Defers Φ J e Ψ) (ρ : Density L) (i : ι)
    (hp : 0 < J.probability ρ (e i)) :
    I.conditional (Φ.map ρ) i (by rwa [h.probability]) =
      (Ψ i).map (J.conditional ρ (e i) hp) := by
  apply Density.ext
  simp only [op_conditional, h.probability, QuantumChannel.op_map, map_smul, h i]

/-- Deferrals compose in circuit order. The second label selects the first continuation. -/
lemma comp {M N : Qudit} {ν : Type*} [Fintype ν] {Γ : QuantumChannel M L}
    {B : Instrument M N ν} {f : κ ≃ ν} {Δ : κ → QuantumChannel N R}
    (h : I.Defers Φ J e Ψ) (g : J.Defers Γ B f Δ) :
    I.Defers (Φ.comp Γ) B (e.trans f) (fun i => (Ψ i).comp (Δ (e i))) := by
  intro i A
  exact (h i _).trans (congrArg (Ψ i).toSuperoperator (g (e i) A))

end Defers
end Instrument

/-- A basis permutation before readout only permutes the label and the collapsed state. -/
theorem POVM.defers_ofBasis (b : OrthonormalBasis ι ℂ H.state)
    (c : OrthonormalBasis κ ℂ K.state) (U : K ⟶ H) [IsIsometry U]
    (e : ι ≃ κ) (hu : ∀ i, U.hom (c (e i)) = b i) :
    (ofBasis b).luders.Defers (.ofIsometry U) (ofBasis c).luders e
      (fun _ => .ofIsometry U) := by
  intro i A
  rw [luders_ofBasis_branch, luders_ofBasis_branch, ← hu, map_smul]
  change inner ℂ _ (U.hom (A (U.hom.adjoint (U.hom _)))) • _ =
    _ • (U.hom ∘ₗ Operator.outer _ _ ∘ₗ U.hom.adjoint)
  rw [hom_adjoint_apply_of_isIsometry, inner_map_map_of_isIsometry,
    Operator.comp_outer_comp_adjoint]

end Qudit
