/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/DeferredCascadeMeasurement.lean, op_comp_cascade_of_comm.
Defers.bindSigma and Defers.bind generalize the cascade argument to adaptive CP instruments.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.Adaptive

/-! # Deferral through adaptive and parallel measurements -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Qudit.Instrument

variable {H K L R H' K' L' R' : Qudit} {ι κ α β : Type*}
  [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

/-- Run two instruments in parallel, retaining the ordered outcome pair. -/
def tensor (I : Instrument H K ι) (J : Instrument H' K' α) :
    Instrument (H ⊗ H') (K ⊗ K') (ι × α) where
  operation p := (I.operation p.1).tensor (J.operation p.2)
  tracePreserving := by
    simp only [Fintype.sum_prod_type, CPMap.tensor, ← Superoperator.tensor_sum_right,
      ← Superoperator.tensor_sum_left]
    exact I.tracePreserving.tensor J.tracePreserving

namespace Defers

variable {I : Instrument H K ι} {J : Instrument L R κ} {Φ : QuantumChannel L H}
  {e : ι ≃ κ} {Ψ : ι → QuantumChannel R K}

/-- Relabel the two experiments independently, transporting the outcome correspondence. -/
lemma reindex (h : I.Defers Φ J e Ψ) (a : α ≃ ι) (b : β ≃ κ) :
    (I.reindex a).Defers Φ (J.reindex b) ((a.trans e).trans b.symm) (Ψ ∘ a) := by
  intro i A
  simp only [branch_reindex, Equiv.trans_apply, Equiv.apply_symm_apply, Function.comp_apply]
  exact h (a i) A

/-- Defer through a second instrument selected by the first outcome. Both outcome
alphabets may vary with the first outcome. No positivity assumption is needed. -/
lemma bindSigma {σ : ι → Type*} {τ : κ → Type*} [∀ i, Fintype (σ i)] [∀ k, Fintype (τ k)]
    {F : (i : ι) → Instrument K K' (σ i)} {G : (k : κ) → Instrument R R' (τ k)}
    {f : (i : ι) → σ i ≃ τ (e i)} {Δ : (i : ι) → σ i → QuantumChannel R' K'}
    (h : I.Defers Φ J e Ψ) (g : ∀ i, (F i).Defers (Ψ i) (G (e i)) (f i) (Δ i)) :
    (I.bindSigma F).Defers Φ (J.bindSigma G) (Equiv.sigmaCongr e f)
      (fun p => Δ p.1 p.2) := by
  rintro ⟨i, j⟩ A
  rw [branch_bindSigma, h i]
  exact g i j _

/-- Fixed-alphabet version with ordinary pairs of labels. -/
lemma bind {F : ι → Instrument K K' α} {G : κ → Instrument R R' β}
    {f : ι → α ≃ β} {Δ : ι → α → QuantumChannel R' K'}
    (h : I.Defers Φ J e Ψ) (g : ∀ i, (F i).Defers (Ψ i) (G (e i)) (f i) (Δ i)) :
    (I.bind F).Defers Φ (J.bind G)
      ((Equiv.prodCongrRight f).trans (e.prodCongr (Equiv.refl β)))
      (fun p => Δ p.1 p.2) := by
  rintro ⟨i, j⟩ A
  exact h.bindSigma (F := F) (G := G) g ⟨i, j⟩ A

/-- Parallel deferrals act on arbitrary joint inputs, including entangled states. -/
lemma tensor {I' : Instrument H' K' α} {J' : Instrument L' R' β}
    {Φ' : QuantumChannel L' H'} {e' : α ≃ β} {Ψ' : α → QuantumChannel R' K'}
    (h : I.Defers Φ J e Ψ) (g : I'.Defers Φ' J' e' Ψ') :
    (I.tensor I').Defers (Φ.tensor Φ') (J.tensor J') (e.prodCongr e')
      (fun p => (Ψ p.1).tensor (Ψ' p.2)) := by
  rintro ⟨i, j⟩
  suffices (I.branch i).tensor (I'.branch j) ∘ₗ
      Φ.toSuperoperator.tensor Φ'.toSuperoperator =
      (Ψ i).toSuperoperator.tensor (Ψ' j).toSuperoperator ∘ₗ
        (J.branch (e i)).tensor (J'.branch (e' j)) from LinearMap.congr_fun this
  apply Operator.tensor_ext
  intro A B
  simp only [LinearMap.comp_apply, Superoperator.tensor_apply, h i, g j]

end Defers
end Qudit.Instrument
