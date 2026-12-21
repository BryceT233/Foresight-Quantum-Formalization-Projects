/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.ResourceTheory.LOCC

/-!
# Local instruments preserve separability

Conditioning reweights a classical mixture by the likelihood of the outcome.
Consequently any local protocol preserves separability on each possible path
as well as on the unread output. This also covers postselection.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace Qudit

variable {A B C D : Qudit} {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace Instrument

/-- The probability of an outcome on a mixture averages the component probabilities. -/
lemma probability_mix_ensemble (I : Instrument A B ι) (e : Ensemble A κ) (i : ι) :
    I.probability e.mix i = ∑ j, e.weight j * I.probability (e.state j) i := by
  simp only [probability, Ensemble.op_mix, Operator.trace, map_sum, map_smul, smul_eq_mul,
    Complex.re_sum, Complex.re_ofReal_mul]

/-- A convex constraint on conditional outputs extends from the components of a
mixture to the mixture itself. The posterior weights are proportional to the prior
weights times the outcome probabilities. -/
lemma conditional_mix_mem (I : Instrument A B ι) (e : Ensemble A κ) (i : ι)
    (hi : 0 < I.probability e.mix i) {s : Set (Operator B)} (hs : Convex ℝ s)
    (h : ∀ j (hj : 0 < I.probability (e.state j) i), (I.conditional (e.state j) i hj).op ∈ s) :
    (I.conditional e.mix i hi).op ∈ s := by
  let p := I.probability e.mix i
  let w j := e.weight j * I.probability (e.state j) i / p
  have hw j : 0 ≤ w j := div_nonneg
    (mul_nonneg (e.weight_nonneg j) (I.probability_nonneg _ _)) hi.le
  have hsum : ∑ j, w j = 1 := by
    unfold w
    rw [← Finset.sum_div, ← I.probability_mix_ensemble, div_self hi.ne']
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have hk' : 0 < I.probability (e.state k) i := by
    apply (I.probability_nonneg _ _).lt_of_ne
    intro he
    exact hk (by simp [w, ← he])
  let σ := I.conditional (e.state k) i hk'
  let t j := ((I.outputEnsemble (e.state j) σ).state i).op
  have ht j : t j ∈ s := by
    change (if hj : 0 < I.probability (e.state j) i then I.conditional (e.state j) i hj
      else σ).op ∈ s
    split
    · exact h _ _
    · exact h k hk'
  suffices (I.conditional e.mix i hi).op = ∑ j, w j • t j by
    rw [this]
    exact hs.sum_mem (fun j _ => hw j) hsum (fun j _ => ht j)
  rw [I.op_conditional, e.op_mix, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : (I.probability (e.state j) i : ℂ) • t j = I.branch i (e.state j).op :=
    I.weight_smul_outputEnsemble _ _ _
  rw [map_smul, ← he, RCLike.real_smul_eq_coe_smul (K := ℂ) (w j)]
  simp only [w, p, RCLike.ofReal_inv, RCLike.ofReal_mul, smul_smul, div_eq_inv_mul]
  rfl

/-- Adjoining a channel on the right leaves the left outcome probability unchanged
on product inputs. -/
lemma probability_tensorRight (I : Instrument A C ι) (Φ : QuantumChannel B D)
    (ρ : Density A) (σ : Density B) (i : ι) :
    (I.tensorRight Φ).probability (ρ.tensor σ) i = I.probability ρ i := by
  change (Superoperator.tensor (I.branch i) Φ.toSuperoperator
    (Operator.tensor ρ.op σ.op)).trace.re = (I.branch i ρ.op).trace.re
  rw [Superoperator.tensor_apply, Operator.trace_tensor, Φ.tracePreserving, σ.trace_one, mul_one]

/-- Adjoining a channel on the left leaves the right outcome probability unchanged
on product inputs. -/
lemma probability_tensorLeft (I : Instrument B D ι) (Φ : QuantumChannel A C)
    (ρ : Density A) (σ : Density B) (i : ι) :
    (I.tensorLeft Φ).probability (ρ.tensor σ) i = I.probability σ i := by
  change (Superoperator.tensor Φ.toSuperoperator (I.branch i)
    (Operator.tensor ρ.op σ.op)).trace.re = (I.branch i σ.op).trace.re
  rw [Superoperator.tensor_apply, Operator.trace_tensor, Φ.tracePreserving, ρ.trace_one, one_mul]

/-- A left measurement on a product input updates only the left factor. -/
lemma conditional_tensorRight (I : Instrument A C ι) (Φ : QuantumChannel B D)
    (ρ : Density A) (σ : Density B) (i : ι)
    (hi : 0 < (I.tensorRight Φ).probability (ρ.tensor σ) i) :
    (I.tensorRight Φ).conditional (ρ.tensor σ) i hi =
      (I.conditional ρ i (by rwa [probability_tensorRight] at hi)).tensor (Φ.map σ) := by
  apply Density.ext
  rw [Density.op_tensor, op_conditional, op_conditional, QuantumChannel.op_map,
    Operator.tensor_smul_left, probability_tensorRight]
  exact congrArg (fun X => _ • X)
    (Superoperator.tensor_apply (I.branch i) Φ.toSuperoperator ρ.op σ.op)

/-- A right measurement on a product input updates only the right factor. -/
lemma conditional_tensorLeft (I : Instrument B D ι) (Φ : QuantumChannel A C)
    (ρ : Density A) (σ : Density B) (i : ι)
    (hi : 0 < (I.tensorLeft Φ).probability (ρ.tensor σ) i) :
    (I.tensorLeft Φ).conditional (ρ.tensor σ) i hi =
      (Φ.map ρ).tensor (I.conditional σ i (by rwa [probability_tensorLeft] at hi)) := by
  apply Density.ext
  rw [Density.op_tensor, op_conditional, op_conditional, QuantumChannel.op_map,
    Operator.tensor_smul_right, probability_tensorLeft]
  exact congrArg (fun X => _ • X)
    (Superoperator.tensor_apply Φ.toSuperoperator (I.branch i) ρ.op σ.op)

end Instrument

namespace Density.IsSeparable

variable {ρ : Density (A ⊗ B)}

/-- It suffices to check a postselected separability claim on product inputs. -/
lemma conditional (hρ : ρ.IsSeparable) (I : Instrument (A ⊗ B) (C ⊗ D) ι) (i : ι)
    (hi : 0 < I.probability ρ i)
    (h : ∀ (σ : Density A) (τ : Density B) (hp : 0 < I.probability (σ.tensor τ) i),
      (I.conditional (σ.tensor τ) i hp).IsSeparable) :
    (I.conditional ρ i hi).IsSeparable := by
  obtain ⟨κ, _, w, hw, hs, σ, τ, rfl⟩ := ρ.isSeparable_iff_exists_mixture.mp hρ
  let e := Ensemble.ofWeights w hw hs (fun j => (σ j).tensor (τ j))
  exact I.conditional_mix_mem e i hi (convex_convexHull ℝ _) (fun j => h (σ j) (τ j))

lemma conditional_tensorRight (hρ : ρ.IsSeparable) (I : Instrument A C ι)
    (Φ : QuantumChannel B D) (i : ι) (hi : 0 < (I.tensorRight Φ).probability ρ i) :
    ((I.tensorRight Φ).conditional ρ i hi).IsSeparable := by
  apply hρ.conditional _ _ _
  intro σ τ hp
  rw [Instrument.conditional_tensorRight]
  exact isSeparable_tensor _ _

lemma conditional_tensorLeft (hρ : ρ.IsSeparable) (I : Instrument B D ι)
    (Φ : QuantumChannel A C) (i : ι) (hi : 0 < (I.tensorLeft Φ).probability ρ i) :
    ((I.tensorLeft Φ).conditional ρ i hi).IsSeparable := by
  apply hρ.conditional _ _ _
  intro σ τ hp
  rw [Instrument.conditional_tensorLeft]
  exact isSeparable_tensor _ _

end Density.IsSeparable

namespace LOCCProtocol

variable {ρ : Density (A ⊗ B)} {σ : Density (C ⊗ D)}

/-- Even conditioned on the full classical history, LOCC cannot create entanglement. -/
theorem ensures_isSeparable (P : LOCCProtocol A B C D) (hρ : ρ.IsSeparable) :
    P.Ensures ρ Density.IsSeparable := by
  induction P with
  | terminal => exact hρ
  | aliceMeasure _ I _ ih =>
    exact fun i hi => ih i (hρ.conditional_tensorRight I _ i hi)
  | bobMeasure _ I _ ih =>
    exact fun i hi => ih i (hρ.conditional_tensorLeft I _ i hi)
  | aliceUnitary _ _ ih | bobUnitary _ _ ih => exact ih (hρ.map_tensor _ _)

/-- Discarding all classical messages also preserves separability. -/
theorem isSeparable_map (P : LOCCProtocol A B C D) (hρ : ρ.IsSeparable) :
    (P.toChannel.map ρ).IsSeparable :=
  Ensures.map_mem (P.ensures_isSeparable hρ) (convex_convexHull ℝ _)

/-- A deterministic conversion to an entangled state requires an entangled input. -/
theorem Transforms.isSeparable {P : LOCCProtocol A B C D}
    (h : P.Transforms ρ σ) (hρ : ρ.IsSeparable) : σ.IsSeparable := by
  rw [← h.map_eq]
  exact P.isSeparable_map hρ

end LOCCProtocol

end Qudit
