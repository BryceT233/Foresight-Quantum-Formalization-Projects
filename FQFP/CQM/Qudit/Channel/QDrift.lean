/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.RandomUnitaryPath
public import FQFP.CQM.Qudit.Error.UnitaryEvolution

/-!
# Strength-weighted Hamiltonian sampling

Campbell's qDRIFT step samples a Hamiltonian term with probability proportional to its strength.
For a physical time slice `s`, every sampled term evolves for the same time `(∑ i, h i) * s`.
We use the Schrödinger sign convention of `hamiltonianGenerator`.
-/

@[expose] public section

open scoped BigOperators

namespace Qudit

noncomputable section

variable {H : Qudit} {ι : Type*} [Fintype ι]

/-- One qDRIFT step for the physical time slice `s`, with nonnegative strengths of positive sum. -/
def qDriftStep (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ)
    (hh : ∀ i, 0 ≤ h i) (hpos : 0 < ∑ i, h i) (s : ℝ) : QuantumChannel H H :=
  QuantumChannel.randomUnitary (fun i => h i / ∑ j, h j)
    (fun i => div_nonneg (hh i) hpos.le) (by rw [← Finset.sum_div, div_self hpos.ne'])
    (fun i => hamiltonianRotation (K i) ((∑ j, h j) * s))

/-- The superoperator of a qDRIFT step is the strength-weighted average of unitary channels. -/
lemma toSuperoperator_qDriftStep (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ)
    (hh : ∀ i, 0 ≤ h i) (hpos : 0 < ∑ i, h i) (s : ℝ) :
    (qDriftStep K h hh hpos s).toSuperoperator =
      ∑ i, ((h i / ∑ j, h j : ℝ) : ℂ) •
        (QuantumChannel.ofUnitary (hamiltonianRotation (K i) ((∑ j, h j) * s))).toSuperoperator :=
  QuantumChannel.toSuperoperator_randomUnitary ..

/-- Independent qDRIFT steps expand over paths with normalized strength products as weights. -/
theorem toSuperoperator_qDriftStep_pow (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ)
    (hh : ∀ i, 0 ≤ h i) (hpos : 0 < ∑ i, h i) (s : ℝ) (n : ℕ) :
    (qDriftStep K h hh hpos s).toSuperoperator ^ n =
      ∑ ω : Fin n → ι, ((∏ k, h (ω k) / ∑ j, h j : ℝ) : ℂ) •
        (QuantumChannel.ofUnitary (QuantumChannel.unitaryPath
          (fun i => hamiltonianRotation (K i) ((∑ j, h j) * s)) ω)).toSuperoperator :=
  QuantumChannel.toSuperoperator_randomUnitary_pow ..

/-- A strength distribution supported on one label gives its exact Hamiltonian rotation. -/
theorem qDriftStep_eq_ofUnitary_of_single (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ)
    (hh : ∀ i, 0 ≤ h i) (hpos : 0 < ∑ i, h i) (j : ι) (hj : ∀ i ≠ j, h i = 0) (s : ℝ) :
    qDriftStep K h hh hpos s = QuantumChannel.ofUnitary (hamiltonianRotation (K j) (h j * s)) := by
  classical
  have hsum : ∑ i, h i = h j := Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun i _ hij => hj i hij)
  apply QuantumChannel.ext
  rw [toSuperoperator_qDriftStep, hsum, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [div_self (hsum ▸ hpos).ne']
  · intro i _ hij
    simp [hj i hij]

/-- Relabeling the finite sampling alphabet preserves the single-step channel. -/
theorem qDriftStep_reindex {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i)
    (hpos : 0 < ∑ i, h i) (s : ℝ) :
    qDriftStep (fun j => K (e j)) (fun j => h (e j)) (fun j => hh (e j))
      (by rwa [e.sum_comp h]) s = qDriftStep K h hh hpos s := by
  apply QuantumChannel.ext
  rw [toSuperoperator_qDriftStep, toSuperoperator_qDriftStep, e.sum_comp h]
  exact e.sum_comp (fun i => ((h i / ∑ j, h j : ℝ) : ℂ) •
    (QuantumChannel.ofUnitary (hamiltonianRotation (K i) ((∑ j, h j) * s))).toSuperoperator)

/-- Splitting each strength among finitely many copies of its term preserves a qDRIFT step. -/
theorem qDriftStep_split {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (K : ι → selfAdjoint (Operator H)) (w : (i : ι) → κ i → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hpos : 0 < ∑ i, ∑ j, w i j) (s : ℝ) :
    qDriftStep (fun x : Sigma κ => K x.1) (fun x => w x.1 x.2) (fun x => hw x.1 x.2)
      (by rwa [Fintype.sum_sigma' w]) s =
      qDriftStep K (fun i => ∑ j, w i j) (fun i => Finset.sum_nonneg fun j _ => hw i j)
        hpos s := by
  apply QuantumChannel.ext
  rw [toSuperoperator_qDriftStep, toSuperoperator_qDriftStep, Fintype.sum_sigma' w,
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div, Complex.ofReal_sum, Finset.sum_smul]

end

end Qudit
