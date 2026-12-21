/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/PauliTomographyExpectation.lean: expectations as Pauli trace pairings.
AxQM/Core/PauliTomographyExpectation.lean: uniqueness from the nonidentity expectations.
AxQM/Concrete/NmrTomographyExperimentCount.lean: coverage and necessity of local settings.
AxQM/Core/NmrTomographyReconstruction.lean: state equality under a complete family.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Register.PauliString
public import FQFP.CQM.Qudit.Measurement.Observable
import FQFP.CQM.Qudit.Channel.Process.Tomography

/-!
# Exact Pauli tomography on qubit registers

The identity coefficient follows from trace normalization. The other `4 ^ n - 1`
expectations determine a state, and testing the outputs on every pure input determines
a channel. A local setting selects one of X, Y and Z at each site. The count of settings
concerns exact expectations and makes no assumption on sampling precision.
-/

@[expose] public noncomputable section

open Qudit Qudit.PauliString

namespace QuantumProgram.PauliString

variable {n : ℕ}

/-- The unit-coefficient Pauli word as a measurable observable. -/
abbrev observable (g : Fin n → Fin 4) : Observable (RegisterSpace n) := term g 1

lemma observable_val (g : Fin n → Fin 4) : (observable g).val = toOperator g := by
  simp only [observable, term, Complex.ofReal_one, one_smul]

/-- The measured expectation is the trace pairing in the computational basis. -/
theorem expectation_eq_trace (ρ : Density (RegisterSpace n)) (g : Fin n → Fin 4) :
    let b := (registerBasis (ZBasis 2) n).toBasis
    ((observable g).expectation ρ : ℂ) =
      (pauliString g * LinearMap.toMatrix b b ρ.op).trace := by
  intro b
  have h : ((observable g).expectation ρ : ℂ) = ρ.expectationComplex (observable g).val :=
    Complex.ext rfl (ρ.expectationComplex_im_eq_zero (observable g).prop).symm
  rw [h, observable_val, Density.expectationComplex, Operator.trace,
    LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_mul]
  have hg : LinearMap.toMatrix b b (toOperator g) = pauliString g :=
    LinearMap.toMatrix_toLin _ _ _
  rw [hg]

/-- Reconstruct the density operator from the Pauli expectations divided by the dimension. -/
theorem sum_expectation_smul_toOperator (ρ : Density (RegisterSpace n)) :
    ∑ g, ((observable g).expectation ρ / (2 : ℝ) ^ n) • toOperator g = ρ.op := by
  let b := (registerBasis (ZBasis 2) n).toBasis
  have h := congrArg (Matrix.toLin b b) (sum_trace_smul_pauliString (LinearMap.toMatrix b b ρ.op))
  rw [map_sum, Matrix.toLin_toMatrix] at h
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) h
  simp only [map_smul, ← Complex.coe_smul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat, expectation_eq_trace]
  rfl

/-- Only nonidentity words need to be tested, even on an empty register. -/
theorem density_ext {ρ σ : Density (RegisterSpace n)}
    (h : ∀ g, g ≠ 0 → (observable g).expectation ρ = (observable g).expectation σ) :
    ρ = σ := by
  apply Density.ext
  rw [← sum_expectation_smul_toOperator ρ, ← sum_expectation_smul_toOperator σ]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : g = 0
  · simp only [hg, Observable.expectation, observable_val, toOperator_zero, Density.expectation_one]
  · rw [h g hg]

/-- Pauli expectations on outputs from all pure inputs determine a channel. -/
theorem channel_ext {H : Qudit} {Φ Ψ : QuantumChannel H (RegisterSpace n)}
    (h : ∀ v : UnitState H, ∀ g, g ≠ 0 →
      (observable g).expectation (Φ.map (Density.pure v)) =
        (observable g).expectation (Ψ.map (Density.pure v))) :
    Φ = Ψ :=
  QuantumChannel.ext_map_pure fun v => density_ext (h v)

/-- Each nonidentity factor agrees with the local axis, in X, Y, Z order. -/
def Observes (s : Fin n → Fin 3) (g : Fin n → Fin 4) : Prop :=
  ∀ i, g i = 0 ∨ g i = (s i).succ

/-- A set of local axis choices covers every nonidentity Pauli word. -/
def TomographyComplete (T : Finset (Fin n → Fin 3)) : Prop :=
  ∀ g, g ≠ 0 → ∃ s ∈ T, Observes s g

/-- The number of informative expectations is the number of words less the identity. -/
theorem card_nonidentity (n : ℕ) :
    (Finset.univ.erase (0 : Fin n → Fin 4)).card = 4 ^ n - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

/-- Every word can be measured by choosing matching axes on its support. -/
theorem exists_setting (g : Fin n → Fin 4) : ∃ s, Observes s g := by
  refine ⟨fun i => Fin.cases 0 id (g i), fun i => ?_⟩
  dsimp only
  generalize g i = a
  cases a using Fin.cases with
  | zero => exact Or.inl rfl
  | succ x => exact Or.inr rfl

theorem tomographyComplete_univ : TomographyComplete (Finset.univ : Finset (Fin n → Fin 3)) := by
  intro g _
  obtain ⟨s, hs⟩ := exists_setting g
  exact ⟨s, Finset.mem_univ _, hs⟩

variable {T : Finset (Fin n → Fin 3)}

/-- Each setting is forced by its full-support word when there is at least one qubit. -/
theorem TomographyComplete.eq_univ (hT : TomographyComplete T) (hn : 0 < n) :
    T = Finset.univ := by
  refine Finset.eq_univ_of_forall fun s => ?_
  have hne : (fun i => (s i).succ) ≠ 0 := fun h =>
    Fin.succ_ne_zero (s ⟨0, hn⟩) (congrFun h ⟨0, hn⟩)
  obtain ⟨t, ht, ho⟩ := hT _ hne
  have he : s = t := funext fun i =>
    Fin.succ_injective 3 ((ho i).resolve_left (Fin.succ_ne_zero _))
  exact he.symm ▸ ht

/-- On the empty register normalization alone determines the state. -/
theorem tomographyComplete_iff : TomographyComplete T ↔ n = 0 ∨ T = Finset.univ := by
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr fun hn => h.eq_univ (Nat.pos_of_ne_zero hn)
  · rintro (rfl | rfl)
    · exact fun g hg => (hg (Subsingleton.elim _ _)).elim
    · exact tomographyComplete_univ

/-- Exactly `3 ^ n` distinct settings are required within the local Pauli model. -/
theorem TomographyComplete.card_eq (hT : TomographyComplete T) (hn : 0 < n) :
    T.card = 3 ^ n := by
  rw [hT.eq_univ hn]
  simp

/-- Matching expectations on the words covered by a complete family determines the state. -/
theorem TomographyComplete.density_ext (hT : TomographyComplete T)
    {ρ σ : Density (RegisterSpace n)}
    (h : ∀ s ∈ T, ∀ g, Observes s g →
      (observable g).expectation ρ = (observable g).expectation σ) :
    ρ = σ := by
  apply QuantumProgram.PauliString.density_ext
  intro g hg
  obtain ⟨s, hs, ho⟩ := hT g hg
  exact h s hs g ho

end QuantumProgram.PauliString
