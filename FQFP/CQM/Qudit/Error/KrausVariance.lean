/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/InnerProductSpace/EntanglementFidelityBound.lean
  ContinuousLinearMap.one_sub_entanglementFidelity_eq_sum_opVariance becomes
  Density.one_sub_entanglementFidelity_eq_sum_opVariance. Trace preservation
  comes from the channel and the proof applies to any Kraus representation.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.SubspaceFidelity

/-!
# Kraus variances and recovery on the support

Nielsen and Chuang, §9.3, equation (9.135) and Problem 9.3. The entanglement
infidelity is a sum of nonnegative variances. This controls the error on a
second input and characterizes perfect recovery on a possibly proper subspace.
-/

public section

open CategoryTheory MonoidalCategory

namespace Qudit.Density

variable {H R : Qudit} {ι : Type*} [Fintype ι] (ρ : Density H) (Φ : QuantumChannel H H)

/-- The total Kraus variance is independent of the Kraus representation. -/
theorem one_sub_entanglementFidelity_eq_sum_opVariance
    (f : ι → Operator H) (hf : Φ.toSuperoperator = Superoperator.kraus f) :
    1 - ρ.entanglementFidelity Φ = ∑ i, ρ.opVariance (f i) := by
  have ht : ∑ i, star (f i) * f i = 1 :=
    (Superoperator.isTracePreserving_kraus_iff f).mp (hf ▸ Φ.tracePreserving)
  simp only [opVariance, Finset.sum_sub_distrib, ← expectation_sum, ht, expectation_one,
    entanglementFidelity_eq_sum ρ Φ f hf]

/-- Every Kraus operator acts by one scalar on the whole support exactly when
the purification is preserved. The scalar can depend on the Kraus label. -/
theorem entanglementFidelity_eq_one_iff_kraus
    (f : ι → Operator H) (hf : Φ.toSuperoperator = Superoperator.kraus f) :
    ρ.entanglementFidelity Φ = 1 ↔ ∀ i, ∃ z : ℂ, ∀ x ∈ ρ.support, f i x = z • x := by
  rw [eq_comm, ← sub_eq_zero, ρ.one_sub_entanglementFidelity_eq_sum_opVariance Φ f hf,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => ρ.opVariance_nonneg (f i)]
  simp only [Finset.mem_univ, forall_true_left, opVariance_eq_zero_iff]

/-- Changing the input under operator domination costs at most the domination factor. -/
theorem one_sub_entanglementFidelity_le_mul_of_le_smul {σ : Density H} {c : ℝ}
    (h : ρ.op ≤ c • σ.op) :
    1 - ρ.entanglementFidelity Φ ≤ c * (1 - σ.entanglementFidelity Φ) := by
  obtain ⟨_, f, hf, _⟩ := Φ.exists_kraus
  rw [ρ.one_sub_entanglementFidelity_eq_sum_opVariance Φ f hf,
    σ.one_sub_entanglementFidelity_eq_sum_opVariance Φ f hf, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => ρ.opVariance_le_mul_of_le_smul (f i) h

/-- A single test controls every joint state whose signal marginal is dominated
by the test input, regardless of the dimension of the reference. -/
theorem one_sub_fidelity_sq_tensor_id_le_mul_of_le_smul (ω : Density (H ⊗ R)) {c : ℝ}
    (h : ω.partialTraceRight.op ≤ c • ρ.op) :
    1 - ((Φ.tensor (.id R)).map ω).fidelity ω ^ 2 ≤ c * (1 - ρ.entanglementFidelity Φ) := by
  refine (sub_le_sub_left (ω.entanglementFidelity_le_fidelity_sq _) 1).trans ?_
  rw [entanglementFidelity_tensor_id]
  exact ω.partialTraceRight.one_sub_entanglementFidelity_le_mul_of_le_smul Φ h

/-- Perfect entanglement fidelity passes to every state supported on the input. -/
theorem entanglementFidelity_eq_one_of_absolutelyContinuous {σ : Density H}
    (h : ρ.entanglementFidelity Φ = 1) (hs : σ.AbsolutelyContinuous ρ) :
    σ.entanglementFidelity Φ = 1 := by
  obtain ⟨_, f, hf, _⟩ := Φ.exists_kraus
  rw [entanglementFidelity_eq_one_iff_kraus _ Φ f hf] at h ⊢
  intro i
  obtain ⟨z, hz⟩ := h i
  exact ⟨z, fun x hx => hz x ((σ.absolutelyContinuous_iff_support_le ρ).mp hs hx)⟩

/-- Testing a purification is equivalent to fixing all pure states in the support,
including superpositions across distinct eigenspaces. -/
theorem entanglementFidelity_eq_one_iff_forall_pure :
    ρ.entanglementFidelity Φ = 1 ↔
      ∀ σ : Density H, σ.IsPure → σ.AbsolutelyContinuous ρ → Φ.map σ = σ := by
  constructor
  · rintro h _ ⟨u, rfl⟩ hs
    have he := ρ.entanglementFidelity_eq_one_of_absolutelyContinuous Φ h hs
    rw [entanglementFidelity_pure] at he
    rw [← fidelity_eq_one_iff, ← sq_eq_sq₀ (fidelity_nonneg ..) zero_le_one, one_pow]
    exact he
  intro h
  refine le_antisymm ((ρ.entanglementFidelity_le_fidelity_sq Φ).trans
    (pow_le_one₀ (fidelity_nonneg ..) (fidelity_le_one ..))) ?_
  simpa using ρ.le_entanglementFidelity_of_forall_pure Φ (η := 0)
    (fun σ hp hs => by rw [h σ hp hs, fidelity_self, one_pow, sub_zero])

end Qudit.Density
