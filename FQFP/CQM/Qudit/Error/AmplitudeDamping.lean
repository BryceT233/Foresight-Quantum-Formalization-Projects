/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch10/Exercise10_13.lean: amplitudeDampingChannel_fidelity_ge,
amplitudeDampingChannel_fidelity_excitedState and amplitudeDampingChannel_isLeast_fidelity
become le_fidelity_amplitudeDamping, fidelity_amplitudeDamping_excited and
isLeast_fidelity_amplitudeDamping. We bound the no-emission term in entanglement fidelity
to include mixed states and entangled references in the worst-case guarantee.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.AmplitudeDamping
public import FQFP.CQM.Qudit.Channel.Capacity
public import FQFP.CQM.Qudit.Channel.Compression
public import FQFP.CQM.Qudit.Error.FidelityTensor

/-!
# Worst-case fidelity of amplitude damping

Nielsen and Chuang, Exercise 10.13. Root fidelity is at least `√(1 - γ)`, even with
an untouched reference, and the excited input attains the bound. The corresponding
entanglement fidelity uses the squared convention.
-/

public section

open CategoryTheory MonoidalCategory

namespace Qudit

variable {H R : Qudit}

namespace Density

/-- Discarding the purifying system bounds entanglement fidelity by squared state fidelity. -/
theorem entanglementFidelity_le_fidelity_sq (ρ : Density H) (Φ : QuantumChannel H H) :
    ρ.entanglementFidelity Φ ≤ ((Φ.map ρ).fidelity ρ) ^ 2 := by
  let τ := pure ρ.purify
  have h := (QuantumChannel.partialTraceRight H H).fidelity_sq_le_map
    ((Φ.tensor (.id H)).map τ) τ
  rwa [QuantumChannel.map_partialTraceRight, QuantumChannel.map_partialTraceRight,
    QuantumChannel.partialTraceRight_map_tensor, show τ.partialTraceRight = ρ from
      ρ.partialTraceRight_pure_purify] at h

/-- Leaving a reference untouched makes entanglement fidelity depend only on the input
marginal of the system that went through the channel. -/
theorem entanglementFidelity_tensor_id (ρ : Density (H ⊗ R)) (Φ : QuantumChannel H H) :
    ρ.entanglementFidelity (Φ.tensor (.id R)) = ρ.partialTraceRight.entanglementFidelity Φ := by
  obtain ⟨n, f, hf, _⟩ := Φ.exists_kraus
  have ht : (Φ.tensor (.id R)).toSuperoperator =
      Superoperator.kraus (fun i => Operator.tensor (f i) (1 : Operator R)) := by
    change Superoperator.tensor Φ.toSuperoperator (LinearMap.id : Superoperator R R) = _
    rw [hf, Superoperator.kraus, Superoperator.tensor_sum_left, Superoperator.kraus]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Superoperator.conjugate_id R, ← Superoperator.conjugate_tensor]
    rfl
  rw [entanglementFidelity_eq_sum _ _ _ ht, entanglementFidelity_eq_sum _ _ _ hf]
  simp only [expectationComplex_partialTraceRight]

end Density

namespace QuantumChannel

variable (b : OrthonormalBasis (Fin 2) ℂ H.state) (γ : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)

/-- The no-emission branch alone guarantees the survival probability in squared fidelity. -/
theorem le_entanglementFidelity_amplitudeDamping (ρ : Density H) :
    1 - γ ≤ ρ.entanglementFidelity (amplitudeDamping b γ h₀ h₁) := by
  let s := Real.sqrt (1 - γ)
  have hs : s ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ h₀)
  have he : amplitudeDampingKraus b γ 0 =
      s • (1 : Operator H) + (1 - s) • Operator.outer (b 0) (b 0) := by
    apply b.toBasis.ext
    intro i
    fin_cases i <;> simp [amplitudeDampingKraus, b.inner_eq_ite, s, ← add_smul]
  have hle : s ≤ ‖ρ.expectationComplex (amplitudeDampingKraus b γ 0)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    change s ≤ ρ.expectation _
    rw [he, Density.expectation_add, Density.expectation_smul, Density.expectation_smul,
      Density.expectation_one, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs)
      (ρ.expectation_nonneg (Operator.isPositive_outer _)))
  rw [Density.entanglementFidelity_eq_sum _ _ (amplitudeDampingKraus b γ) rfl, Fin.sum_univ_two]
  exact (Real.sq_sqrt (sub_nonneg.mpr h₁)).symm.le.trans
    ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2).trans (le_add_of_nonneg_right (sq_nonneg _)))

/-- The survival amplitude bounds root fidelity on every density input. -/
theorem le_fidelity_amplitudeDamping (ρ : Density H) :
    Real.sqrt (1 - γ) ≤ ((amplitudeDamping b γ h₀ h₁).map ρ).fidelity ρ := by
  have h := (le_entanglementFidelity_amplitudeDamping b γ h₀ h₁ ρ).trans
    (ρ.entanglementFidelity_le_fidelity_sq _)
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (Density.fidelity_nonneg ..))

/-- The same bound holds on a joint input entangled with any finite reference. -/
theorem le_fidelity_amplitudeDamping_tensor_id (ρ : Density (H ⊗ R)) :
    Real.sqrt (1 - γ) ≤
      (((amplitudeDamping b γ h₀ h₁).tensor (.id R)).map ρ).fidelity ρ := by
  have h := ρ.entanglementFidelity_le_fidelity_sq ((amplitudeDamping b γ h₀ h₁).tensor (.id R))
  rw [Density.entanglementFidelity_tensor_id] at h
  have hs := (le_entanglementFidelity_amplitudeDamping b γ h₀ h₁ _).trans h
  exact (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq (Density.fidelity_nonneg ..))

/-- The excited input attains the survival amplitude. -/
theorem fidelity_amplitudeDamping_excited :
    ((amplitudeDamping b γ h₀ h₁).map (Density.pure (UnitState.ofBasis b 1))).fidelity
      (Density.pure (UnitState.ofBasis b 1)) = Real.sqrt (1 - γ) := by
  rw [map_amplitudeDamping_excited, Density.fidelity_pure, Density.expectation_mix]
  simp [UnitState.coe_ofBasis, b.inner_eq_ite]

/-- Minimum root fidelity over all inputs, attained by a pure excited state. -/
theorem isLeast_fidelity_amplitudeDamping :
    IsLeast (Set.range fun ρ => ((amplitudeDamping b γ h₀ h₁).map ρ).fidelity ρ)
      (Real.sqrt (1 - γ)) := by
  refine ⟨⟨_, fidelity_amplitudeDamping_excited b γ h₀ h₁⟩, ?_⟩
  rintro _ ⟨ρ, rfl⟩
  exact le_fidelity_amplitudeDamping b γ h₀ h₁ ρ

/-- An untouched reference of positive dimension leaves the minimum unchanged.
An excited input with an independent reference attains it. -/
theorem isLeast_fidelity_amplitudeDamping_tensor_id (hR : Module.finrank ℂ R.state ≠ 0) :
    IsLeast (Set.range fun ρ =>
      (((amplitudeDamping b γ h₀ h₁).tensor (id R)).map ρ).fidelity ρ)
      (Real.sqrt (1 - γ)) := by
  let τ := Density.maximallyMixed R hR
  refine ⟨⟨(Density.pure (UnitState.ofBasis b 1)).tensor τ, ?_⟩, ?_⟩
  · simp only [map_tensor, map_id, Density.fidelity_tensor_right, fidelity_amplitudeDamping_excited]
  · rintro _ ⟨ρ, rfl⟩
    exact le_fidelity_amplitudeDamping_tensor_id b γ h₀ h₁ ρ

/-- The exact error budget for approximating the identity in worst-case root fidelity. -/
theorem amplitudeDamping_approximates_id_iff (ε : ℝ) :
    (amplitudeDamping b γ h₀ h₁).Approximates (id H) ε ↔ 1 - Real.sqrt (1 - γ) ≤ ε := by
  simp only [Approximates, map_id]
  constructor
  · intro h
    have he := h (Density.pure (UnitState.ofBasis b 1))
    rw [fidelity_amplitudeDamping_excited] at he
    linarith
  · exact fun h ρ => le_trans (by linarith) (le_fidelity_amplitudeDamping b γ h₀ h₁ ρ)

end QuantumChannel

end Qudit
