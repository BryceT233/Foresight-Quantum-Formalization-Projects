/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.KrausVariance
public import FQFP.CQM.Qudit.ErrorCorrection.Channel
public import FQFP.CQM.Qudit.State.StrictPositivity
import FQFP.CQM.Qudit.Channel.Process.Tomography

/-!
# Certifying quantum error correction with one input

An isometric code admits a single test for a fixed noise and recovery pair.
A purification of any full-support logical state detects exact correction.
For the maximally mixed logical state, its test error controls the loss on
every joint input with a factor given by the logical dimension.
-/

public section

open CategoryTheory MonoidalCategory DaggerCategory

namespace Qudit

variable {L H R : Qudit} (V : L ⟶ H) [IsIsometry V]

/-- Purify on the logical system before encoding. The reference need only
accommodate a purification of the logical input. -/
theorem Density.entanglementFidelity_map (ρ : Density L) (Φ : QuantumChannel H H)
    (ψ : UnitState (L ⊗ R)) (hψ : (Density.pure ψ).partialTraceRight = ρ) :
    let τ := ((QuantumChannel.ofIsometry V).tensor (.id R)).map (Density.pure ψ)
    (ρ.map V).entanglementFidelity Φ = ((Φ.tensor (.id R)).map τ).fidelity τ ^ 2 := by
  have he : ((QuantumChannel.ofIsometry V).tensor (.id R)).map (Density.pure ψ) =
      Density.pure (ψ.map (V ⊗ₘ 𝟙 R)) := by
    rw [← QuantumChannel.ofIsometry_id, ← QuantumChannel.ofIsometry_tensor,
      QuantumChannel.map_ofIsometry, Density.map_pure]
  dsimp only
  rw [he]
  apply Density.entanglementFidelity_eq_of_purification
  rw [← he, QuantumChannel.partialTraceRight_map_tensor, hψ, QuantumChannel.map_ofIsometry]

namespace QuantumChannel

variable (D N : QuantumChannel H H)

/-- Exact correction preserves the purification of every encoded logical state. -/
theorem Corrects.entanglementFidelity_eq_one {D N : QuantumChannel H H} {V : L ⟶ H}
    [IsIsometry V] (h : D.Corrects V N) (ρ : Density L) :
    (ρ.map V).entanglementFidelity (D.comp N) = 1 := by
  rw [Density.entanglementFidelity_map V ρ _ ρ.purify ρ.partialTraceRight_pure_purify]
  have he := h.map_tensor_id L (Density.pure ρ.purify)
  dsimp only at he
  rw [← map_comp, ← tensor_comp, id_comp] at he
  rw [he, Density.fidelity_self, one_pow]

/-- Perfect recovery on the purification of one faithful logical input is
equivalent to equality of the encoding and recovered channels. -/
theorem corrects_iff_entanglementFidelity_eq_one (ρ : Density L) (hρ : IsStrictlyPositive ρ.op) :
    D.Corrects V N ↔ (ρ.map V).entanglementFidelity (D.comp N) = 1 := by
  refine ⟨fun h => h.entanglementFidelity_eq_one ρ, ?_⟩
  intro h
  apply ext_map_pure
  intro u
  rw [← comp_assoc, map_comp, map_ofIsometry]
  apply ((ρ.map V).entanglementFidelity_eq_one_iff_forall_pure _).mp h
  · rw [Density.map_pure]
    exact Density.isPure_pure _
  rw [Density.absolutelyContinuous_map_iff, Density.absolutelyContinuous_iff_support_le,
    ρ.isStrictlyPositive_iff_support_eq_top.mp hρ]
  exact le_top

/-- A bound for the complete recovery process with an arbitrary untouched
reference. Only the logical marginal needs to be dominated by the test state. -/
theorem one_sub_fidelity_sq_recovery_le_mul (ρ : Density L) (ω : Density (L ⊗ R)) {c : ℝ}
    (h : ω.partialTraceRight.op ≤ c • ρ.op) :
    let τ := ((ofIsometry V).tensor (id R)).map ω
    1 - ((D.tensor (id R)).map ((N.tensor (id R)).map τ)).fidelity τ ^ 2 ≤
      c * (1 - (ρ.map V).entanglementFidelity (D.comp N)) := by
  intro τ
  rw [← map_comp, ← tensor_comp, id_comp]
  apply Density.one_sub_fidelity_sq_tensor_id_le_mul_of_le_smul
  unfold τ
  rw [partialTraceRight_map_tensor, ← map_ofIsometry, op_map, op_map, ← Complex.coe_smul,
    ← map_smul]
  rw [← Complex.coe_smul] at h
  exact (ofIsometry V).toCPMap.monotone h

/-- Testing the maximally mixed code input bounds the worst joint loss by the
logical dimension times the test loss, independently of the physical dimension. -/
theorem one_sub_fidelity_sq_recovery_le_finrank_mul (hd : Module.finrank ℂ L.state ≠ 0)
    (ω : Density (L ⊗ R)) :
    let τ := ((ofIsometry V).tensor (id R)).map ω
    let μ := (Density.maximallyMixed L hd).map V
    1 - ((D.tensor (id R)).map ((N.tensor (id R)).map τ)).fidelity τ ^ 2 ≤
      Module.finrank ℂ L.state * (1 - μ.entanglementFidelity (D.comp N)) :=
  one_sub_fidelity_sq_recovery_le_mul V D N _ ω
    (ω.partialTraceRight.op_le_finrank_smul_maximallyMixed hd)

end QuantumChannel

/-- Knill–Laflamme in terms of a single encoded state with a reference. -/
theorem knillLaflamme_iff_exists_perfect_entanglementFidelity {ι : Type*} [Fintype ι]
    (E : ι → Operator H) (hE : ∑ i, (E i).adjoint ∘ₗ E i = 1)
    (ρ : Density L) (hρ : IsStrictlyPositive ρ.op) :
    KnillLaflamme V E ↔ ∃ D : QuantumChannel H H,
      (ρ.map V).entanglementFidelity (D.comp (.ofKraus E hE)) = 1 := by
  rw [knillLaflamme_iff_exists_correcting_channel V E hE]
  exact exists_congr fun D => QuantumChannel.corrects_iff_entanglementFidelity_eq_one V D _ ρ hρ

end Qudit
