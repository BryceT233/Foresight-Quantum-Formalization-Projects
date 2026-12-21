/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/ErrorCorrectionDiscretization.lean: a common proportionality
constant for unnormalized correction of a linearly recombined error family.
AxQM/Postulates/API/QuantumErrorCorrection.lean: the channel interpretation.
Here exact recovery is equality of channels out of the logical system.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.ErrorCorrection.KnillLaflamme
public import FQFP.CQM.Qudit.Channel.Composite
import FQFP.CQM.Qudit.Channel.Process.Tomography

/-!
# Exact correction as a channel identity

A recovery is tested after the encoding isometry. This compares the two channels
on all logical operators and includes logical inputs entangled with a reference.
For a trace-preserving noise process the branch criterion is necessary as well as
sufficient, independently of the chosen Kraus representations.
-/

@[expose] public section

open CategoryTheory MonoidalCategory DaggerCategory

namespace Qudit

variable {J L H : Qudit} {ι κ : Type*} {V : L ⟶ H}
  {E : ι → Operator H} {R : κ → Operator H}

namespace QuantumChannel

/-- The recovery `D` reverses noise `N` on all data encoded by `V`. -/
def Corrects (D : QuantumChannel H H) (V : L ⟶ H) [IsIsometry V]
    (N : QuantumChannel H H) : Prop :=
  D.comp (N.comp (ofIsometry V)) = ofIsometry V

variable {D N : QuantumChannel H H} [IsIsometry V]

/-- Passing to a subcode preserves correctability by the same recovery. -/
theorem Corrects.subcode (h : D.Corrects V N) (W : J ⟶ L) [IsIsometry W] :
    D.Corrects (W ≫ V) N := by
  rw [Corrects, ofIsometry_comp, ← comp_assoc N, ← comp_assoc D, h]

/-- Intermediate correction allows further noise and recovery on the same encoded data. -/
theorem Corrects.seq {D' N' : QuantumChannel H H} (h : D.Corrects V N)
    (h' : D'.Corrects V N') :
    (D'.comp (N'.comp D)).Corrects V N := by
  rw [Corrects, comp_assoc, comp_assoc, h]
  exact h'

/-- Independently corrected blocks can encode a joint state, including entangled data. -/
theorem Corrects.tensor {K : Qudit} {W : J ⟶ K} [IsIsometry W]
    {D' N' : QuantumChannel K K} (h : D.Corrects V N) (h' : D'.Corrects W N') :
    (D.tensor D').Corrects (V ⊗ₘ W) (N.tensor N') := by
  rw [Corrects, ofIsometry_tensor, ← tensor_comp, ← tensor_comp, h, h']

/-- Exact correction preserves a joint state with any untouched reference system. -/
theorem Corrects.map_tensor_id (h : D.Corrects V N) (T : Qudit) (ρ : Density (L ⊗ T)) :
    let encoded := ((ofIsometry V).tensor (id T)).map ρ
    (D.tensor (id T)).map ((N.tensor (id T)).map encoded) = encoded := by
  intro encoded
  unfold encoded
  rw [← map_comp, ← map_comp, ← tensor_comp, ← tensor_comp, comp_assoc, h, id_comp, id_comp]

/-- Proportional trace-preserving maps agree. This includes a zero-dimensional input. -/
theorem eq_of_toSuperoperator_eq_smul {Φ Ψ : QuantumChannel L H} {c : ℂ}
    (h : Φ.toSuperoperator = c • Ψ.toSuperoperator) : Φ = Ψ := by
  apply ext_map_pure
  intro v
  have he : (Φ.map (Density.pure v)).op = c • (Ψ.map (Density.pure v)).op :=
    LinearMap.congr_fun h _
  have hc : c = 1 := by rw [← (Ψ.map (Density.pure v)).trace_smul_op c, ← he, Density.trace_one]
  exact Density.ext (he.trans (by rw [hc, one_smul]))

end QuantumChannel

section Kraus

variable [Fintype ι] [Fintype κ]

/-- The composite from logical input to recovered output has one amplitude per
pair of recovery and noise branches. -/
theorem kraus_recovery_comp_encoding (V : L ⟶ H) (E : ι → Operator H) (R : κ → Operator H) :
    Superoperator.kraus R ∘ₗ Superoperator.kraus E ∘ₗ Superoperator.conjugate V.hom =
      Superoperator.kraus (fun p : κ × ι => R p.1 ∘ₗ E p.2 ∘ₗ V.hom) := by
  rw [Superoperator.kraus_comp_conjugate, Superoperator.kraus_comp_kraus]

/-- Without trace preservation the recovered operation is a fixed nonnegative
multiple of the encoding, independent of the input and of any reference. -/
theorem CorrectsErrors.exists_nonneg_smul (h : CorrectsErrors V E R) :
    ∃ p : ℝ, 0 ≤ p ∧
      Superoperator.kraus R ∘ₗ Superoperator.kraus E ∘ₗ Superoperator.conjugate V.hom =
        (p : ℂ) • Superoperator.conjugate V.hom := by
  rw [kraus_recovery_comp_encoding]
  exact Superoperator.exists_nonneg_smul_of_forall_smul fun p => h p.1 p.2

/-- For channels, the scalar branch equations are equivalent to exact recovery.
The reverse implication follows from the rank-one Choi operator of the encoding. -/
theorem correctsErrors_iff_corrects [IsIsometry V] (hE : ∑ i, (E i).adjoint ∘ₗ E i = 1)
    (hR : ∑ k, (R k).adjoint ∘ₗ R k = 1) :
    CorrectsErrors V E R ↔
      (QuantumChannel.ofKraus R hR).Corrects V (QuantumChannel.ofKraus E hE) := by
  constructor
  · intro h
    obtain ⟨p, _, hp⟩ := h.exists_nonneg_smul
    exact QuantumChannel.eq_of_toSuperoperator_eq_smul (c := (p : ℂ)) hp
  · intro h k i
    have he : Superoperator.kraus R ∘ₗ Superoperator.kraus E ∘ₗ Superoperator.conjugate V.hom =
        Superoperator.conjugate V.hom :=
      congrArg (fun Φ : QuantumChannel L H => Φ.toSuperoperator) h
    rw [kraus_recovery_comp_encoding] at he
    exact Superoperator.exists_smul_of_kraus_eq_conjugate he (k, i)

/-- The Knill–Laflamme criterion is necessary and sufficient for an actual
trace-preserving recovery channel on the encoded system. -/
theorem knillLaflamme_iff_exists_correcting_channel (V : L ⟶ H) [IsIsometry V]
    (E : ι → Operator H) (hE : ∑ i, (E i).adjoint ∘ₗ E i = 1) :
    KnillLaflamme V E ↔ ∃ D : QuantumChannel H H, D.Corrects V (.ofKraus E hE) := by
  constructor
  · intro h
    obtain ⟨R, hR, hc⟩ := h.exists_recovery
    exact ⟨.ofKraus R hR, (correctsErrors_iff_corrects hE hR).mp hc⟩
  · rintro ⟨D, hd⟩
    obtain ⟨_, R, hr, hR⟩ := D.exists_kraus
    have he : D = .ofKraus R hR := QuantumChannel.ext hr
    rw [he] at hd
    exact ((correctsErrors_iff_corrects hE hR).mpr hd).knillLaflamme hR

end Kraus

/-- One recovery channel works simultaneously for every trace-preserving noise
whose operation elements belong to the error span. -/
theorem KnillLaflamme.exists_correcting_channel_of_mem_span [IsIsometry V]
    (h : KnillLaflamme V E) :
    ∃ D : QuantumChannel H H, ∀ {τ : Type*} [Fintype τ] (F : τ → Operator H)
      (hf : ∑ j, (F j).adjoint ∘ₗ F j = 1),
      (∀ j, F j ∈ Submodule.span ℂ (Set.range E)) → D.Corrects V (.ofKraus F hf) := by
  obtain ⟨R, hR, hc⟩ := h.exists_recovery
  exact ⟨.ofKraus R hR, fun _ hf hs => (correctsErrors_iff_corrects hf hR).mp
    (hc.of_mem_span hs)⟩

end Qudit
