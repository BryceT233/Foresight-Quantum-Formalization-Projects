/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.ErrorCorrection.Projector
import FQFP.CQM.Qudit.ErrorCorrection.Subsystem
import FQFP.QuantumProgram.Examples.BitFlipRecovery

/-! # Check the code projector, noise assumptions, syndrome record and logical recovery -/

open CategoryTheory MonoidalCategory DaggerCategory Qudit QuantumProgram
open scoped ComplexOrder

namespace FQFP.Audit

variable {L H : Qudit} {ι κ : Type*}

/-- Test the physical projector equations against equality of channels on the
logical system. In particular the recovery has to preserve logical coherences. -/
theorem errorCorrectionCriterion [Fintype ι] (V : L ⟶ H) [IsIsometry V]
    (E : ι → Operator H) (hE : ∑ i, (E i).adjoint ∘ₗ E i = 1) :
    let P := V.hom ∘ₗ V.hom.adjoint
    (∃ α : Matrix ι ι ℂ, α.PosSemidef ∧
      ∀ i j, P ∘ₗ (E i).adjoint ∘ₗ E j ∘ₗ P = α i j • P) ↔
      ∃ D : QuantumChannel H H,
        D.comp ((QuantumChannel.ofKraus E hE).comp (.ofIsometry V)) = .ofIsometry V :=
  (knillLaflamme_iff_projector V E).symm.trans (knillLaflamme_iff_exists_correcting_channel V E hE)

/-- The decoder returns the logical part of every joint input. The mixed products
of errors on the code are allowed to act on the discarded gauge subsystem. -/
theorem subsystemCriterion {G : Qudit} [Nontrivial L.state] [Fintype ι]
    (V : L ⊗ G ⟶ H) [IsIsometry V] (E : ι → Operator H)
    (hE : ∑ i, (E i).adjoint ∘ₗ E i = 1) :
    (∀ i j, ∃ B : Operator G, (E i ∘ₗ V.hom).adjoint ∘ₗ (E j ∘ₗ V.hom) = Operator.tensor 1 B) ↔
      ∃ D : QuantumChannel H L,
        D.comp ((QuantumChannel.ofKraus E hE).comp (.ofIsometry V)) =
          QuantumChannel.partialTraceRight L G :=
  subsystemKnillLaflamme_iff_exists_decoder V E hE

/-- Even with an outside reference the only input subsystem dropped by a
correct decoder is the gauge. -/
theorem subsystemWithReference {G : Qudit} (V : L ⊗ G ⟶ H) [IsIsometry V]
    (N : QuantumChannel H H) (D : QuantumChannel H L)
    (h : D.comp (N.comp (.ofIsometry V)) = QuantumChannel.partialTraceRight L G)
    (T : Qudit) (ρ : Density ((L ⊗ G) ⊗ T)) :
    let ref := QuantumChannel.id T
    let encoded := ((QuantumChannel.ofIsometry V).tensor ref).map ρ
    (D.tensor ref).map ((N.tensor ref).map encoded) =
      ((QuantumChannel.partialTraceRight L G).tensor ref).map ρ :=
  QuantumChannel.RecoversSubsystem.map_tensor_id (V := V) (D := D) (N := N) h T ρ

/-- Correct two independently noisy blocks of a joint logical input. -/
theorem parallelRecovery {J K : Qudit} (V : L ⟶ H) [IsIsometry V] (W : J ⟶ K) [IsIsometry W]
    (D N : QuantumChannel H H) (D' N' : QuantumChannel K K)
    (h : D.Corrects V N) (h' : D'.Corrects W N') :
    let enc := QuantumChannel.ofIsometry (V ⊗ₘ W)
    (D.tensor D').comp ((N.tensor N').comp enc) = enc :=
  h.tensor h'

/-- The recovery is chosen before the number and coefficients of the new errors.
The original family need not be normalized or linearly independent. -/
theorem commonRecovery (V : L ⟶ H) [IsIsometry V] (E : ι → Operator H)
    (h : ∀ i j, ∃ c : ℂ, (E i ∘ₗ V.hom).adjoint ∘ₗ (E j ∘ₗ V.hom) = c • LinearMap.id) :
    ∃ D : QuantumChannel H H, ∀ {κ : Type*} [Fintype κ] (F : κ → Operator H)
      (hf : ∑ i, (F i).adjoint ∘ₗ F i = 1),
      (∀ j, F j ∈ Submodule.span ℂ (Set.range E)) →
        D.comp ((QuantumChannel.ofKraus F hf).comp (.ofIsometry V)) = .ofIsometry V :=
  KnillLaflamme.exists_correcting_channel_of_mem_span h

/-- An unnormalized recombination gives a single nonnegative scale for all inputs. -/
theorem unnormalizedCorrection [Fintype ι] [Fintype κ] (V : L ⟶ H)
    (E : ι → Operator H) (R : κ → Operator H) (h : CorrectsErrors V E R)
    {τ : Type*} [Fintype τ] (u : τ → ι → ℂ) :
    let F j := ∑ i, u j i • E i
    ∃ p : ℝ, 0 ≤ p ∧ ∀ A : Operator L,
      Superoperator.kraus R (Superoperator.kraus F (Superoperator.conjugate V.hom A)) =
        (p : ℂ) • Superoperator.conjugate V.hom A := by
  obtain ⟨p, hp, he⟩ := (h.linearCombination u).exists_nonneg_smul
  exact ⟨p, hp, fun A => LinearMap.congr_fun he A⟩

/-- The measured output is a product. Its classical marginal can be computed
using any other logical input to the noisy code. -/
theorem syndromeIndependence {m : ℕ} (p : ProjectiveRecovery H m) (V : L ⟶ H)
    [IsIsometry V] (N : QuantumChannel H H)
    (h : p.toChannel.comp (N.comp (.ofIsometry V)) = .ofIsometry V) (ρ σ : Density L) :
    let run := fun τ : Density L => p.toProgram.recordedChannel.map (N.map (τ.map V))
    run ρ = (ρ.map V).tensor (run σ).partialTraceLeft :=
  p.recorded_eq_tensor (V := V) (N := N) h ρ σ

open QuantumProgram.BitFlipCode

/-- The encoder repeats each basis bit, and the four correctable errors are
exactly the identity and one Pauli X on each of the three sites. -/
theorem repetitionCode :
    (∀ b, encode.hom (ZBasis 2 b) = registerBasis (ZBasis 2) 3 (fun _ => b)) ∧
    error 0 = 1 ∧
    (∀ i : Fin 3, error i.succ =
      (Register.site (fun _ => Qubit) i).liftOperator Qubit.pauliX.asHom.hom) ∧
    KnillLaflamme encode error :=
  ⟨encode_basis, error_zero, error_succ, knillLaflamme⟩

/-- The two parity checks commute. Their common +1 eigenspace is the code. -/
theorem bitFlipStabilizers :
    Commute (stabilizer 0) (stabilizer 1) ∧
      ∀ v, v ∈ LinearMap.range encode.hom ↔ ∀ e, stabilizer e v = v :=
  ⟨commute_stabilizer _ _, mem_range_encode_iff⟩

/-- Two consecutive binary measurements agree with the program instrument,
including all unnormalized post-measurement states. -/
theorem bitFlipMeasurement :
    program.measure = ((parityInstrument 0).bind fun _ => parityInstrument 1).reindex
      parityEquiv :=
  measure_eq_bind_parities

/-- The classical record identifies the error and the encoded state is restored. -/
theorem bitFlipRecord (j : Fin 4) (ρ : Density Qubit) :
    program.recordedChannel.map ((flipChannel j).map (ρ.map encode)) =
      (ρ.map encode).tensor (labelState j) :=
  recorded_flip j ρ

/-- Allow arbitrary noise branches from the complex span of the four errors.
Keep the reference when encoding, running the noise and discarding the syndrome. -/
theorem bitFlipWithReference [Fintype ι] (F : ι → Operator (qubitMemory 3))
    (hf : ∑ i, (F i).adjoint ∘ₗ F i = 1)
    (hs : ∀ i, F i ∈ Submodule.span ℂ (Set.range error)) (T : Qudit) (ρ : Density (Qubit ⊗ T)) :
    let data := ((QuantumChannel.ofIsometry encode).tensor (QuantumChannel.id T)).map ρ
    let N := QuantumChannel.ofKraus F hf
    let D := (QuantumChannel.partialTraceRight (qubitMemory 3) (std 4)).comp program.recordedChannel
    (D.tensor (QuantumChannel.id T)).map ((N.tensor (QuantumChannel.id T)).map data) = data :=
  corrects_span_withReference hf hs T ρ

end FQFP.Audit
