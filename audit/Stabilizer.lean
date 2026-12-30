/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Circuit.PauliString.CliffordSynthesis
import FQFP.QuantumProgram.Circuit.PauliString.StabilizerCorrection

/-! # Independent checks of stabilizers, Clifford synthesis and correction -/

open CategoryTheory DaggerCategory Qudit Qudit.PauliString QuantumProgram
open QuantumProgram.PauliString

namespace FQFP.Audit

variable {m n : ℕ}

/-- Proposition 10.3. Binary independence tests whether any signed generator
can be omitted from a consistent generating family. -/
theorem stabilizerIndependence (g : Fin m → Fin n → Fin 4) (b : Fin m → Bool)
    (hn : -1 ∉ Submonoid.closure (Set.range fun i => signedCheck (g i) (b i))) :
    LinearIndependent (ZMod 2) (fun i => checkRow (g i)) ↔
      ∀ i, signedCheck (g i) (b i) ∉ Submonoid.closure
        ((fun j => signedCheck (g j) (b j)) '' (Set.univ \ {i})) :=
  (independent_signedCheck_iff g b hn).symm

/-- Proposition 10.4. One physical Pauli flips exactly the selected generator. -/
theorem stabilizerSingleFlip (g : Fin m → Fin n → Fin 4)
    (hi : LinearIndependent (ZMod 2) fun i => checkRow (g i)) (i : Fin m) :
    ∃ p, ∀ j, toOperator p * toOperator (g j) * (toOperator p).adjoint =
      if j = i then -toOperator (g j) else toOperator (g j) := by
  obtain ⟨p, hp⟩ := exists_conjugate_checks g hi (Pi.single i 1)
  refine ⟨p, fun j => ?_⟩
  rw [hp]
  by_cases hj : j = i
  · subst j
    simp [checkSign]
  · simp [checkSign, hj]

/-- Theorem 10.6. Check actual native instructions, the global phase and a
uniform quadratic bound, including the zero-wire case. -/
theorem cliffordQuadraticSynthesis (U : unitary (Operator (RegisterSpace n)))
    (hu : ∀ p, ∃ q, U.val * toOperator p * star U.val = toOperator q ∨
      U.val * toOperator p * star U.val = -toOperator q) :
    ∃ gs : List (CliffordT.Instruction n),
      (∀ u ∈ gs, u.isGate .h ∨ u.isGate .s ∨ u.isGate .cnot) ∧
      gs.length ≤ 144 * n ^ 2 ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ U.val = c • CliffordT.denote gs := by
  apply IsPauliNormalizer.synthesis
  intro p
  obtain ⟨q, h | h⟩ := hu p
  · exact ⟨q, 1, one_ne_zero, by rw [Unitary.conjStarAlgAut_apply, h, one_smul]⟩
  · exact ⟨q, -1, neg_ne_zero.mpr one_ne_zero, by
      rw [Unitary.conjStarAlgAut_apply, h, neg_one_smul]⟩

/-- Problem 10.3. Sending individual Z checks to an arbitrary signed commuting
family simultaneously, on the same wires with no standard-form assumption. -/
theorem stabilizerEncoder (w : Fin m ↪ Fin n) (g : Fin m → Fin n → Fin 4) (b : Fin m → Bool)
    (hi : LinearIndependent (ZMod 2) fun i => checkRow (g i))
    (hc : ∀ i j, toOperator (g i) * toOperator (g j) = toOperator (g j) * toOperator (g i)) :
    ∃ gs : List (CliffordT.Instruction n),
      (∀ u ∈ gs, u.isGate .h ∨ u.isGate .s ∨ u.isGate .cnot) ∧ gs.length ≤ 72 * n * m ∧
      ∀ i, CliffordT.denote gs * toOperator (singleSite (w i) 3) * star (CliffordT.denote gs) =
        if b i then -toOperator (g i) else toOperator (g i) := by
  obtain ⟨gs, hg, hk, h⟩ := exists_stabilizer_encoder w g b hi hc
  refine ⟨gs, hg, hk, fun i => ?_⟩
  rw [h, signedCheck]
  split <;> simp

variable (g : Fin m → Fin n → Fin 4) (b : Fin m → Bool)
  (hc : ∀ i j, toOperator (g i) * toOperator (g j) = toOperator (g j) * toOperator (g i))
  (hn : -1 ∉ Submonoid.closure (Set.range fun i => signedCheck (g i) (b i)))

include hc hn

/-- Even for redundant checks, the scalar compression equations are equivalent
to the binary test, for every isometric encoding of the sector. -/
theorem stabilizerScalarCriterion {L : Qudit} (V : L ⟶ RegisterSpace n) [IsIsometry V]
    (hv : V.hom ∘ₗ V.hom.adjoint = syndromeProjector g b)
    {ι : Type*} (E : ι → Fin n → Fin 4) :
    (∀ i j, ∃ c : ℂ, (toOperator (E i) ∘ₗ V.hom).adjoint ∘ₗ
      (toOperator (E j) ∘ₗ V.hom) = c • LinearMap.id) ↔
    ∀ i j, syndrome g (E i) = syndrome g (E j) →
      checkRow (E i) + checkRow (E j) ∈
        Submodule.span (ZMod 2) (Set.range fun k => checkRow (g k)) :=
  knillLaflamme_iff_syndrome g b hc hn V hv E

/-- Theorem 10.8. Construct a nonzero code with exactly the specified joint
eigenspace and one recovery for every channel supported on the error span. -/
theorem stabilizerRecovery {ι : Type*} (E : ι → Fin n → Fin 4)
    (he : ∀ i j, syndrome g (E i) = syndrome g (E j) →
      checkRow (E i) + checkRow (E j) ∈
        Submodule.span (ZMod 2) (Set.range fun k => checkRow (g k))) :
    ∃ (L : Qudit) (V : L ⟶ RegisterSpace n) (_ : IsIsometry V),
      V.hom ≠ 0 ∧ LinearMap.range V.hom =
        (⨅ i, Module.End.eigenspace (toOperator (g i)) (if b i then -1 else 1 : ℂ)) ∧
      ∃ D : QuantumChannel (RegisterSpace n) (RegisterSpace n),
        ∀ {τ : Type*} [Fintype τ] (F : τ → Operator (RegisterSpace n))
          (hf : ∑ j, (F j).adjoint ∘ₗ F j = 1),
          (∀ j, F j ∈ Submodule.span ℂ (Set.range fun i => toOperator (E i))) →
          D.comp ((QuantumChannel.ofKraus F hf).comp (QuantumChannel.ofIsometry V)) =
            QuantumChannel.ofIsometry V := by
  have hv := syndromeEncoding_comp_adjoint g b hc
  refine ⟨_, syndromeEncoding g b, inferInstance, ?_, ?_,
    exists_recovery_of_syndrome g b hc hn _ hv E he⟩
  · intro hz
    apply (syndromeProjector_ne_zero_iff g b hc).mpr hn
    rw [← hv, hz, LinearMap.zero_comp]
  · rw [← range_syndromeProjector g b hc]
    exact (LinearMap.range_self_comp_adjoint _).symm.trans (congrArg LinearMap.range hv)

end FQFP.Audit
