/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/PauliNormalizerGenerators.lean: unitary_eq_smul_of_conj_generators
and exists_ne_unitary_conj_twoQubitGenerators_eq. We compare program channels
and use a controlled global phase to witness the failure of exact equality.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.LinearAlgebra.Matrix.PauliGenerators
public import FQFP.QuantumProgram.Register.PauliString
public import FQFP.QuantumProgram.Circuit.Equivalence
import FQFP.QuantumProgram.Circuit.Parametric.PhaseError
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! # Testing unitary channels on Pauli generators

Nielsen and Chuang, Exercise 10.38. The criterion works without a Clifford hypothesis.
Only the conjugation action is determined. A controlled replacement needs exact equality.
-/

@[expose] public noncomputable section

open Qudit Qudit.PauliString QuantumProgram.PauliString

namespace QuantumProgram.UnitaryProgram

variable {n : ℕ} (p q : UnitaryProgram (RegisterSpace n))

/-- Agreement on the conjugates of all single-site X and Z operators, including signs. -/
def AgreeOnPauliGenerators : Prop :=
  (∀ i, p.toChannel.toSuperoperator (PauliString.toOperator (singleSite i 1)) =
    q.toChannel.toSuperoperator (PauliString.toOperator (singleSite i 1))) ∧
  (∀ i, p.toChannel.toSuperoperator (PauliString.toOperator (singleSite i 3)) =
    q.toChannel.toSuperoperator (PauliString.toOperator (singleSite i 3)))

/-- The two tests per wire characterize equality on the entire operator algebra. -/
theorem toChannel_eq_iff_pauliGenerators :
    p.toChannel = q.toChannel ↔ p.AgreeOnPauliGenerators q := by
  constructor
  · intro h
    unfold AgreeOnPauliGenerators
    rw [h]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨hx, hz⟩
    let e := Matrix.toLinAlgEquiv (registerBasis (ZBasis 2) n).toBasis
    let f (u : UnitaryProgram (RegisterSpace n)) :=
      (Unitary.conjStarAlgAut ℂ _ u.unitaryOperator).toAlgEquiv.toAlgHom.comp e.toAlgHom
    have he := algHom_ext_of_singleSite (f p) (f q) hx hz
    apply QuantumChannel.ext
    apply LinearMap.ext
    intro X
    obtain ⟨M, rfl⟩ := e.surjective X
    exact DFunLike.congr_fun he M

/-- Agreement on the generators determines the operator up to one common phase. -/
theorem AgreeOnPauliGenerators.exists_phase {p q : UnitaryProgram (RegisterSpace n)}
    (h : p.AgreeOnPauliGenerators q) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ p.toOperator = c • q.toOperator :=
  toChannel_eq_iff_exists_phase.mp ((p.toChannel_eq_iff_pauliGenerators q).mpr h)

/-- Even with identical generator images, a half-turn phase distinguishes the controlled
programs. Two wires give the counterexample to the printed Exercise 10.38. -/
theorem exists_agreeOnPauliGenerators_ne (n : ℕ) :
    ∃ p q : UnitaryProgram (RegisterSpace n), p.AgreeOnPauliGenerators q ∧
      p.toOperator ≠ q.toOperator ∧ p.controlled.toChannel ≠ q.controlled.toChannel := by
  have h := Parametric.globalPhase_pi_counterexample n
  exact ⟨_, _, (toChannel_eq_iff_pauliGenerators _ _).mp h.1,
    mt toChannel_controlled_eq_iff.mpr h.2, h.2⟩

end QuantumProgram.UnitaryProgram
