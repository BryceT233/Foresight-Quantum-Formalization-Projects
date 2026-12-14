/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/QtowerPermMeasurement.lean: defer a wire permutation through terminal readout.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Register.Permutation
public import FQFP.CQM.Qudit.Measurement.Deferred

/-! # Terminal readout after a wire permutation -/

@[expose] public noncomputable section

open CategoryTheory Qudit

namespace QuantumProgram.UnitaryProgram

variable {H : Qudit} {ι : Type*} [Fintype ι] {n : ℕ}

/-- A site permutation moves through a projective register readout, preserving
the entire unnormalized branch up to the corresponding permutation. -/
theorem defers_permuteSites (b : OrthonormalBasis ι ℂ H.state) (e : Equiv.Perm (Fin n)) :
    let M := (POVM.ofBasis (registerBasis b n)).luders
    let U := (permuteSites b e).denoteHom
    M.Defers (.ofIsometry U) M (e.symm.arrowCongr (Equiv.refl ι))
      (fun _ => .ofIsometry U) := by
  apply POVM.defers_ofBasis
  intro i
  rw [registerBasis_apply, registerBasis_apply]
  change (permuteSites b e).toOperator
    (registerProductState _ (fun j => UnitState.ofBasis b (i (e j)))).val = _
  rw [permuteSites_productState]
  simp [Function.comp_def]

/-- At terminal measurement the permutation is entirely classical. -/
theorem probability_permuteSites (b : OrthonormalBasis ι ℂ H.state) (e : Equiv.Perm (Fin n))
    (ρ : Density (tensorMemory (fun _ : Fin n => H))) (y : Fin n → ι) :
    (POVM.ofBasis (registerBasis b n)).probability (ρ.map (permuteSites b e).denoteHom) y =
      (POVM.ofBasis (registerBasis b n)).probability ρ (y ∘ e) := by
  have h := (defers_permuteSites b e).probability ρ y
  rw [QuantumChannel.map_ofIsometry, POVM.probability_luders, POVM.probability_luders] at h
  exact h

end QuantumProgram.UnitaryProgram
