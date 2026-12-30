/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.UnitalQubit
public import FQFP.CQM.Qudit.Channel.WernerHolevo

/-!
# Dimension threshold for the quantum Birkhoff property

Nielsen and Chuang, Problem 8.3. We include the trivial systems of dimensions
zero and one. The universal quantifier ranges over channels on one fixed system.
-/

public section

namespace Qudit.QuantumChannel

variable {H : Qudit}

/-- In dimensions zero and one a unital channel fixes every operator. -/
theorem IsUnital.eq_id_of_finrank_le_one {Φ : QuantumChannel H H} (h : Φ.IsUnital)
    (hd : Module.finrank ℂ H.state ≤ 1) : Φ = id H := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hd
  apply QuantumChannel.ext
  apply LinearMap.ext
  intro A
  obtain ⟨c, hc⟩ := hv (A v)
  have he : c • (1 : Operator H) = A := by
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := hv x
    rw [LinearMap.smul_apply, one_apply_eq_self, map_smul, ← hc, smul_comm]
  rw [← he, map_smul, h]
  rfl

/-- All unital channels on a system are random unitary exactly through dimension two. -/
theorem forall_isUnital_isRandomUnitary_iff (H : Qudit) :
    (∀ Φ : QuantumChannel H H, Φ.IsUnital → Φ.IsRandomUnitary) ↔
      Module.finrank ℂ H.state ≤ 2 := by
  constructor
  · intro h
    by_contra! hd
    obtain ⟨Φ, hu, hn⟩ := exists_isUnital_not_isRandomUnitary hd
    exact hn (h Φ hu)
  · intro hd Φ hu
    rcases hd.eq_or_lt with h | h
    · exact hu.isRandomUnitary_of_finrank_eq_two h
    · have he : ofUnitary (1 : unitary (Operator H)) = id H :=
        QuantumChannel.ext (Superoperator.conjugate_id H)
      rw [hu.eq_id_of_finrank_le_one (by lia), ← he]
      exact isRandomUnitary_ofUnitary _

end Qudit.QuantumChannel
