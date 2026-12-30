/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Circuit.PauliString.ProcessTomography

/-! # Independent checks of the preparation count in process tomography -/

open Qudit QuantumProgram QuantumProgram.PauliString

namespace FQFP.Audit

/-- Nielsen and Chuang, Exercise 8.33. Three arbitrary densities fail even for
physical channels, whereas four fixed pure states suffice. -/
theorem qubitProcessMinimum :
    (∀ ρ : Fin 3 → Density Qubit, ∃ Φ Ψ : QuantumChannel Qubit Qubit,
      Φ ≠ Ψ ∧ ∀ i, Φ.map (ρ i) = Ψ.map (ρ i)) ∧
    ∃ v : Fin 4 → UnitState Qubit, ∀ Φ Ψ : QuantumChannel Qubit Qubit,
      (∀ i, Φ.map (Density.pure (v i)) = Ψ.map (Density.pure (v i))) → Φ = Ψ := by
  constructor
  · intro ρ
    exact Density.exists_ne_map_eq_of_card_lt ρ (finrank_std 2).ge
      (by rw [finrank_std, Fintype.card_fin]; decide)
  · have h := Density.exists_pure_determinesChannels Qubit
    rw [finrank_std] at h
    obtain ⟨v, hv⟩ := h
    exact ⟨v, hv Qubit⟩

/-- The same criterion detects redundancy in arbitrarily large input families.
Failure of spanning must produce actual distinct trace-preserving channels. -/
theorem incompleteProcessProbes {H K : Qudit} {ι : Type*}
    (hk : 2 ≤ Module.finrank ℂ K.state) (ρ : ι → Density H) :
    (∃ Φ Ψ : QuantumChannel H K, Φ ≠ Ψ ∧ ∀ i, Φ.map (ρ i) = Ψ.map (ρ i)) ↔
      Submodule.span ℂ (Set.range fun i => (ρ i).op) ≠ ⊤ := by
  rw [ne_eq, ← Density.DeterminesChannels.iff_span (ρ := ρ) hk]
  constructor
  · rintro ⟨Φ, Ψ, hne, h⟩ he
    exact hne (he Φ Ψ h)
  · intro h
    unfold Density.DeterminesChannels at h
    push Not at h
    obtain ⟨Φ, Ψ, he, hn⟩ := h
    exact ⟨Φ, Ψ, hn, he⟩

/-- Below the threshold, some pair of channels agrees on all joint outcomes
for every choice of k inputs. The empty output register is excluded exactly. -/
theorem insufficientProcessReadout (m n k : ℕ) :
    (∀ ρ : Fin k → Density (qubitMemory m),
      ∃ Φ Ψ : QuantumChannel (qubitMemory m) (qubitMemory n), Φ ≠ Ψ ∧
        ∀ i (s : Fin n → Fin 3) (x : Fin n → Fin 2),
          (readout s).probability (Φ.map (ρ i)) x =
            (readout s).probability (Ψ.map (ρ i)) x) ↔
      0 < n ∧ k < 4 ^ m := by
  have h := not_congr (exists_process_tomography_iff m n k)
  push Not at h
  simpa only [ne_eq, Nat.pos_iff_ne_zero, and_comm] using h

end FQFP.Audit
