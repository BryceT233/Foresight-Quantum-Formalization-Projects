/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Process.Minimality
public import FQFP.QuantumProgram.Circuit.PauliString.Readout

/-!
# Sharp preparation count with local Pauli readout

Each input is a state of the input register alone. Repeating a preparation is allowed,
and the exact joint outcome distribution is available in every local setting.
-/

public section

open Qudit

namespace QuantumProgram.PauliString

private lemma register_finrank (m : ℕ) :
    Module.finrank ℂ (RegisterSpace m).state = 2 ^ m := by
  rw [Module.finrank_eq_card_basis (registerBasis (ZBasis 2) m).toBasis]
  simp

/-- Exactly k input slots suffice for process tomography iff there is no output
qubit or k is at least 4^m. Mixed preparations cannot improve the pure-state count. -/
theorem exists_process_tomography_iff (m n k : ℕ) :
    (∃ ρ : Fin k → Density (RegisterSpace m),
      ∀ Φ Ψ : QuantumChannel (RegisterSpace m) (RegisterSpace n),
        (∀ i s x, (readout s).probability (Φ.map (ρ i)) x =
          (readout s).probability (Ψ.map (ρ i)) x) → Φ = Ψ) ↔
      n = 0 ∨ 4 ^ m ≤ k := by
  constructor
  · rintro ⟨ρ, h⟩
    refine or_iff_not_imp_left.mpr fun hn => ?_
    have hd : Density.DeterminesChannels ρ (RegisterSpace n) :=
      fun Φ Ψ he => h Φ Ψ fun i s x => by rw [he i]
    have hk : 2 ≤ Module.finrank ℂ (RegisterSpace n).state := by
      rw [register_finrank]
      exact Nat.le_self_pow hn 2
    have hc := hd.finrank_sq_le_card hk
    rw [register_finrank, Fintype.card_fin, sq, ← mul_pow] at hc
    exact hc
  · rintro (rfl | hk)
    · refine ⟨fun _ => Density.pure (processPreparation m 0), fun Φ Ψ _ => ?_⟩
      exact Density.DeterminesChannels.of_finrank_le_one (K := RegisterSpace 0)
        (ρ := fun i : Fin 0 => (Fin.elim0 i : Density (RegisterSpace m)))
        (by rw [register_finrank, pow_zero]) Φ Ψ (fun i => Fin.elim0 i)
    · obtain ⟨v, h⟩ := exists_process_tomography m n
      let f := Fin.castLEEmb hk
      let g := Function.invFun f
      have hg : Function.LeftInverse g f := Function.leftInverse_invFun f.injective
      refine ⟨fun i => Density.pure (v (g i)), fun Φ Ψ he => h Φ Ψ fun i s x => ?_⟩
      simpa only [hg i] using he (f i) s x

end QuantumProgram.PauliString
