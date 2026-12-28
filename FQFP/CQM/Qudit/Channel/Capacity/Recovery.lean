/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch12/Exercise12_16.lean
  State.vonNeumannEntropy_sub_dilatedChannel_add_entropyExchange_eq_zero_of_perfectCorrection
  becomes entropy_balance_of_entanglementFidelity_eq_one. We use the same
  data-processing and exchange triangle argument for arbitrary intermediate systems.
  The quantitative loss and capacity bounds use quantum Fano before specializing
  to perfect recovery.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Capacity.Direct
public import FQFP.CQM.Qudit.Entropy.VonNeumann.ExchangeTriangle
public import FQFP.CQM.Qudit.Entropy.VonNeumann.Fano

/-!
# Entropy and capacity bounds from a recovery channel

Nielsen and Chuang, Exercise 12.16 and equation (12.153). A recovery is tested
on one input and its reference. No assumption is made on other inputs.
The entropy loss is in nats and the operational capacity is in qubits per use.
-/

public section

namespace Qudit.QuantumChannel

variable {H K : Qudit} (Φ : QuantumChannel H K) (D : QuantumChannel K H) (ρ : Density H)

/-- Postprocessing cannot increase coherent information. The recovered output
entropy differs from the original entropy by at most the round-trip exchange. -/
theorem sub_coherentInfo_le_two_mul_entropyExchange :
    ρ.vonNeumannEntropy - Φ.coherentInfo ρ ≤ 2 * (D.comp Φ).entropyExchange ρ := by
  have hd : Φ.IsDegradableTo (D.comp Φ) := ⟨D, rfl⟩
  have hi := hd.coherentInfo_le ρ
  rw [coherentInfo_eq_sub_entropyExchange (D.comp Φ)] at hi
  have h := (abs_le.mp ((D.comp Φ).abs_sub_vonNeumannEntropy_le_entropyExchange ρ)).1
  linarith only [hi, h]

/-- A high-fidelity recovery bounds the coherent information lost to the environment. -/
theorem sub_coherentInfo_le_of_recovery :
    let F := ρ.entanglementFidelity (D.comp Φ)
    ρ.vonNeumannEntropy - Φ.coherentInfo ρ ≤ 2 * (Real.binEntropy F + (1 - F) *
      Real.log ((Module.finrank ℂ H.state : ℝ) * Module.finrank ℂ (LinearMap.range ρ.op) - 1)) :=
  (Φ.sub_coherentInfo_le_two_mul_entropyExchange D ρ).trans
    (mul_le_mul_of_nonneg_left ((D.comp Φ).entropyExchange_le_binEntropy_add_of_rank ρ)
      (by norm_num))

/-- The measured round-trip fidelity certifies a rate in qubits per channel use. -/
theorem le_quantumCapacity_of_recovery_fidelity :
    let F := ρ.entanglementFidelity (D.comp Φ)
    (ρ.vonNeumannEntropy - 2 * (Real.binEntropy F + (1 - F) *
      Real.log ((Module.finrank ℂ H.state : ℝ) * Module.finrank ℂ (LinearMap.range ρ.op) - 1))) /
      Real.log 2 ≤ Φ.quantumCapacity := by
  refine le_trans ?_ (Φ.coherentInfo_div_log_two_le_quantumCapacity ρ)
  exact div_le_div_of_nonneg_right (sub_le_comm.mp (Φ.sub_coherentInfo_le_of_recovery D ρ))
    (by positivity)

/-- Perfect recovery on the purification saturates the input entropy bound. -/
theorem coherentInfo_eq_of_entanglementFidelity_eq_one
    (h : ρ.entanglementFidelity (D.comp Φ) = 1) :
    Φ.coherentInfo ρ = ρ.vonNeumannEntropy := by
  apply le_antisymm (Φ.coherentInfo_le_input_entropy ρ)
  simpa only [h, Real.binEntropy_one, sub_self, zero_mul, add_zero, mul_zero,
    sub_nonpos] using Φ.sub_coherentInfo_le_of_recovery D ρ

/-- Under perfect recovery, the entropy added by the noise equals the entropy
exchanged during recovery (Nielsen and Chuang, Exercise 12.16). -/
theorem entropy_balance_of_entanglementFidelity_eq_one
    (h : ρ.entanglementFidelity (D.comp Φ) = 1) :
    ρ.vonNeumannEntropy - (Φ.map ρ).vonNeumannEntropy + D.entropyExchange (Φ.map ρ) = 0 := by
  have hz : (D.comp Φ).entropyExchange ρ ≤ 0 := by
    simpa only [h, Real.binEntropy_one, sub_self, zero_mul, add_zero] using
      (D.comp Φ).entropyExchange_le_binEntropy_add ρ
  have he := sub_eq_zero.mp (abs_nonpos_iff.mp ((Φ.entropyExchange_triangle D ρ).1.trans hz))
  have hi := Φ.coherentInfo_eq_of_entanglementFidelity_eq_one D ρ h
  rw [coherentInfo_eq_sub_entropyExchange, he] at hi
  linarith only [hi]

end Qudit.QuantumChannel
