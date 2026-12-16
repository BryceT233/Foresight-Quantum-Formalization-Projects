/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/ProductStateCode.lean: independent channel action on product inputs.
-/

/-
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Composite
public import FQFP.CQM.Qudit.State.TensorPower

/-!
# Independent uses of a quantum channel

-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Qudit.QuantumChannel

variable {H K : Qudit}

/-- Exactly `n` parallel uses, including the identity on the empty register. -/
def tensorCopies (Φ : QuantumChannel H K) : (n : ℕ) →
    QuantumChannel (Qudit.tensorCopies H n) (Qudit.tensorCopies K n)
  | 0 => id (𝟙_ Qudit)
  | n + 1 => Φ.tensor (Φ.tensorCopies n)

/-- Independent uses of an identity channel give the identity on the register. -/
lemma tensorCopies_id (H : Qudit) (n : ℕ) :
    (id H).tensorCopies n = id (Qudit.tensorCopies H n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (id H).tensor ((id H).tensorCopies n) = _
    exact (congrArg ((id H).tensor ·) ih).trans (tensor_id_id H _)

/-- Independent uses act pointwise on a product of possibly different states. -/
lemma map_product {n : ℕ} (Φ : QuantumChannel H K) (ρ : Fin n → Density H) :
    (Φ.tensorCopies n).map (Density.product ρ) = Density.product (fun i => Φ.map (ρ i)) := by
  induction n with
  | zero => exact QuantumChannel.map_id _
  | succ n ih =>
    change (Φ.tensor (Φ.tensorCopies n)).map ((ρ 0).tensor (Density.product (Fin.tail ρ))) = _
    rw [QuantumChannel.map_tensor, ih]
    rfl

/-- A channel on exactly `n` independent input sites gives `n` independent outputs. -/
theorem map_tensorCopies (Φ : QuantumChannel H K) (ρ : Density H) (n : ℕ) :
    (Φ.tensorCopies n).map (ρ.tensorCopies n) = (Φ.map ρ).tensorCopies n := by
  simpa only [Density.product_const] using Φ.map_product (fun _ : Fin n => ρ)

end Qudit.QuantumChannel
