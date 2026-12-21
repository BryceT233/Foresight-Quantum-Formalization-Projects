/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/ProductStateAvgAchievable.lean: select an ensemble above the target rate.
AxQM/NC/Ch12/Theorem12_8.lean: achievability and the product-state capacity theorem.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Capacity.ProductStateConverse
public import FQFP.CQM.Qudit.Channel.Capacity.ProductStateDirect
public import FQFP.CQM.Qudit.Channel.Capacity.RandomCoding
public import FQFP.CQM.Qudit.Channel.Capacity.TypicalTests

/-!
# Holevo–Schumacher–Westmoreland theorem for product-state codes

A random codebook and a regularized square-root measurement give an average-error
bound at every positive block length. Expurgating half the messages yields a
maximum-error guarantee. The rate is in nats per channel use.
-/

public section

namespace Qudit.QuantumChannel

variable {H K : Qudit} (Φ : QuantumChannel H K)

/-- Finite-block HSW bound for a prescribed input ensemble. The regularization costs
`4 / n`. The two variance terms control missed detections and the exponential term
bounds the contributions of competing messages. -/
theorem exists_productStateCode_averageError_le {α : Type} [Fintype α] (e : Ensemble H α)
    {ε : ℝ} (hε : 0 < ε) {n M : ℕ} (hn : 0 < n) (hM : 0 < M) :
    let σ := e.map Φ
    ∃ c : ProductStateCode H K n (Fin M), c.averageError Φ ≤
      (2 * (3 * σ.mix.entropyVariance + 2 * σ.conditionalEntropyVariance) / ε ^ 2 + 4) / n +
        4 * M * Real.exp (-(n : ℝ) * (σ.holevoChi - 3 * ε)) := by
  intro σ
  obtain ⟨A, hA, h₁, hf, hm⟩ := σ.exists_iid_tests hn hε
  obtain ⟨c, hc⟩ := Φ.exists_code_of_tests (σ.iid n) (fun w i => e.state (w i))
    (fun w => Φ.map_product _) A hA h₁ (Real.exp_pos _).le hf hM
    (show 0 < 1 / (n : ℝ) by positivity)
  refine ⟨c, hc.trans ?_⟩
  apply (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)) le_rfl).trans_eq
  ring

/-- A common error constant works for every block length and message count at a fixed
exponent strictly below the channel's Holevo information. -/
theorem exists_productStateCode_bound (S : ℝ) (hS : 0 ≤ S) (hlt : S < Φ.holevoChi) :
    ∃ C : ℝ, ∀ n M : ℕ, 0 < n → 0 < M → ∃ c : ProductStateCode H K n (Fin M),
      c.averageError Φ ≤ C / n + 4 * M * Real.exp (-(n : ℝ) * S) := by
  have hex : ∃ (α : Type) (_ : Fintype α) (e : Ensemble H α), S < (e.map Φ).holevoChi := by
    by_contra! h
    apply hlt.not_ge
    refine Real.sSup_le ?_ hS
    rintro _ ⟨α, _, e, rfl⟩
    exact h α _ e
  obtain ⟨α, _, e, he⟩ := hex
  let σ := e.map Φ
  let ε := (σ.holevoChi - S) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr he) (by norm_num)
  refine ⟨2 * (3 * σ.mix.entropyVariance + 2 * σ.conditionalEntropyVariance) / ε ^ 2 + 4, ?_⟩
  intro n M hn hM
  have h := Φ.exists_productStateCode_averageError_le e hε hn hM
  dsimp only at h
  rw [show (e.map Φ).holevoChi - 3 * ε = S by dsimp [ε, σ]; ring] at h
  exact h

/-- Every nonnegative rate below the single-use Holevo information is achievable
by product inputs with vanishing maximum decoding error. -/
theorem achievesProductStateRate_of_lt_holevoChi {R : ℝ} (hR : 0 ≤ R) (hlt : R < Φ.holevoChi) :
    Φ.AchievesProductStateRate R :=
  Φ.achievesProductStateRate_of_averageError_bound Φ.exists_productStateCode_bound R hR hlt

/-- The direct part of the HSW theorem. -/
theorem holevoChi_le_productStateCapacity : Φ.holevoChi ≤ Φ.productStateCapacity :=
  Φ.holevoChi_le_productStateCapacity_of_averageError_bound Φ.exists_productStateCode_bound

/-- The classical capacity of a quantum channel with product inputs and collective
decoding equals its single-use Holevo information. -/
theorem productStateCapacity_eq_holevoChi : Φ.productStateCapacity = Φ.holevoChi :=
  le_antisymm Φ.productStateCapacity_le_holevoChi Φ.holevoChi_le_productStateCapacity

end Qudit.QuantumChannel
