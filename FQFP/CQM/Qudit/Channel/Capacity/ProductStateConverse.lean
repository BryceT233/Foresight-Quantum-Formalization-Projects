/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch12/Theorem12_8.lean: Fano bound and converse for product-state codes.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.SpecialFunctions.Fano
public import FQFP.CQM.Qudit.Channel.Capacity.ProductState
public import FQFP.CQM.Qudit.Classical.Distribution
import TauCeti.Data.Finsupp.Prod

/-! # Holevo–Schumacher–Westmoreland converse for product-state codes

A uniform message and the outcome of the joint decoding POVM form a classical joint
distribution. Fano's inequality bounds the decoding success in terms of its mutual
information. The product-state Holevo bound then gives the converse in nats per use.
-/

@[expose] public noncomputable section

open Convexity Filter Topology

namespace Qudit

variable {H K : Qudit}

/-- The information extracted by a POVM is the classical mutual information between
the ensemble label and the measurement outcome. -/
theorem Ensemble.measuredMutualInfo_eq_mutualInfo {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : Ensemble H ι) (M : POVM H κ) :
    e.measuredMutualInfo M =
      (e.distribution.joint (fun i => M.outcomeDistribution (e.state i))).mutualInfo := by
  have hm : (e.distribution.joint (fun i => M.outcomeDistribution (e.state i))).map Prod.snd =
      M.outcomeDistribution e.mix := by
    ext j
    rw [StdSimplex.weights_map, Finsupp.mapDomain_snd_apply]
    exact (M.probability_mixture e.weight e.weight_nonneg e.sum_weight e.state j).symm
  rw [StdSimplex.mutualInfo_joint, hm]
  rfl

namespace ProductStateCode

variable {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
variable (c : ProductStateCode H K n ι) (Φ : QuantumChannel H K)

/-- Finite-block converse for uniform messages. Inconclusive outcomes count as errors. -/
theorem one_sub_averageError_mul_log_card_le :
    (1 - c.averageError Φ) * Real.log (Fintype.card ι) ≤ Real.log 2 + n * Φ.holevoChi := by
  let w := StdSimplex.uniform ι
  let e := (Ensemble.mk w (fun i => Density.product (c.encode i))).map (Φ.tensorCopies n)
  let p := w.joint (fun i => c.decode.outcomeDistribution (e.state i))
  have hi : e.measuredMutualInfo c.decode ≤ n * Φ.holevoChi :=
    c.information_le_mul_holevoChi Φ w
  rw [Ensemble.measuredMutualInfo_eq_mutualInfo] at hi
  have hs : 1 - c.averageError Φ = ∑ i, p.weights (i, some i) := by
    have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    simp only [averageError, error, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, sub_div, div_self hc, sub_sub_cancel,
      p, w, StdSimplex.weights_joint, StdSimplex.weights_uniform, ← Finset.mul_sum]
    rw [div_eq_inv_mul]
    rfl
  rw [hs]
  exact (p.sum_correct_mul_log_card_le (by simp [p, w])).trans (add_le_add le_rfl hi)

/-- Finite-block converse in terms of the worst conditional error. -/
theorem one_sub_maxError_mul_log_card_le :
    (1 - c.maxError Φ) * Real.log (Fintype.card ι) ≤ Real.log 2 + n * Φ.holevoChi :=
  (mul_le_mul_of_nonneg_right (sub_le_sub_left (c.averageError_le_maxError Φ) 1)
    (Real.log_natCast_nonneg _)).trans (c.one_sub_averageError_mul_log_card_le Φ)

end ProductStateCode

namespace QuantumChannel

/-- HSW converse for an achievable product-state rate, in nats per channel use. -/
theorem AchievesProductStateRate.le_holevoChi {Φ : QuantumChannel H K} {R : ℝ}
    (h : Φ.AchievesProductStateRate R) : R ≤ Φ.holevoChi := by
  obtain ⟨c, hc⟩ := h
  have hl : Tendsto (fun n => (1 - (c n).maxError Φ) * R) atTop (𝓝 R) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hc).mul_const R
  have hr : Tendsto (fun n : ℕ => Real.log 2 / n + Φ.holevoChi) atTop (𝓝 Φ.holevoChi) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add_const Φ.holevoChi
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [eventually_gt_atTop 0, hc.eventually (gt_mem_nhds zero_lt_one)] with n hn he
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have : NeZero ⌈Real.exp (n * R)⌉₊ := ⟨(Nat.ceil_pos.mpr (Real.exp_pos _)).ne'⟩
  have hf := (c n).one_sub_maxError_mul_log_card_le Φ
  rw [Fintype.card_fin] at hf
  have hlog := Real.log_le_log (Real.exp_pos (n * R)) (Nat.le_ceil _)
  rw [Real.log_exp] at hlog
  apply (mul_le_mul_iff_right₀ hn').mp
  rw [mul_add, mul_div_cancel₀ _ hn'.ne', mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr he.le)).trans hf

/-- The HSW weak converse. Product-state capacity with collective decoding is at most
the single-use Holevo information, including when there are no achievable rates. -/
theorem productStateCapacity_le_holevoChi (Φ : QuantumChannel H K) :
    Φ.productStateCapacity ≤ Φ.holevoChi :=
  Φ.productStateCapacity_le_iff.mpr ⟨Φ.holevoChi_nonneg, fun _ h => h.le_holevoChi⟩

end QuantumChannel

end Qudit
