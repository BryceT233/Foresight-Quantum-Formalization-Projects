/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-
leanprover-community/physlib @ 75b21373e4186e9ba004fcd09d7dc6b23001565c
QuantumInfo/ClassicalInfo/Prob.lean: extended negative logarithm of a probability, its
order isomorphism, continuity and exponential bound.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.UnitInterval
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Negative logarithm of a probability

The information content of an outcome of probability `p` is measured in nats. Assigning
infinite information to an impossible outcome makes this a continuous order-reversing
bijection from the closed unit interval onto the extended nonnegative reals.
-/

@[expose] public noncomputable section

open scoped ENNReal

namespace unitInterval

private lemma neg_log_nonneg (p : unitInterval) : 0 ≤ -Real.log p :=
  neg_nonneg.mpr (Real.log_nonpos (nonneg p) (le_one p))

/-- Negative natural logarithm of a probability, with value infinity at zero. -/
def negLog (p : unitInterval) : ℝ≥0∞ :=
  if p = 0 then ⊤ else ENNReal.ofReal (-Real.log p)

@[simp] theorem negLog_zero : negLog 0 = ∞ := by simp [negLog]

@[simp] theorem negLog_one : negLog 1 = 0 := by simp [negLog]

/-- For a nonzero probability the negative logarithm is finite. -/
theorem negLog_of_ne_zero {p : unitInterval} (hp : p ≠ 0) :
    negLog p = ENNReal.ofReal (-Real.log p) := ite_eq_right hp

@[simp] theorem negLog_eq_top_iff {p : unitInterval} : negLog p = ∞ ↔ p = 0 := by
  by_cases hp : p = 0 <;> simp [negLog, hp]

@[simp] theorem toReal_negLog (p : unitInterval) : (negLog p).toReal = -Real.log p := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [negLog_of_ne_zero hp, ENNReal.toReal_ofReal (neg_log_nonneg p)]

/-- The extended negative logarithm agrees with the negative of the extended real logarithm. -/
theorem coe_negLog (p : unitInterval) :
    (negLog p : EReal) = -ENNReal.log (ENNReal.ofReal p) := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [negLog_of_ne_zero hp, EReal.coe_ennreal_ofReal,
      max_eq_left (neg_log_nonneg p),
      ENNReal.log_ofReal_of_pos (coe_pos.mpr (bot_lt_iff_ne_bot.mpr hp)), EReal.coe_neg]

/-- Rarer outcomes carry strictly more information. -/
theorem strictAnti_negLog : StrictAnti negLog := by
  intro p q hpq
  rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, coe_negLog, coe_negLog,
    EReal.neg_lt_neg_iff, ENNReal.log_lt_log_iff]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (nonneg p)).mpr hpq

/-- Every extended nonnegative information value is attained. -/
theorem negLog_surjective : Function.Surjective negLog := by
  intro x
  by_cases hx : x = ∞
  · exact ⟨0, negLog_zero.trans hx.symm⟩
  let p : unitInterval := ⟨Real.exp (-x.toReal), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩
  have hp : 0 < p := coe_pos.mp (Real.exp_pos _)
  exact ⟨p, by rw [negLog_of_ne_zero hp.ne']; simp [p, ENNReal.ofReal_toReal hx]⟩

/-- Negative logarithm as an order isomorphism to the dual extended nonnegative reals. -/
def negLogOrderIso : unitInterval ≃o (ℝ≥0∞)ᵒᵈ :=
  StrictMono.orderIsoOfSurjective (fun p => OrderDual.toDual (negLog p))
    strictAnti_negLog negLog_surjective

@[simp] theorem negLogOrderIso_apply (p : unitInterval) :
    negLogOrderIso p = OrderDual.toDual (negLog p) := rfl

/-- The negative logarithm is continuous even at the impossible outcome. -/
@[fun_prop] theorem continuous_negLog : Continuous negLog :=
  negLogOrderIso.continuous

@[simp] theorem negLog_pos_iff {p : unitInterval} : 0 < negLog p ↔ p ≠ 1 := by
  rw [← negLog_one, strictAnti_negLog.lt_iff_gt]
  exact lt_top_iff_ne_top

/-- The least achievable error corresponds to the supremum of its information values. -/
theorem negLog_iInf {ι : Sort*} (p : ι → unitInterval) :
    negLog (⨅ i, p i) = ⨆ i, negLog (p i) := negLogOrderIso.map_iInf p

/-- The worst-case error corresponds to the infimum of its information values. -/
theorem negLog_iSup {ι : Sort*} (p : ι → unitInterval) :
    negLog (⨆ i, p i) = ⨅ i, negLog (p i) := negLogOrderIso.map_iSup p

/-- Exponential probability bounds give lower bounds on information in nats. -/
theorem ofReal_le_negLog_of_le_exp {p : unitInterval} {x : ℝ} (h : (p : ℝ) ≤ Real.exp (-x)) :
    ENNReal.ofReal x ≤ negLog p := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [negLog_of_ne_zero hp]
    apply ENNReal.ofReal_le_ofReal
    have hlog := Real.log_le_log (coe_pos.mpr (bot_lt_iff_ne_bot.mpr hp)) h
    rw [Real.log_exp] at hlog
    simpa using neg_le_neg hlog

/-- Information of independent outcomes adds, also when a factor has probability zero. -/
theorem negLog_mul (p q : unitInterval) : negLog (p * q) = negLog p + negLog q := by
  have h (r : unitInterval) : ENNReal.log (ENNReal.ofReal r) ≠ ⊤ :=
    mt ENNReal.log_eq_top_iff.mp ENNReal.ofReal_ne_top
  apply EReal.coe_ennreal_injective
  rw [EReal.coe_ennreal_add, coe_negLog, coe_negLog, coe_negLog, Set.Icc.coe_mul,
    ENNReal.ofReal_mul (nonneg p), ENNReal.log_mul_add,
    EReal.neg_add (.inr (h q)) (.inl (h p)), sub_eq_add_neg]

/-- Weighting the information of an outcome recovers its entropy contribution.
At probability zero this uses the convention `0 * ∞ = 0`. -/
theorem ofReal_negMulLog_eq_mul_negLog (p : unitInterval) :
    ENNReal.ofReal (Real.negMulLog p) = ENNReal.ofReal p * negLog p := by
  by_cases hp : p = 0
  · simp [hp]
  rw [negLog_of_ne_zero hp, Real.ofReal_negMulLog (nonneg p)]

end unitInterval
