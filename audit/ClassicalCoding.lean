/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch12/Theorem12_4.lean and Theorem12_7.lean: source and channel rate conventions.
AxQM/NC/Ch12/Exercise12_9.lean: separate the original comparison from its restricted form.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Classical.BinaryChannels
import FQFP.CQM.Qudit.Classical.VariableLength
import FQFP.CQM.Qudit.Classical.DataProcessing

/-! # Classical transmission and compression in bits -/

open Qudit Convexity Real Filter Topology

namespace FQFP.Audit

variable {I O Z : Type*} [Fintype I] [Fintype O] [Fintype Z]

open Classical in
/-- Check the raw product mass of exactly decoded words on both sides of the threshold. -/
theorem sourceCoding (p : StdSimplex ℝ I) (R : ℝ) (hR : 0 ≤ R) :
    let success := fun n (c : SourceCode I n ⌊(n : ℝ) * R⌋₊) =>
      ∑ x with c.decode (c.encode x) = x, ∏ i, p.weights (x i)
    (p.shannonEntropy / log 2 < R → ∃ c : ∀ n : ℕ, SourceCode I n ⌊(n : ℝ) * R⌋₊,
      Tendsto (fun n => success n (c n)) atTop (𝓝 1)) ∧
    (R < p.shannonEntropy / log 2 → ∀ c : ∀ n : ℕ, SourceCode I n ⌊(n : ℝ) * R⌋₊,
      Tendsto (fun n => success n (c n)) atTop (𝓝 0)) := by
  have hl := log_pos (show (1 : ℝ) < 2 by norm_num)
  exact ⟨fun h => exists_reliable_sourceCode p ((div_lt_iff₀ hl).mp h),
    fun h => SourceCode.tendsto_successProbability_zero p hR ((lt_div_iff₀ hl).mp h)⟩

/-- An injective code can recover even blocks of zero source probability. -/
theorem variableLengthCoding (p : StdSimplex ℝ I) (R : ℝ) (h : p.shannonEntropy / log 2 < R) :
    ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → I) → List Bool, Function.Injective f ∧
      ∑ x, (∏ i, p.weights (x i)) * ((f x).length : ℝ) ≤ n * R :=
  eventually_exists_lossless_code p ((div_lt_iff₀ (log_pos one_lt_two)).mp h)

/-- Compare the supremum for vanishing worst-message error to an attained maximum. -/
theorem channelCoding [Nonempty I] (C : MemorylessChannel I O) :
    let rates := {R : ℝ | ∃ c : (n : ℕ) → ChannelCode I O n ⌈exp (n * (R * log 2))⌉₊,
      Tendsto (fun n => ⨆ i, ∑ y with (c n).decode y ≠ i,
        ∏ j, (C.row ((c n).encode i j)).weights (y j)) atTop (𝓝 0)}
    ∃ p : StdSimplex ℝ I, sSup rates = (p.joint C.row).mutualInfo / log 2 ∧
      ∀ q : StdSimplex ℝ I, (q.joint C.row).mutualInfo ≤ (p.joint C.row).mutualInfo := by
  obtain ⟨p, hp⟩ := C.exists_mutualInfo_eq_capacity
  exact ⟨p, C.operationalCapacity_eq_capacity_div.trans (congrArg (· / log 2) hp.symm),
    fun q => (C.mutualInfo_le_capacity q).trans_eq hp.symm⟩

/-- Compare the operational bit rates of the cascade and its two stages. -/
theorem channelCascade [Nonempty I] (C : MemorylessChannel I O) (D : MemorylessChannel O Z) :
    (D.comp C).operationalCapacity ≤ min C.operationalCapacity D.operationalCapacity := by
  have := (C.row (Classical.arbitrary I)).nonempty
  simp only [MemorylessChannel.operationalCapacity_eq_capacity_div]
  have h := C.capacity_comp_le_min D
  exact le_min (div_le_div_of_nonneg_right (le_min_iff.mp h).1 (log_pos one_lt_two).le)
    (div_le_div_of_nonneg_right (le_min_iff.mp h).2 (log_pos one_lt_two).le)

open MemorylessChannel

/-- Check both binary capacity formulas at the same probability. -/
theorem binaryRates (r : Set.Icc (0 : ℝ) 1) :
    (erasure r (Fin 2)).operationalCapacity = 1 - (r : ℝ) ∧
    (binarySymmetric r).operationalCapacity = 1 - binEntropy r / log 2 :=
  ⟨operationalCapacity_binaryErasure r, operationalCapacity_binarySymmetric r⟩

/-- The comparison without a noise restriction. -/
def erasureComparison : Prop :=
  ∀ r : Set.Icc (0 : ℝ) 1,
    (binarySymmetric r).operationalCapacity < (erasure r (Fin 2)).operationalCapacity

/-- Deterministic inversion retains the bit, whereas certain erasure loses it. -/
theorem refutesErasureComparison : ¬ erasureComparison :=
  fun h => operationalCapacity_erasure_lt_binarySymmetric_one.not_ge (h _).le

/-- Comparison for a positive crossover probability at most one half. -/
def erasureComparisonRestricted : Prop :=
  ∀ r : Set.Icc (0 : ℝ) 1, 0 < (r : ℝ) → (r : ℝ) ≤ 1 / 2 →
    (binarySymmetric r).operationalCapacity < (erasure r (Fin 2)).operationalCapacity

/-- The comparison holds in the conventional noise range. -/
theorem provesErasureComparisonRestricted : erasureComparisonRestricted :=
  operationalCapacity_binarySymmetric_lt_erasure

end FQFP.Audit
