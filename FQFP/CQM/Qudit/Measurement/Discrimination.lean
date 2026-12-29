/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/InnerProductSpace/StateDiscrimination.lean: POVM.detector and
POVM.distinguishing motivate competingSupport and discrimination. We test the entire
orthogonal complement of the other supports and randomize over the labels.
AxQM/Postulates/API/StateDiscrimination.lean: distinguishingPOVM,
distinguishingPOVM_prob_eq_zero, distinguishingPOVM_prob_pos and distinguishingPOVM_certain
become discrimination, probability_discrimination_eq_zero, probability_discrimination_pos_iff
and isUnambiguous_discrimination_iff.
AxQM/NC/Ch2/Exercise2_64.lean: exists_isUnambiguous_pure_iff also proves necessity.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.Support
public import FQFP.CQM.Qudit.Measurement.CoarseGrain
public import FQFP.CQM.Qudit.Measurement.Randomized

/-!
# Unambiguous state discrimination

Nielsen and Chuang, Exercise 2.64. A conclusive answer must be correct, but we permit
an inconclusive outcome. For mixed states each support must contain a vector outside
the span of the other supports. For pure inputs this is exactly linear independence.
-/

@[expose] public noncomputable section

open Convexity

namespace Qudit.POVM

variable {H : Qudit} {ι : Type*} [Fintype ι]

/-- Every input has a positive chance of identification and no chance of a wrong label.
The outcome `none` is inconclusive. -/
def IsUnambiguous (M : POVM H (Option ι)) (ρ : ι → Density H) : Prop :=
  ∀ i j, 0 < M.probability (ρ j) (some i) ↔ j = i

/-- All directions occupied by the competing inputs. -/
def competingSupport (ρ : ι → Density H) (i : ι) : Submodule ℂ H.state :=
  ⨆ j, ⨆ _ : j ≠ i, (ρ j).support

/-- A wrong label has exactly zero probability. -/
theorem IsUnambiguous.probability_eq_zero {M : POVM H (Option ι)} {ρ : ι → Density H}
    (h : M.IsUnambiguous ρ) {i j : ι} (hne : j ≠ i) :
    M.probability (ρ j) (some i) = 0 :=
  le_antisymm (not_lt.mp ((h i j).not.mpr hne)) (M.probability_nonneg ..)

/-- The effect reporting a label annihilates the entire span of the competing supports. -/
theorem IsUnambiguous.competingSupport_le_ker {M : POVM H (Option ι)} {ρ : ι → Density H}
    (h : M.IsUnambiguous ρ) (i : ι) :
    competingSupport ρ i ≤ LinearMap.ker (M.op (some i)) :=
  iSup_le fun _ => iSup_le fun hji => (M.probability_eq_zero_iff ..).mp (h.probability_eq_zero hji)

/-- Choose a label uniformly and test the complement of the other supports.
Merge all rejections into one outcome. With no labels the answer is always inconclusive. -/
def discrimination (ρ : ι → Density H) : POVM H (Option ι) := by
  classical
  exact if h : Nonempty ι then
    (randomized (StdSimplex.uniform ι) fun i => ofSubmodule (competingSupport ρ i)ᗮ).coarseGrain
      (fun x => if x.2 then some x.1 else none)
  else
    (ofSubmodule (H := H) ⊥).coarseGrain (fun _ => none)

/-- The probability of a reported label includes the probability of choosing its test. -/
theorem probability_discrimination (ρ : ι → Density H) (σ : Density H) (i : ι) :
    (discrimination ρ).probability σ (some i) =
      (Fintype.card ι : ℝ)⁻¹ * (ofSubmodule (competingSupport ρ i)ᗮ).probability σ true := by
  classical
  have : Nonempty ι := ⟨i⟩
  rw [discrimination, dite_eq_left this]
  refine (probability_coarseGrain_singleton _ _ _ (j := (i, true)) ?_).trans ?_
  · ext ⟨j, b⟩
    cases b <;> simp
  · rw [probability_randomized, StdSimplex.weights_uniform]

/-- A test fires with positive probability exactly outside the competing support. -/
theorem probability_discrimination_pos_iff (ρ : ι → Density H) (σ : Density H) (i : ι) :
    0 < (discrimination ρ).probability σ (some i) ↔ ¬σ.support ≤ competingSupport ρ i := by
  have : Nonempty ι := ⟨i⟩
  rw [probability_discrimination, mul_pos_iff_of_pos_left (by positivity),
    lt_iff_le_and_ne, and_iff_right (probability_nonneg ..), ne_comm, Ne,
    probability_ofSubmodule_eq_zero_iff, Submodule.isOrtho_iff_le,
    Submodule.orthogonal_orthogonal]

/-- The construction never reports a wrong label, even for dependent inputs. -/
theorem probability_discrimination_eq_zero (ρ : ι → Density H) {i j : ι} (hne : j ≠ i) :
    (discrimination ρ).probability (ρ j) (some i) = 0 := by
  refine le_antisymm (not_lt.mp fun hp => ?_) (probability_nonneg ..)
  exact (probability_discrimination_pos_iff ρ _ i).mp hp
    (le_iSup_of_le j (le_iSup_of_le hne le_rfl))

/-- The constructed measurement succeeds for all labels exactly under support separation. -/
theorem isUnambiguous_discrimination_iff (ρ : ι → Density H) :
    (discrimination ρ).IsUnambiguous ρ ↔ ∀ i, ¬(ρ i).support ≤ competingSupport ρ i := by
  constructor
  · exact fun h i => (probability_discrimination_pos_iff ρ _ i).mp ((h i i).mpr rfl)
  · intro h i j
    constructor
    · exact fun hp => by_contra fun hne => hp.ne' (probability_discrimination_eq_zero ρ hne)
    · rintro rfl
      exact (probability_discrimination_pos_iff ρ _ _).mpr (h _)

/-- No other measurement can identify a label whose support lies in the span of its rivals. -/
theorem exists_isUnambiguous_iff (ρ : ι → Density H) :
    (∃ M : POVM H (Option ι), M.IsUnambiguous ρ) ↔
      ∀ i, ¬(ρ i).support ≤ competingSupport ρ i := by
  refine ⟨?_, fun h => ⟨_, (isUnambiguous_discrimination_iff ρ).mpr h⟩⟩
  rintro ⟨M, h⟩ i hi
  apply ((h i i).mpr rfl).ne'
  apply (M.probability_eq_zero_iff ..).mpr
  exact hi.trans (h.competingSupport_le_ker i)

/-- Unambiguous identification of pure states is possible exactly for linearly independent
vectors. This includes the empty family. -/
theorem exists_isUnambiguous_pure_iff (v : ι → UnitState H) :
    (∃ M : POVM H (Option ι), M.IsUnambiguous (fun i => Density.pure (v i))) ↔
      LinearIndependent ℂ (fun i => (v i).val) := by
  rw [exists_isUnambiguous_iff, linearIndependent_iff_notMem_span]
  apply forall_congr'
  intro i
  rw [Submodule.span_eq_iSup_of_singleton_spans, iSup_image]
  simp only [competingSupport, Density.support, Density.range_pure,
    Submodule.span_singleton_le_iff_mem, Set.mem_sdiff, Set.mem_univ,
    Set.mem_singleton_iff, true_and]

/-- Even allowing inconclusive results, there can be at most one label per dimension. -/
theorem IsUnambiguous.card_le_finrank {M : POVM H (Option ι)} {ρ : ι → Density H}
    (h : M.IsUnambiguous ρ) : Fintype.card ι ≤ Module.finrank ℂ H.state := by
  have hs := (exists_isUnambiguous_iff ρ).mp ⟨M, h⟩
  choose v hmem hout using fun i => not_le_iff_exists_mem_notMem.mp (hs i)
  suffices LinearIndependent ℂ v from this.fintype_card_le_finrank
  rw [linearIndependent_iff_notMem_span]
  intro i hi
  apply hout i
  refine Submodule.span_le.mpr ?_ hi
  rintro _ ⟨j, hj, rfl⟩
  exact (le_iSup_of_le j (le_iSup_of_le (show j ≠ i from hj.2) le_rfl) :
    (ρ j).support ≤ competingSupport ρ i) (hmem j)

end Qudit.POVM
