/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/InnerProductSpace/DensityFixedPoint.lean and AxQM/NC/Ch9/Exercise9_9.lean
supply convex_setOf_isDensityOp, exists_isDensityOp_isFixedPt and IsChannel.exists_fixedPoint.
Here Density.convex_range_op and exists_fixedPoint use FQFP compactness and TauCeti's
Markov–Kakutani theorem, also giving exists_common_fixedPoint for commuting channels.
AxQM/Core/StrictContraction.lean and AxQM/NC/Ch9/Exercise9_10.lean supply StrictlyContractive,
its eq_of_isFixedPoint and IsChannel.existsUnique_fixedPoint_of_strictlyContractive.
We specialize them to bundled channels and state fixedness as equality under map.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Basic
public import FQFP.CQM.Qudit.State.Topology
import TauCeti.Analysis.Convex.MarkovKakutani

/-!
# Stationary states of quantum channels

Nielsen and Chuang, Exercises 9.9 and 9.10, p. 408. A nonzero state space is necessary
for existence. Strict contraction only compares distinct states and requires no uniform rate.
-/

@[expose] public section

namespace Qudit

variable {H : Qudit}

/-- The density operators form a convex set in the real vector space of operators. -/
theorem Density.convex_range_op : Convex ℝ (Set.range (Density.op (H := H))) := by
  rintro _ ⟨ρ, rfl⟩ _ ⟨σ, rfl⟩ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  exact ⟨Density.mix a ha (by linarith) ρ σ, rfl⟩

namespace QuantumChannel

/-- Pairwise commuting channels share a stationary state, even for an infinite family.
Commutation is only required on density states. -/
theorem exists_common_fixedPoint [Nonempty (Density H)] {ι : Type*} (Φ : ι → QuantumChannel H H)
    (hcomm : ∀ i j, Function.Commute (Φ i).map (Φ j).map) :
    ∃ ρ : Density H, ∀ i, (Φ i).map ρ = ρ := by
  let S := Set.range (Density.op (H := H))
  have hc : IsCompact S := isCompact_range Density.continuous_op
  have hn : S.Nonempty := Set.range_nonempty _
  have hm (i : ι) : Set.MapsTo (Φ i).toSuperoperator S S := by
    rintro _ ⟨ρ, rfl⟩
    exact ⟨(Φ i).map ρ, rfl⟩
  let T (i : ι) : S → S := (hm i).restrict _ _ _
  have ht (i : ι) : Continuous (T i) :=
    ((Φ i).toSuperoperator.continuous_of_finiteDimensional.comp
      continuous_subtypeVal).subtype_mk _
  have hT (i j : ι) : Function.Commute (T i) (T j) := by
    rintro ⟨_, ρ, rfl⟩
    exact Subtype.ext (congrArg Density.op (hcomm i j ρ))
  obtain ⟨⟨_, ρ, rfl⟩, hρ⟩ := hc.exists_forall_isFixedPt_of_commute
    Density.convex_range_op hn T ht (by
      intro i x y a b ha hb hab
      let L := (Φ i).toSuperoperator.restrictScalars ℝ
      change L (a • x.val + b • y.val) = a • L x.val + b • L y.val
      rw [map_add, map_smul, map_smul]) hT
  exact ⟨ρ, fun i => Density.ext (congrArg Subtype.val (hρ i))⟩

/-- Every channel on a nonzero system fixes a density state. -/
theorem exists_fixedPoint [Nonempty (Density H)] (Φ : QuantumChannel H H) :
    ∃ ρ, Φ.map ρ = ρ := by
  obtain ⟨ρ, hρ⟩ := exists_common_fixedPoint (fun _ : Unit => Φ) (fun _ _ _ => rfl)
  exact ⟨ρ, hρ ()⟩

/-- A strictly contractive channel decreases trace distance for every distinct pair. -/
def StrictlyContractive (Φ : QuantumChannel H H) : Prop :=
  ∀ ⦃ρ σ : Density H⦄, ρ ≠ σ → (Φ.map ρ).traceDistance (Φ.map σ) < ρ.traceDistance σ

/-- A strictly contractive channel cannot fix two distinct states. -/
theorem StrictlyContractive.eq_of_isFixedPoint {Φ : QuantumChannel H H}
    (hΦ : Φ.StrictlyContractive) {ρ σ : Density H} (hρ : Φ.map ρ = ρ) (hσ : Φ.map σ = σ) :
    ρ = σ := by
  by_contra hne
  have h := hΦ hne
  rw [hρ, hσ] at h
  exact lt_irrefl _ h

/-- Strict contraction gives a unique stationary state. -/
theorem StrictlyContractive.existsUnique_fixedPoint [Nonempty (Density H)]
    {Φ : QuantumChannel H H} (hΦ : Φ.StrictlyContractive) : ∃! ρ, Φ.map ρ = ρ := by
  obtain ⟨ρ, hρ⟩ := Φ.exists_fixedPoint
  exact ⟨ρ, hρ, fun _ hσ => hΦ.eq_of_isFixedPoint hσ hρ⟩

end QuantumChannel

end Qudit
