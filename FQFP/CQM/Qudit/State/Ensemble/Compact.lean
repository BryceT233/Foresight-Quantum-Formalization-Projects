/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Ensemble.SupportReduction
public import FQFP.CQM.Qudit.State.Spectral.Continuity
public import FQFP.CQM.Qudit.Error.FidelityTraceDistance
public import FQFP.CQM.Qudit.Entropy.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-! # Compactness of pure ensembles with bounded cardinality -/

@[expose] public noncomputable section

open Convexity Topology Filter

namespace Qudit

variable {H K : Qudit} {ι : Type} [Fintype ι]

instance (H : Qudit) : CompactSpace (UnitState H) := by
  let : ProperSpace H.state := FiniteDimensional.proper ℂ _
  change CompactSpace ↥{x : H.state | state.Normalized (H := H) x}
  apply isCompact_iff_compactSpace.mp
  convert isCompact_sphere (0 : H.state) 1 using 1
  ext x
  simp [state.normalized_iff_norm_eq_one]

@[fun_prop]
lemma Density.continuous_pure : Continuous (pure (H := H)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_traceDistance, traceDistance_pure_pure]
  have h : Continuous (fun w : UnitState H => Real.sqrt (1 - ‖inner ℂ w.val v.val‖ ^ 2)) := by
    fun_prop
  simpa only [v.inner_self, norm_one, one_pow, sub_self, Real.sqrt_zero] using h.tendsto v

@[fun_prop]
lemma QuantumChannel.continuous_map (Φ : QuantumChannel H K) : Continuous Φ.map := by
  apply Density.isClosedEmbedding_op.isEmbedding.continuous_iff.mpr
  exact Φ.toSuperoperator.continuous_of_finiteDimensional.comp Density.continuous_op

@[fun_prop]
lemma Density.continuous_vonNeumannEntropy : Continuous (vonNeumannEntropy (H := H)) := by
  rw [show vonNeumannEntropy (H := H) = fun ρ =>
    (ρ.spectralMap Real.negMulLog).trace.re from funext vonNeumannEntropy_eq_trace_spectralMap]
  exact Complex.continuous_re.comp ((LinearMap.trace ℂ H.state).continuous_of_finiteDimensional.comp
    (continuous_spectralMap _ Real.continuous_negMulLog.continuousOn))

namespace Ensemble

lemma continuous_mix_ofPure :
    Continuous (fun p : StdSimplex ℝ ι × (ι → UnitState H) => (ofPure p.1 p.2).mix) := by
  apply Density.isClosedEmbedding_op.isEmbedding.continuous_iff.mpr
  change Continuous (fun p : StdSimplex ℝ ι × (ι → UnitState H) =>
    (ofPure p.1 p.2).mix.op)
  simp only [op_mix_real, weight, ofPure]
  fun_prop

/-- Attainable pairs of average density and average cost, for at most d² pure inputs. -/
def pureCostPairs (f : UnitState H → ℝ) : Set (Density H × ℝ) :=
  {z | ∃ (α : Type) (_ : Fintype α) (w : StdSimplex ℝ α) (v : α → UnitState H),
    Fintype.card α ≤ Module.finrank ℂ H.state ^ 2 ∧
    ((ofPure w v).mix, ∑ i, w.weights i * f (v i)) = z}

theorem isCompact_pureCostPairs {f : UnitState H → ℝ} (hf : Continuous f) :
    IsCompact (pureCostPairs f) := by
  let D := Module.finrank ℂ H.state ^ 2
  let F (k : Fin (D + 1)) (p : StdSimplex ℝ (Fin k.val) × (Fin k.val → UnitState H)) :=
    ((ofPure p.1 p.2).mix, ∑ i, p.1.weights i * f (p.2 i))
  have he : pureCostPairs f = ⋃ k, Set.range (F k) := by
    ext z
    constructor
    · rintro ⟨α, _, w, v, hc, rfl⟩
      let k : Fin (D + 1) := ⟨Fintype.card α, Nat.lt_succ_of_le hc⟩
      let e : Fin k.val ≃ α := (Fintype.equivFin α).symm
      let a := (ofPure w v).reindex e
      exact Set.mem_iUnion.mpr ⟨k, (a.distribution, v ∘ e),
        Prod.ext ((ofPure w v).mix_reindex e) (e.sum_comp fun i => w.weights i * f (v i))⟩
    · intro hz
      obtain ⟨k, ⟨w, v⟩, rfl⟩ := Set.mem_iUnion.mp hz
      exact ⟨Fin k.val, inferInstance, w, v,
        (Fintype.card_fin _).trans_le (Nat.le_of_lt_succ k.isLt), rfl⟩
  rw [he]
  apply isCompact_iUnion
  intro k
  apply isCompact_range
  exact continuous_mix_ofPure.prodMk (by fun_prop)

end Ensemble
end Qudit
