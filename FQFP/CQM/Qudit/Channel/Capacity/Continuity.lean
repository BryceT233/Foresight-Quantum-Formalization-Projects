/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Capacity.ProductStateCapacity
public import FQFP.CQM.Qudit.Channel.Holevo.Attainment
public import FQFP.CQM.Qudit.Entropy.VonNeumann.Continuity
public import FQFP.CQM.Qudit.Error.TraceDistanceMixture
import Mathlib.Analysis.Convex.Jensen

/-!
# Stability of classical communication with product inputs

For a fixed ensemble only the mean output trace distance matters. Joint convexity
controls the distance between average outputs, and Jensen's inequality controls
the mean entropy error. Applying this estimate to each channel's optimal pure
ensemble gives a bound in nats per use independent of the number of labels.
-/

public section

open Real

namespace Qudit

/-- Two entropy errors, capped by the entire range of Holevo information in dimension
`d`. The argument of the entropy function stops at its maximum for large tolerances. -/
@[expose] noncomputable def holevoContinuityBound (d : ℕ) (ε : ℝ) : ℝ :=
  min (log d) (2 * qaryEntropy d (min ε (1 - 1 / d)))

variable {H K : Qudit} {ε : ℝ}

/-- A mean error guarantee suffices, even if some individual outputs are far apart. -/
theorem Ensemble.abs_sub_holevoChi_map_le {ι : Type*} [Fintype ι] (e : Ensemble H ι)
    (Φ Ψ : QuantumChannel H K)
    (h : ∑ i, e.weight i * (Φ.map (e.state i)).traceDistance (Ψ.map (e.state i)) ≤ ε) :
    |(e.map Φ).holevoChi - (e.map Ψ).holevoChi| ≤
      holevoContinuityBound (Module.finrank ℂ K.state) ε := by
  let d := Module.finrank ℂ K.state
  let ρ i := Φ.map (e.state i)
  let σ i := Ψ.map (e.state i)
  let δ i := (ρ i).traceDistance (σ i)
  have hδ (i) : δ i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Density.traceDistance_nonneg .., Density.traceDistance_le_one ..⟩
  have hc : |(e.map Φ).holevoChi - (e.map Ψ).holevoChi| ≤ log d := by
    apply abs_sub_le_iff.mpr
    exact ⟨(sub_le_self _ (e.map Ψ).holevoChi_nonneg).trans (e.map Φ).holevoChi_le_log_finrank,
      (sub_le_self _ (e.map Φ).holevoChi_nonneg).trans (e.map Ψ).holevoChi_le_log_finrank⟩
  refine le_min hc ?_
  have := (e.map Φ).mix.nontrivialState
  have hd : 0 < d := Module.finrank_pos
  have h₀ : 0 ≤ ∑ i, e.weight i * δ i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (e.weight_nonneg i) (hδ i).1
  rcases le_or_gt (1 - 1 / (d : ℝ)) ε with he | he
  · rw [min_eq_right he, qaryEntropy_one_sub_one_div hd]
    linarith only [hc, (abs_nonneg _).trans hc]
  have hd₂ : 2 ≤ d := by
    have hε := h₀.trans h
    by_contra! hlt
    rw [show d = 1 by lia] at he
    norm_num at he
    exact he.not_ge hε
  have hm : (e.map Φ).mix.traceDistance (e.map Ψ).mix ≤ ε :=
    (Density.traceDistance_mixture_le_sum e.weight e.weight_nonneg e.sum_weight ρ σ).trans h
  have ha := (e.map Φ).mix.abs_sub_vonNeumannEntropy_le_of_traceDistance_le (e.map Ψ).mix hm
  have hj := (strictConcaveOn_qaryEntropy (q := d)).concaveOn.le_map_sum
    (w := e.weight) (p := δ) (fun i _ => e.weight_nonneg i) e.sum_weight (fun i _ => hδ i)
  simp only [smul_eq_mul] at hj
  have hb : |(∑ i, e.weight i * (ρ i).vonNeumannEntropy) -
      ∑ i, e.weight i * (σ i).vonNeumannEntropy| ≤ qaryEntropy d ε := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| le_trans ?_ <| hj.trans
      ((qaryEntropy_strictMonoOn hd₂).monotoneOn
        ⟨h₀, h.trans he.le⟩ ⟨h₀.trans h, he.le⟩ h)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (e.weight_nonneg i)]
    exact mul_le_mul_of_nonneg_left
      ((ρ i).abs_sub_vonNeumannEntropy_le_qaryEntropy (σ i)) (e.weight_nonneg i)
  rw [min_eq_left he.le] at ha ⊢
  rw [holevoChi, holevoChi, sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add ha hb)

namespace QuantumChannel

variable [Nontrivial H.state] (Φ Ψ : QuantumChannel H K)

private lemma sub_holevoChi_le_of_forall_pure
    (h : ∀ v : UnitState H,
      (Φ.map (Density.pure v)).traceDistance (Ψ.map (Density.pure v)) ≤ ε) :
    Φ.holevoChi - Ψ.holevoChi ≤ holevoContinuityBound (Module.finrank ℂ K.state) ε := by
  obtain ⟨α, _, w, v, _, hv⟩ := Φ.exists_holevoChi_eq
  let e := Ensemble.ofPure w v
  have hm := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h (v i)) (e.weight_nonneg i)
  rw [← Finset.sum_mul, e.sum_weight, one_mul] at hm
  rw [← hv]
  exact (sub_le_sub_left (Ψ.le_holevoChi e) _).trans
    ((le_abs_self _).trans (e.abs_sub_holevoChi_map_le Φ Ψ hm))

/-- Uniform closeness on pure inputs controls the optimized single-use Holevo information. -/
theorem abs_sub_holevoChi_le_of_forall_pure
    (h : ∀ v : UnitState H,
      (Φ.map (Density.pure v)).traceDistance (Ψ.map (Density.pure v)) ≤ ε) :
    |Φ.holevoChi - Ψ.holevoChi| ≤ holevoContinuityBound (Module.finrank ℂ K.state) ε := by
  refine abs_sub_le_iff.mpr ⟨Φ.sub_holevoChi_le_of_forall_pure Ψ h,
    Ψ.sub_holevoChi_le_of_forall_pure Φ fun v => ?_⟩
  rw [Density.traceDistance_comm]
  exact h v

/-- Stability of product-state capacity in nats per use. No reference system is needed. -/
theorem abs_sub_productStateCapacity_le_of_forall_pure
    (h : ∀ v : UnitState H,
      (Φ.map (Density.pure v)).traceDistance (Ψ.map (Density.pure v)) ≤ ε) :
    |Φ.productStateCapacity - Ψ.productStateCapacity| ≤
      holevoContinuityBound (Module.finrank ℂ K.state) ε := by
  rw [productStateCapacity_eq_holevoChi, productStateCapacity_eq_holevoChi]
  exact Φ.abs_sub_holevoChi_le_of_forall_pure Ψ h

end QuantumChannel

end Qudit
