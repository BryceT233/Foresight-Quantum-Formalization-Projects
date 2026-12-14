/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/ProductStateCode.lean: product encoding with an inconclusive outcome.
AxQM/Core/ProductStateCodeExpurgation.lean: retain at least half the messages.
AxQM/Core/ProductStateCapacity.lean: achievable rates for classical communication.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.TensorPower
public import FQFP.CQM.Qudit.Measurement.CoarseGrain
public import FQFP.CQM.Qudit.Channel.Holevo
public import FQFP.CQM.Qudit.Entropy.VonNeumann.Subadditivity
public import FQFP.CQM.Qudit.Entropy.VonNeumann.Composite

/-! # Classical messages over independent uses of a quantum channel

The sender may vary the input at each site. A single joint POVM decodes the entire
block and may also report an inconclusive outcome. Rates are measured in nats per use.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Filter Topology

namespace Qudit

variable {H K : Qudit} {n : ℕ} {ι : Type} [Fintype ι]

/-- Product state with a possibly different density at each site. -/
def Density.product : {m : ℕ} → (Fin m → Density H) → Density (Qudit.tensorCopies H m)
  | 0, _ => Density.tensorUnit
  | m + 1, ρ => (ρ 0).tensor (Density.product (m := m) (Fin.tail ρ))

lemma QuantumChannel.map_product (Φ : QuantumChannel H K) (ρ : Fin n → Density H) :
    (Φ.tensorCopies n).map (Density.product ρ) = Density.product (fun i => Φ.map (ρ i)) := by
  induction n with
  | zero => exact QuantumChannel.map_id _
  | succ n ih =>
    change (Φ.tensor (Φ.tensorCopies n)).map ((ρ 0).tensor (Density.product (Fin.tail ρ))) = _
    rw [QuantumChannel.map_tensor, ih]
    rfl

/-- Subadditivity for product states with a shared classical label. The average
state may have correlations between the two systems. -/
lemma Ensemble.holevoChi_tensor_same_label_le (w : Convexity.StdSimplex ℝ ι)
    (ρ : ι → Density H) (σ : ι → Density K) :
    (Ensemble.mk w (fun i => (ρ i).tensor (σ i))).holevoChi ≤
      (Ensemble.mk w ρ).holevoChi + (Ensemble.mk w σ).holevoChi := by
  let e := Ensemble.mk w (fun i => (ρ i).tensor (σ i))
  have hr : e.mix.partialTraceRight = (Ensemble.mk w ρ).mix := by
    rw [← QuantumChannel.map_partialTraceRight, ← Ensemble.mix_map]
    simp only [e, Ensemble.map, QuantumChannel.map_partialTraceRight,
      Density.partialTraceRight_tensor]
  have hl : e.mix.partialTraceLeft = (Ensemble.mk w σ).mix := by
    rw [← QuantumChannel.map_partialTraceLeft, ← Ensemble.mix_map]
    simp only [e, Ensemble.map, QuantumChannel.map_partialTraceLeft,
      Density.partialTraceLeft_tensor]
  have h := e.mix.vonNeumannEntropy_le_add_marginals
  rw [hr, hl] at h
  simp only [Ensemble.holevoChi, Ensemble.weight, Density.vonNeumannEntropy_tensor,
    mul_add, Finset.sum_add_distrib]
  rw [sub_add_sub_comm]
  exact sub_le_sub h le_rfl

/-- A common message may correlate all sites. The total Holevo information is
still bounded by the number of independent channel uses times the single-use optimum. -/
theorem QuantumChannel.holevoChi_product_le (Φ : QuantumChannel H K)
    (w : Convexity.StdSimplex ℝ ι) (ρ : ι → Fin n → Density H) :
    (Ensemble.mk w (fun i => Density.product (fun j => Φ.map (ρ i j)))).holevoChi ≤
      n * Φ.holevoChi := by
  induction n with
  | zero =>
    change (Ensemble.mk w (fun _ => Density.tensorUnit)).holevoChi ≤ (↑(0 : ℕ) : ℝ) * _
    rw [Ensemble.holevoChi, Ensemble.mix_const]
    simp only [Ensemble.weight, ← Finset.sum_mul, w.total_of_fintype, one_mul,
      sub_self, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ Φ.holevoChi]
    exact (Ensemble.holevoChi_tensor_same_label_le w (fun i => Φ.map (ρ i 0))
      (fun i => Density.product (m := n) (fun j => Φ.map (ρ i j.succ)))).trans
        (add_le_add (Φ.le_holevoChi (Ensemble.mk w (fun i => ρ i 0)))
          (ih (fun i => Fin.tail (ρ i))))

/-- A product encoder and a joint decoder with a separate failure outcome. -/
structure ProductStateCode (H K : Qudit) (n : ℕ) (ι : Type) [Fintype ι] where
  /-- Inputs for each message and site. -/
  encode : ι → Fin n → Density H
  /-- `none` denotes a decoding failure. -/
  decode : POVM (tensorCopies K n) (Option ι)

namespace ProductStateCode

variable (c : ProductStateCode H K n ι) (Φ : QuantumChannel H K)

/-- Error conditional on the transmitted message. -/
def error (i : ι) : ℝ :=
  1 - c.decode.probability ((Φ.tensorCopies n).map (Density.product (c.encode i))) (some i)

/-- Mean decoding error for uniformly distributed messages. -/
def averageError : ℝ := (∑ i, c.error Φ i) / Fintype.card ι

/-- Worst conditional error. -/
def maxError : ℝ := ⨆ i, c.error Φ i

lemma error_nonneg (i : ι) : 0 ≤ c.error Φ i := sub_nonneg.mpr (POVM.probability_le_one ..)

lemma averageError_le_maxError [Nonempty ι] : c.averageError Φ ≤ c.maxError Φ := by
  rw [averageError, div_le_iff₀ (by positivity : 0 < (Fintype.card ι : ℝ))]
  simpa [maxError, mul_comm] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => le_ciSup (Set.finite_range (c.error Φ)).bddAbove i)

/-- Information extracted by this decoder is bounded by the block channel's Holevo quantity. -/
theorem information_le (w : Convexity.StdSimplex ℝ ι) :
    let e := Ensemble.mk w (fun i => Density.product (c.encode i))
    (e.map (Φ.tensorCopies n)).measuredMutualInfo c.decode ≤ (Φ.tensorCopies n).holevoChi :=
  (Φ.tensorCopies n).measuredMutualInfo_le _ _

/-- A joint decoder cannot extract more than the sum of the single-use bounds. -/
theorem information_le_mul_holevoChi (w : Convexity.StdSimplex ℝ ι) :
    let e := Ensemble.mk w (fun i => Density.product (c.encode i))
    (e.map (Φ.tensorCopies n)).measuredMutualInfo c.decode ≤ n * Φ.holevoChi := by
  intro e
  apply ((e.map (Φ.tensorCopies n)).measuredMutualInfo_le_holevoChi c.decode).trans
  simp only [e, Ensemble.map, QuantumChannel.map_product]
  exact Φ.holevoChi_product_le w c.encode

/-- Rejected messages are merged into the inconclusive outcome. -/
def restrict (s : Finset ι) : ProductStateCode H K n s := by
  classical
  exact ⟨fun i => c.encode i, c.decode.coarseGrain (fun x =>
    x.bind fun i => if hi : i ∈ s then some (⟨i, hi⟩ : s) else none)⟩

lemma error_restrict (s : Finset ι) (i : s) : (c.restrict s).error Φ i = c.error Φ i := by
  classical
  unfold error restrict
  congr 1
  apply POVM.probability_coarseGrain_singleton
  ext x
  cases x with
  | none => simp
  | some j =>
    by_cases hj : j ∈ s
    · simp [hj, Subtype.ext_iff]
    · have hji : j ≠ i.val := fun h => hj (h ▸ i.property)
      simp [hj, hji]

/-- Expurgation turns average error into a uniform error guarantee at a loss of
at most a factor two in message count. -/
theorem exists_expurgated [Nonempty ι] :
    ∃ s : Finset ι, Fintype.card ι ≤ 2 * s.card ∧
      (c.restrict s).maxError Φ ≤ 2 * c.averageError Φ := by
  classical
  let s := Finset.univ.filter fun i => c.error Φ i ≤ 2 * c.averageError Φ
  have ha : 0 ≤ c.averageError Φ :=
    div_nonneg (Finset.sum_nonneg fun i _ => c.error_nonneg Φ i) (by positivity)
  refine ⟨s, ?_, Real.iSup_le (fun i => ?_) (by positivity)⟩
  · have hs : ∑ i, c.error Φ i = Fintype.card ι * c.averageError Φ := by
      rw [averageError, mul_div_cancel₀ _ (by positivity : (Fintype.card ι : ℝ) ≠ 0)]
    by_cases h : sᶜ = ∅
    · have hcard := Finset.card_add_card_compl s
      rw [h, Finset.card_empty] at hcard
      lia
    have hl : ∑ _i ∈ sᶜ, 2 * c.averageError Φ < ∑ i, c.error Φ i := by
      apply lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty (Finset.nonempty_iff_ne_empty.mpr h)
        (fun i hi => show 2 * c.averageError Φ < c.error Φ i by simpa [s] using hi))
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        c.error_nonneg Φ i
    rw [Finset.sum_const, nsmul_eq_mul, hs, ← mul_assoc] at hl
    have ht : (sᶜ : Finset ι).card * 2 < Fintype.card ι := by
      exact_mod_cast lt_of_mul_lt_mul_right hl ha
    have := Finset.card_add_card_compl s
    lia
  · rw [error_restrict]
    exact (Finset.mem_filter.mp i.property).2

end ProductStateCode

namespace QuantumChannel

/-- Reliable communication by product encoders and joint decoding at rate R nats per use. -/
def AchievesProductStateRate (Φ : QuantumChannel H K) (R : ℝ) : Prop :=
  ∃ c : (m : ℕ) → ProductStateCode H K m (Fin ⌈Real.exp (m * R)⌉₊),
    Tendsto (fun m => (c m).maxError Φ) atTop (𝓝 0)

/-- Classical capacity with product inputs, in nats per use. -/
def productStateCapacity (Φ : QuantumChannel H K) : ℝ :=
  sSup {R | Φ.AchievesProductStateRate R}

end QuantumChannel
end Qudit
