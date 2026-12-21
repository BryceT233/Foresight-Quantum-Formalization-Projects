/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Classical.Independent
public import FQFP.CQM.Qudit.Entropy.VonNeumann.Typical
public import FQFP.CQM.Qudit.State.Ensemble

/-! # Entropy of independent preparations

A random word has two sources of variation in spectral surprisal. Each prepared
state has its own entropy variance, and its entropy varies with the classical label.
Both contributions are additive across sites.
-/

@[expose] public noncomputable section

namespace Qudit

variable {H : Qudit} {α : Type*} [Fintype α] {n : ℕ}

namespace Density

lemma entropyVariance_nonneg (ρ : Density H) : 0 ≤ ρ.entropyVariance :=
  Finset.sum_nonneg fun i _ => mul_nonneg (ρ.eigenvalue_nonneg i) (sq_nonneg _)

lemma vonNeumannEntropy_product (ρ : Fin n → Density H) :
    (product ρ).vonNeumannEntropy = ∑ i, (ρ i).vonNeumannEntropy := by
  induction n with
  | zero =>
    change tensorUnit.vonNeumannEntropy = _
    simp [tensorUnit, vonNeumannEntropy_pure]
  | succ n ih =>
    change ((ρ 0).tensor (product (Fin.tail ρ))).vonNeumannEntropy = _
    rw [vonNeumannEntropy_tensor, ih, Fin.sum_univ_succ]
    rfl

lemma entropyVariance_product (ρ : Fin n → Density H) :
    (product ρ).entropyVariance = ∑ i, (ρ i).entropyVariance := by
  induction n with
  | zero =>
    have h := tensorUnit.entropyVariance_tensorPower 0
    change (tensorUnit.tensor tensorUnit).entropyVariance = _ at h
    change tensorUnit.entropyVariance = _
    simpa [entropyVariance_tensor] using h
  | succ n ih =>
    change ((ρ 0).tensor (product (Fin.tail ρ))).entropyVariance = _
    rw [entropyVariance_tensor, ih, Fin.sum_univ_succ]
    rfl

lemma entropyVariance_tensorCopies (ρ : Density H) (n : ℕ) :
    (ρ.tensorCopies n).entropyVariance = n * ρ.entropyVariance := by
  rw [← product_const, entropyVariance_product]
  simp

end Density

namespace Ensemble

variable (e : Ensemble H α)

/-- Independently sample and prepare one state at each site of a word. -/
def iid (n : ℕ) : Ensemble (tensorCopies H n) (Fin n → α) :=
  ⟨e.distribution.iid n, fun w => Density.product fun i => e.state (w i)⟩

lemma mix_iid (n : ℕ) : (e.iid n).mix = e.mix.tensorCopies n := by
  induction n with
  | zero => exact (e.iid 0).mix_eq_of_state_eq _ fun _ _ => rfl
  | succ n ih =>
    let f := Fin.consEquiv (fun _ : Fin (n + 1) => α)
    have h : (e.iid (n + 1)).reindex f = e.tensor (e.iid n) := by
      apply Ensemble.ext
      · apply Convexity.StdSimplex.ext
        ext x
        change (∏ i, e.weight (f x i)) = e.weight x.1 * ∏ i, e.weight (x.2 i)
        simp [f, Fin.prod_univ_succ]
      · funext x
        change ((e.state (f x 0)).tensor (Density.product (fun i => e.state (f x i.succ)))) =
          (e.state x.1).tensor (Density.product (fun i => e.state (x.2 i)))
        simp [f]
    rw [← mix_reindex _ f, h]
    exact (e.mix_tensor (e.iid n)).trans (congrArg (Density.tensor e.mix) ih)

/-- Average spectral variance plus the variance of the conditional entropies. -/
def conditionalEntropyVariance : ℝ :=
  let μ := ∑ a, e.weight a * (e.state a).vonNeumannEntropy
  ∑ a, e.weight a * ((e.state a).entropyVariance + ((e.state a).vonNeumannEntropy - μ) ^ 2)

/-- The expected squared deviation of spectral surprisal from the block mean. -/
theorem sum_iid_entropyVariance (n : ℕ) :
    let μ := ∑ a, e.weight a * (e.state a).vonNeumannEntropy
    ∑ w, (e.iid n).weight w * (((e.iid n).state w).entropyVariance +
        (((e.iid n).state w).vonNeumannEntropy - n * μ) ^ 2) =
      n * e.conditionalEntropyVariance := by
  intro μ
  let f a := (e.state a).vonNeumannEntropy - μ
  have hf : ∑ a, e.distribution.weights a * f a = 0 := by
    simp [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ, weight]
  have hs (w : Fin n → α) :
      ((e.iid n).state w).vonNeumannEntropy - n * μ = ∑ i, f (w i) := by
    simp [iid, Density.vonNeumannEntropy_product, f, Finset.sum_sub_distrib]
  have hv : ∑ w, (e.iid n).weight w * ((e.iid n).state w).entropyVariance =
      n * ∑ a, e.weight a * (e.state a).entropyVariance := by
    simp only [iid, weight, Density.entropyVariance_product, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [e.distribution.sum_iid_eval (f := fun a => (e.state a).entropyVariance)]
    simp [Finset.mul_sum]
  simp only [hs, mul_add, Finset.sum_add_distrib, hv]
  rw [show ∑ w, (e.iid n).weight w * (∑ i, f (w i)) ^ 2 =
      n * ∑ a, e.weight a * f a ^ 2 from e.distribution.sum_iid_sq n f hf]
  simp only [conditionalEntropyVariance, mul_add, Finset.sum_add_distrib, f, μ]

end Ensemble

end Qudit
