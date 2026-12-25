/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

/-
the-matter-lab/fqchem @ a4e0da36f74e29b52dd3681a57dc1938bb3d0b36
FQChem/Properties/ResponseAndEstimation/ClassicalShadows.lean
estimate, unbiased and secondMoment motivate predict, mean_predict and secondMoment.
We count compatible settings for words with identities and use the full Born readout.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Circuit.PauliString.Sampling
public import FQFP.CQM.Qudit.Measurement.Randomized
public import FQFP.Probability.Moments.MedianOfMeans

/-! # Simultaneous prediction from random product Pauli measurements -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Qudit Qudit.PauliString Convexity MedianOfMeans

namespace QuantumProgram.PauliString.ClassicalShadows

/-- Compatibility is decidable by inspecting the finitely many local axes. -/
local instance {n : ℕ} (s : Fin n → Fin 3) (p : Fin n → Fin 4) : Decidable (Observes s p) := by
  unfold Observes
  infer_instance

variable {n : ℕ} (g : Fin n → Fin 4) (ρ : Density (RegisterSpace n))

/-- The measured axes and the full string of outcomes are shared by all predictions. -/
abbrev Record (n : ℕ) := (Fin n → Fin 3) × (Fin n → Fin 2)

/-- One independent uniform axis per qubit, followed by a joint Born measurement. -/
def law : Measure (Record n) :=
  ((POVM.randomized (StdSimplex.uniform _) readout).bornPMF ρ).toMeasure

instance : IsProbabilityMeasure (law ρ) := by unfold law; infer_instance

/-- Only sites in the support must match. -/
theorem count_observes :
    (Finset.univ.filter fun s => Observes s g).card * 3 ^ weight g = 3 ^ n := by
  obtain ⟨t, ht⟩ := exists_setting g
  let choices (i : Fin n) : Finset (Fin 3) := if g i = 0 then Finset.univ else {t i}
  have he : (Finset.univ.filter fun s => Observes s g) = Fintype.piFinset choices := by
    ext s
    rw [Finset.mem_filter, Fintype.mem_piFinset, and_iff_right (Finset.mem_univ _), Observes]
    apply forall_congr'
    intro i
    by_cases hi : g i = 0
    · simp [choices, hi]
    simp only [choices, hi, false_or, ↓reduceIte, Finset.mem_singleton]
    rw [(ht i).resolve_left hi, Fin.succ_inj, eq_comm]
  rw [he, Fintype.card_piFinset, weight, support, ← Finset.prod_const, Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  calc
    _ = ∏ _i : Fin n, 3 := Finset.prod_congr rfl fun i _ => by
      by_cases hi : g i = 0 <;> simp [choices, hi]
    _ = _ := by simp

/-- Inverse probability weighting of the parity on a compatible readout. -/
def predict (a : Record n) : ℝ :=
  if Observes a.1 g then 3 ^ weight g * score a.1 g a.2 else 0

private theorem integral_of_compatible (f : Record n → ℝ) (u : ℝ)
    (hf : ∀ s, (∑ x, f (s, x) * (readout s).probability ρ x) =
      if Observes s g then 3 ^ weight g * u else 0) :
    ∫ a, f a ∂law ρ = u := by
  rw [law, POVM.integral_randomized]
  simp_rw [hf, StdSimplex.weights_uniform]
  rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : ((Finset.univ.filter fun s => Observes s g).card : ℝ) * 3 ^ weight g = 3 ^ n :=
    by exact_mod_cast count_observes g
  rw [← mul_assoc _ _ u, hc]
  simp

theorem mean_predict :
    ∫ a, predict g a ∂law ρ = (observable g).expectation ρ := by
  apply integral_of_compatible g
  intro s
  by_cases hs : Observes s g
  · simp only [predict, hs, ↓reduceIte, expectation_eq_sum_readout hs, Finset.mul_sum, mul_assoc]
  · simp [predict, hs]

theorem secondMoment : ∫ a, predict g a ^ 2 ∂law ρ = 3 ^ weight g := by
  apply integral_of_compatible g
  intro s
  by_cases hs : Observes s g
  · simp only [predict, hs, ↓reduceIte, mul_pow, score_sq hs, mul_one, ← Finset.mul_sum,
      POVM.sum_probability]
    rw [sq]
  · simp [predict, hs]

/-- Every target is evaluated on exactly the same random records. -/
theorem simultaneous {T : Type*} [Fintype T] [Nonempty T] (w : T → Fin n → Fin 4)
    {k : ℕ} (hw : ∀ t, weight (w t) ≤ k) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let N := shots (3 ^ k) ε
    let K := blocks (Fintype.card T) δ
    (productLaw (law ρ) N K).real {ω | ∃ t,
      ε ≤ |median (blocks_pos _ Fintype.card_pos hδ hδ1)
        (fun b => blockMean (predict (w t)) (ω b)) - (observable (w t)).expectation ρ|} ≤ δ := by
  have lp (t : T) : MemLp (predict (w t)) 2 (law ρ) :=
    Sampling.squareIntegrable _ _
  apply iid_confidence _ _ (fun _ => measurable_of_finite _) lp _ (fun _ => mean_predict _ ρ)
    _ hε hδ hδ1
  intro t
  rw [variance_eq_sub (lp t)]
  exact (sub_le_self _ (sq_nonneg _)).trans ((secondMoment _ ρ).trans_le
    (pow_le_pow_right₀ (by norm_num) (hw t)))

end QuantumProgram.PauliString.ClassicalShadows
