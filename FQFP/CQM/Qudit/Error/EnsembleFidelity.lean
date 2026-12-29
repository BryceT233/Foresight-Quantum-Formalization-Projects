/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch9/Exercise9_23.lean
  ensembleAvgFidelity, ensembleAvgFidelity_le_one and ensembleAvgFidelity_eq_one_iff
  become Ensemble.averageFidelity, averageFidelity_le_one and averageFidelity_eq_one_iff.
  We use bundled probabilities and compare the average with entanglement fidelity
  by concentrating the Kraus expectations of the mixture.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.EntanglementFidelity
public import FQFP.CQM.Qudit.State.Ensemble
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-!
# Average fidelity of a quantum source

Nielsen and Chuang, equation (9.127) and Exercise 9.23. The average uses squared
root fidelities. Only the comparison with entanglement fidelity needs a channel.
-/

@[expose] public noncomputable section

namespace Qudit.Ensemble

variable {H : Qudit} {ι : Type*} [Fintype ι] (e : Ensemble H ι)

/-- The expected squared fidelity between the emitted and returned states. -/
def averageFidelity (E : Density H → Density H) : ℝ :=
  ∑ i, e.weight i * (E (e.state i)).fidelity (e.state i) ^ 2

/-- Average fidelity is nonnegative, including for sources with unused labels. -/
theorem averageFidelity_nonneg (E : Density H → Density H) : 0 ≤ e.averageFidelity E :=
  Finset.sum_nonneg fun i _ => mul_nonneg (e.weight_nonneg i) (sq_nonneg _)

private lemma term_le_weight (E : Density H → Density H) (i : ι) :
    e.weight i * (E (e.state i)).fidelity (e.state i) ^ 2 ≤ e.weight i :=
  mul_le_of_le_one_right (e.weight_nonneg i)
    (pow_le_one₀ (Density.fidelity_nonneg ..) (Density.fidelity_le_one ..))

/-- The expected squared fidelity is at most one. -/
theorem averageFidelity_le_one (E : Density H → Density H) : e.averageFidelity E ≤ 1 :=
  (Finset.sum_le_sum fun i _ => e.term_le_weight E i).trans_eq e.sum_weight

/-- Perfect average fidelity means exact recovery on every positive-probability label. -/
theorem averageFidelity_eq_one_iff (E : Density H → Density H) :
    e.averageFidelity E = 1 ↔ ∀ i, 0 < e.weight i → E (e.state i) = e.state i := by
  rw [averageFidelity, ← e.sum_weight, Finset.sum_eq_sum_iff_of_le fun i _ => e.term_le_weight E i]
  constructor
  · intro h i hi
    apply (Density.fidelity_eq_one_iff ..).mp
    apply (sq_eq_sq₀ (Density.fidelity_nonneg ..) zero_le_one).mp
    rw [one_pow]
    exact (mul_eq_left₀ hi.ne').mp (h i (Finset.mem_univ _))
  intro h i _
  rcases (e.weight_nonneg i).eq_or_lt with hi | hi
  · rw [← hi, zero_mul]
  · rw [h i hi, Density.fidelity_self, one_pow, mul_one]

/-- Forgetting the label averages complex expectations, also for non-Hermitian operators. -/
theorem expectationComplex_mix (A : Operator H) :
    e.mix.expectationComplex A = ∑ i, e.weight i • (e.state i).expectationComplex A := by
  simp only [Density.expectationComplex, op_mix, Finset.mul_sum, mul_smul_comm,
    Operator.trace, map_sum, map_smul, Complex.real_smul, smul_eq_mul]

/-- Entanglement fidelity is convex in the input density. -/
theorem entanglementFidelity_mix_le (Φ : QuantumChannel H H) :
    e.mix.entanglementFidelity Φ ≤ ∑ i, e.weight i * (e.state i).entanglementFidelity Φ := by
  obtain ⟨_ | n, f, hf, _⟩ := Φ.exists_kraus
  · simp [Density.entanglementFidelity_eq_sum _ Φ f hf]
  obtain ⟨g, hg, _, he⟩ := e.mix.exists_kraus_entanglementFidelity_eq Φ f hf 0
  rw [he, expectationComplex_mix]
  have hc : ConvexOn ℝ Set.univ (fun x : ℂ => ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  refine (hc.map_sum_le (p := fun i => (e.state i).expectationComplex (g 0))
    (fun i _ => e.weight_nonneg i) e.sum_weight (fun _ _ => Set.mem_univ _)).trans ?_
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((e.state i).norm_expectationComplex_sq_le_entanglementFidelity Φ g hg 0) (e.weight_nonneg i)

/-- A guarantee on the purification holds on average for every ensemble of its marginal. -/
theorem entanglementFidelity_le_averageFidelity (Φ : QuantumChannel H H) :
    e.mix.entanglementFidelity Φ ≤ e.averageFidelity Φ.map :=
  (e.entanglementFidelity_mix_le Φ).trans <| Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ((e.state i).entanglementFidelity_le_fidelity_sq Φ)
      (e.weight_nonneg i)

end Qudit.Ensemble
