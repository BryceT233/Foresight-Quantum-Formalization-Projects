/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/EntropyConcavity.lean: State.vonNeumannEntropy_mix_eq_sum_iff'
becomes Ensemble.holevoChi_eq_zero_iff, using extended relative entropy.
AxQM/NC/Ch11/Exercise11_18.lean: State.vonNeumannEntropy_mix_eq_sum_iff_forall_eq
becomes Ensemble.vonNeumannEntropy_mix_eq_sum_iff. We use the existing ensemble
support and mixture lemmas and derive the strict binary inequality.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Entropy.Holevo

/-!
# Strict concavity of von Neumann entropy

Nielsen and Chuang, Exercise 11.18, p. 517. The entropy gain is the Holevo
information. Its relative entropy terms vanish exactly when all states on the
support of the distribution agree, even when the average state is singular.
-/

public section

namespace Qudit

variable {H : Qudit} {ι : Type*} [Fintype ι]

namespace Ensemble

/-- Zero Holevo information means that every possible preparation equals the average. -/
theorem holevoChi_eq_zero_iff (e : Ensemble H ι) :
    e.holevoChi = 0 ↔ ∀ i, e.weight i ≠ 0 → e.state i = e.mix := by
  rw [le_antisymm_iff, and_iff_left e.holevoChi_nonneg, ← ENNReal.ofReal_eq_zero,
    ofReal_holevoChi, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => bot_le)]
  simp only [Finset.mem_univ, forall_const, mul_eq_zero, ENNReal.ofReal_eq_zero,
    Density.relativeEntropy_eq_zero_iff]
  exact forall_congr' fun i => by
    rw [or_iff_not_imp_left, show e.weight i ≤ 0 ↔ e.weight i = 0 from
      ⟨fun h => le_antisymm h (e.weight_nonneg i), fun h => h.le⟩]

/-- Equality in entropy concavity holds exactly when no two possible preparations differ. -/
theorem vonNeumannEntropy_mix_eq_sum_iff (e : Ensemble H ι) :
    e.mix.vonNeumannEntropy = ∑ i, e.weight i * (e.state i).vonNeumannEntropy ↔
      ∀ i j, e.weight i ≠ 0 → e.weight j ≠ 0 → e.state i = e.state j := by
  rw [← sub_eq_zero, ← holevoChi, holevoChi_eq_zero_iff]
  constructor
  · exact fun h i j hi hj => (h i hi).trans (h j hj).symm
  · exact fun h i hi => (e.mix_eq_of_state_eq _ fun j hj => h j i hj hi).symm

/-- The label carries positive Holevo information exactly when two possible states differ. -/
theorem holevoChi_pos_iff (e : Ensemble H ι) :
    0 < e.holevoChi ↔ ∃ i j, e.weight i ≠ 0 ∧ e.weight j ≠ 0 ∧ e.state i ≠ e.state j := by
  rw [lt_iff_le_and_ne, and_iff_right e.holevoChi_nonneg, ne_comm, Ne, holevoChi,
    sub_eq_zero, vonNeumannEntropy_mix_eq_sum_iff]
  push Not
  rfl

end Ensemble

/-- Any nontrivial binary mixture of distinct states gains entropy over the average. -/
theorem Density.mul_vonNeumannEntropy_add_lt (ρ σ : Density H) (h : ρ ≠ σ)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    p * ρ.vonNeumannEntropy + (1 - p) * σ.vonNeumannEntropy <
      (mix p hp.le hp'.le ρ σ).vonNeumannEntropy := by
  let e := Ensemble.ofWeights ![p, 1 - p] (by
    intro i
    fin_cases i
    · exact hp.le
    · exact sub_nonneg.mpr hp'.le) (by simp) ![ρ, σ]
  have hg := e.holevoChi_pos_iff.mpr ⟨0, 1, hp.ne', (sub_pos.mpr hp').ne', h⟩
  have hm : e.mix = mix p hp.le hp'.le ρ σ := mixture_fin_two p hp.le hp'.le ρ σ
  rw [Ensemble.holevoChi, hm, Fin.sum_univ_two, sub_pos] at hg
  exact hg

end Qudit
