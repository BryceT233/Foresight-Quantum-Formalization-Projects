/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch12/Problem12_2.lean: strict increase of Holevo information under formal copying.
AxQM/Postulates/API/TwoPureMixtureEntropy.lean: compute entropy via the reference qubit.
Here its first two spectral moments determine the entropy.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Entropy.Holevo
public import FQFP.CQM.Qudit.State.Purification.Mixture
public import FQFP.CQM.Qudit.Classical.Distribution
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Holevo information of two equiprobable pure states

The reference qubit of the ensemble purification has eigenvalues
`(1 ± ‖⟪u,v⟫‖)/2`. Two copies replace the overlap modulus by its square.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Qudit

private lemma expectation_self_eq_sum_sq {H : Qudit} (ρ : Density H) :
    ρ.expectation ρ.op = ∑ i, ρ.eigenvalue i ^ 2 := by
  simp only [ρ.expectation_eq_sum_eigenvalue_mul_re_inner, ρ.apply_eigenbasis,
    inner_smul_right, ρ.eigenbasis.inner_eq_one, mul_one, Complex.ofReal_re, sq]

private lemma entropy_qubit_of_sum_sq (ρ : Density Qubit) (c : ℝ)
    (hc : ∑ i, ρ.eigenvalue i ^ 2 = (1 + c ^ 2) / 2) :
    ρ.vonNeumannEntropy = Real.binEntropy ((1 + c) / 2) := by
  let e : Fin 2 ≃ Fin (Module.finrank ℂ Qubit.state) := finCongr (finrank_std 2).symm
  have hs := ρ.sum_eigenvalue
  rw [← e.sum_comp ρ.eigenvalue, Fin.sum_univ_two] at hs
  rw [← e.sum_comp (fun i => ρ.eigenvalue i ^ 2), Fin.sum_univ_two] at hc
  rw [ρ.vonNeumannEntropy_eq_sum, ← e.sum_comp (fun i => Real.negMulLog (ρ.eigenvalue i)),
    Fin.sum_univ_two, show ρ.eigenvalue (e 1) = 1 - ρ.eigenvalue (e 0) by linarith,
    ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hz : (ρ.eigenvalue (e 0) - (1 + c) / 2) * (ρ.eigenvalue (e 0) - (1 - c) / 2) = 0 := by
    rw [show ρ.eigenvalue (e 1) = 1 - ρ.eigenvalue (e 0) by linarith] at hc
    nlinarith
  rcases mul_eq_zero.mp hz with h | h
  · rw [sub_eq_zero.mp h]
  · rw [sub_eq_zero.mp h, show (1 - c) / 2 = 1 - (1 + c) / 2 by ring, Real.binEntropy_one_sub]

namespace Ensemble

variable {H : Qudit}

/-- The information of an equiprobable pure pair is binary entropy at the upper eigenvalue. -/
theorem holevoChi_uniform_pure_pair (u : Fin 2 → UnitState H) :
    (ofPure (.uniform (Fin 2)) u).holevoChi =
      Real.binEntropy ((1 + ‖inner ℂ (u 0).val (u 1).val‖) / 2) := by
  let e := ofPure (.uniform (Fin 2)) u
  let ψ := UnitState.purifyMixture (ZBasis 2) e.weight e.weight_nonneg e.sum_weight u
  let σ := (Density.pure ψ).partialTraceLeft
  have hm : (Density.pure ψ).partialTraceRight = e.mix :=
    UnitState.partialTraceRight_pure_purifyMixture ..
  have he : e.mix.nonzeroEigenvalues = σ.nonzeroEigenvalues := by
    rw [← hm]
    exact Density.nonzeroEigenvalues_partialTraceRight_eq_partialTraceLeft ψ
  have hχ : e.holevoChi = e.mix.vonNeumannEntropy := by
    simp [holevoChi, e, ofPure]
  change e.holevoChi = _
  rw [hχ, e.mix.vonNeumannEntropy_eq_of_nonzeroEigenvalues_eq σ he]
  apply entropy_qubit_of_sum_sq
  rw [σ.sum_eigenvalue_eq_sum_nonzeroEigenvalues (· ^ 2) (by norm_num), ← he,
    ← e.mix.sum_eigenvalue_eq_sum_nonzeroEigenvalues (· ^ 2) (by norm_num),
    ← expectation_self_eq_sum_sq, e.expectation_mix, e.op_mix_real]
  simp only [Density.expectation_sum, Density.expectation_smul]
  simp only [Fin.sum_univ_two, e, ofPure, weight,
    Convexity.StdSimplex.weights_uniform, Fintype.card_fin, Density.expectation_pure_pure,
    UnitState.inner_self, norm_one, one_pow, norm_inner_symm (u 1).val (u 0).val]
  norm_num
  ring

/-- Two formal copies strictly increase the information in a distinct nonorthogonal pure pair. -/
theorem holevoChi_uniform_pure_pair_lt_tensor_self (u : Fin 2 → UnitState H)
    (h₀ : 0 < ‖inner ℂ (u 0).val (u 1).val‖) (h₁ : ‖inner ℂ (u 0).val (u 1).val‖ < 1) :
    (ofPure (.uniform (Fin 2)) u).holevoChi <
      (ofPure (.uniform (Fin 2)) (fun i => (u i).tensor (u i))).holevoChi := by
  rw [holevoChi_uniform_pure_pair, holevoChi_uniform_pure_pair, UnitState.coe_tensor,
    UnitState.coe_tensor, TensorProduct.inner_tmul, norm_mul]
  apply Real.binEntropy_strictAntiOn
  · constructor <;>
      nlinarith [mul_self_lt_mul_self h₀.le h₁, sq_nonneg ‖inner ℂ (u 0).val (u 1).val‖]
  · constructor <;> linarith
  · nlinarith [mul_pos h₀ (sub_pos.mpr h₁)]

end Ensemble

end Qudit
