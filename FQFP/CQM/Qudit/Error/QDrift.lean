/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.QDrift
public import FQFP.CQM.Qudit.Error.Channel
public import FQFP.CQM.Qudit.Error.HamiltonianConjugation

/-!
# Error of strength-weighted Hamiltonian sampling

The sampled and exact channels have the same first derivative at zero.
Their two Taylor remainders give the full diamond norm constant four.
Independent repetitions accumulate this error linearly, even with a reference system.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace Qudit

noncomputable section

open QuantumChannel

variable {H : Qudit} {ι : Type*} [Fintype ι]

variable (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ)
  (hh : ∀ i, 0 ≤ h i) (hpos : 0 < ∑ i, h i) (hK : ∀ i, ‖(K i).val‖ ≤ 1)

include hK

/-- Single-step qDRIFT error on an arbitrary operator with any finite reference system. -/
theorem traceNorm_amplify_qDriftStep_sub_le (s : ℝ) (R : Qudit) (X : Operator (H ⊗ R)) :
    LinearMap.traceNorm ((qDriftStep K h hh hpos s).toSuperoperator.amplify R X -
      (ofUnitary (hamiltonianRotation (∑ i, h i • K i) s)).toSuperoperator.amplify
        R X) ≤ 4 * ((∑ i, h i) * s) ^ 2 * LinearMap.traceNorm X := by
  let L := ∑ i, h i
  let p i := h i / L
  let total := ∑ i, h i • K i
  let F (A : selfAdjoint (Operator H)) (u : ℝ) :=
    (ofUnitary (hamiltonianRotation A u)).toSuperoperator.amplify R X
  let D : selfAdjoint (Operator H) →ₗ[ℝ] Operator (H ⊗ R) :=
    (LinearMap.mulRight ℝ X - LinearMap.mulLeft ℝ X) ∘ₗ
      ((Operator.tensorOneHom H R).toAlgHom.toLinearMap.restrictScalars ℝ) ∘ₗ
      ((-Complex.I) • (selfAdjoint.submodule ℝ (Operator H)).subtype)
  let rem A u := F A u - X - u • D A
  have hp i : 0 ≤ p i := div_nonneg (hh i) hpos.le
  have hs : ∑ i, p i = 1 := by simp only [p, ← Finset.sum_div, L, div_self hpos.ne']
  have hconst : ∑ i, p i • X = X := by rw [← Finset.sum_smul, hs, one_smul]
  have hlin : ∑ i, p i • ((L * s) • D (K i)) = s • D total := by
    simp only [total, map_sum, map_smul, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    dsimp [p, L]
    field_simp [hpos.ne']
  have hmix : (qDriftStep K h hh hpos s).toSuperoperator.amplify R X =
      ∑ i, p i • F (K i) (L * s) := by
    rw [← Superoperator.amplifyLinear_apply, toSuperoperator_qDriftStep, map_sum,
      LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply]
    simp only [Complex.coe_smul, Superoperator.amplifyLinear_apply]
    rfl
  have hdiff : (qDriftStep K h hh hpos s).toSuperoperator.amplify R X - F total s =
      (∑ i, p i • rem (K i) (L * s)) - rem total s := by
    rw [hmix]
    simp only [rem, smul_sub, Finset.sum_sub_distrib, hconst, hlin]
    abel
  have htotal : ‖total.val‖ ≤ L := by
    change ‖∑ i, h i • K i‖ ≤ L
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hh i)]
    exact mul_le_of_le_one_right (hh i) (hK i)
  have hrem (A : selfAdjoint (Operator H)) (u : ℝ) :
      LinearMap.traceNorm (rem A u) ≤ 2 * u ^ 2 * ‖A.val‖ ^ 2 * LinearMap.traceNorm X :=
    traceNorm_amplify_hamiltonianRotation_sub_linear_le A R u X
  have hX := LinearMap.traceNorm_nonneg X
  let b := 2 * (L * s) ^ 2 * LinearMap.traceNorm X
  have hbranch (i : ι) : LinearMap.traceNorm (rem (K i) (L * s)) ≤ b := by
    refine (hrem _ _).trans ?_
    dsimp only [b]
    calc
      _ ≤ 2 * (L * s) ^ 2 * 1 ^ 2 * LinearMap.traceNorm X := by gcongr; exact hK i
      _ = _ := by ring
  have hideal : LinearMap.traceNorm (rem total s) ≤ b := by
    refine (hrem _ _).trans ?_
    calc
      _ ≤ 2 * s ^ 2 * L ^ 2 * LinearMap.traceNorm X := by gcongr
      _ = _ := by dsimp only [b]; ring
  have hmean := LinearMap.traceNorm_weighted_sum_le p hp hs _ hbranch
  simp only [Complex.coe_smul] at hmean
  change LinearMap.traceNorm (_ - F total s) ≤ _
  rw [hdiff, sub_eq_add_neg]
  refine (LinearMap.traceNorm_add_le _ _).trans ?_
  rw [LinearMap.traceNorm_neg]
  exact (add_le_add hmean hideal).trans_eq (by dsimp only [b, L]; ring)

/-- Full diamond norm error of a single physical time slice. -/
theorem diamondNorm_qDriftStep_sub_le (s : ℝ) :
    ((qDriftStep K h hh hpos s).toSuperoperator -
      (ofUnitary (hamiltonianRotation (∑ i, h i • K i) s)).toSuperoperator).diamondNorm ≤
        4 * ((∑ i, h i) * s) ^ 2 := by
  apply Superoperator.diamondNorm_le
  intro X hX
  rw [Superoperator.amplify_sub_apply]
  exact (traceNorm_amplify_qDriftStep_sub_le K h hh hpos hK s H X).trans
    (mul_le_of_le_one_right (by positivity) hX)

/-- Full-time trace-norm error for arbitrary inputs, including operators on a reference system. -/
theorem traceNorm_amplify_qDriftStep_pow_sub_le (t : ℝ) {n : ℕ} (hn : 0 < n)
    (R : Qudit) (X : Operator (H ⊗ R)) :
    LinearMap.traceNorm (((qDriftStep K h hh hpos (t / n)).toSuperoperator ^ n).amplify R X -
      (ofUnitary (hamiltonianRotation (∑ i, h i • K i) t)).toSuperoperator.amplify
        R X) ≤ 4 * ((∑ i, h i) * t) ^ 2 / n * LinearMap.traceNorm X := by
  let s := t / n
  let Φ := (qDriftStep K h hh hpos s).toSuperoperator
  let U := hamiltonianRotation (∑ i, h i • K i) s
  rw [hamiltonianRotation_eq_pow_of_div _ t hn, toSuperoperator_ofUnitary_pow,
    Superoperator.amplify_pow, Superoperator.amplify_pow]
  have hstep (Y : Operator (H ⊗ R)) (hY : LinearMap.traceNorm Y ≤ LinearMap.traceNorm X) :
      LinearMap.traceNorm (Φ.amplify R Y - (ofUnitary U).toSuperoperator.amplify
        R Y) ≤ 4 * ((∑ i, h i) * s) ^ 2 * LinearMap.traceNorm X :=
    (traceNorm_amplify_qDriftStep_sub_le K h hh hpos hK s R Y).trans
      (mul_le_mul_of_nonneg_left hY (by positivity))
  refine (Superoperator.traceNorm_pow_sub_pow_le_of_step _ _ n
    (traceNorm_amplify_randomUnitary_le _ _ _ _ R)
    (traceNorm_amplify_ofUnitary_le U R) hstep X le_rfl).trans_eq ?_
  dsimp only [s]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- Full diamond norm error after independent qDRIFT steps covering time `t`. -/
theorem diamondNorm_qDriftStep_pow_sub_le (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ((qDriftStep K h hh hpos (t / n)).toSuperoperator ^ n -
      (ofUnitary (hamiltonianRotation (∑ i, h i • K i) t)).toSuperoperator).diamondNorm ≤
        4 * ((∑ i, h i) * t) ^ 2 / n := by
  apply Superoperator.diamondNorm_le
  intro X hX
  rw [Superoperator.amplify_sub_apply]
  exact (traceNorm_amplify_qDriftStep_pow_sub_le K h hh hpos hK t hn H X).trans
    (mul_le_of_le_one_right (by positivity) hX)

/-- Single-step diamond distance in the half-norm convention. -/
theorem half_diamondNorm_qDriftStep_sub_le (s : ℝ) :
    ((qDriftStep K h hh hpos s).toSuperoperator -
      (ofUnitary (hamiltonianRotation (∑ i, h i • K i) s)).toSuperoperator).diamondNorm / 2 ≤
        2 * ((∑ i, h i) * s) ^ 2 := by
  linarith only [diamondNorm_qDriftStep_sub_le K h hh hpos hK s]

/-- Full-time diamond distance in the half-norm convention, with no exponential loss. -/
theorem half_diamondNorm_qDriftStep_pow_sub_le (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ((qDriftStep K h hh hpos (t / n)).toSuperoperator ^ n -
      (ofUnitary (hamiltonianRotation (∑ i, h i • K i) t)).toSuperoperator).diamondNorm / 2 ≤
        2 * ((∑ i, h i) * t) ^ 2 / n := by
  refine (div_le_div_of_nonneg_right (diamondNorm_qDriftStep_pow_sub_le K h hh hpos hK t hn)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  ring

/-- Campbell's single-step bound with its exponential factor, valid for either time direction. -/
theorem half_diamondNorm_qDriftStep_sub_le_exp (s : ℝ) :
    ((qDriftStep K h hh hpos s).toSuperoperator -
      (ofUnitary (hamiltonianRotation (∑ i, h i • K i) s)).toSuperoperator).diamondNorm / 2 ≤
        2 * ((∑ i, h i) * s) ^ 2 * Real.exp (2 * (∑ i, h i) * |s|) :=
  (half_diamondNorm_qDriftStep_sub_le K h hh hpos hK s).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))

/-- Campbell's full-time diamond distance bound with the exponential factor per time slice. -/
theorem half_diamondNorm_qDriftStep_pow_sub_le_exp (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ((qDriftStep K h hh hpos (t / n)).toSuperoperator ^ n -
      (ofUnitary (hamiltonianRotation (∑ i, h i • K i) t)).toSuperoperator).diamondNorm / 2 ≤
        2 * ((∑ i, h i) * t) ^ 2 / n * Real.exp (2 * (∑ i, h i) * |t| / n) :=
  (half_diamondNorm_qDriftStep_pow_sub_le K h hh hpos hK t hn).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))

/-- Trace distance between the averaged qDRIFT output state and the ideal output state. -/
theorem traceDistance_qDriftStep_iterate_le (t : ℝ) {n : ℕ} (hn : 0 < n) (ρ : Density H) :
    (((qDriftStep K h hh hpos (t / n)).map^[n]) ρ).traceDistance
      ((ofUnitary (hamiltonianRotation (∑ i, h i • K i) t)).map ρ) ≤
        2 * ((∑ i, h i) * t) ^ 2 / n := by
  rw [Density.traceDistance, op_iterate_map, op_map,
    ← LinearMap.sub_apply]
  exact (div_le_div_of_nonneg_right (Superoperator.traceNorm_apply_density_le_diamondNorm _ ρ)
    (by norm_num)).trans (half_diamondNorm_qDriftStep_pow_sub_le K h hh hpos hK t hn)

/-- Error in the probability of any finite POVM event after averaged qDRIFT evolution. -/
theorem abs_sum_probability_qDriftStep_iterate_sub_le {κ : Type*} [Fintype κ]
    (M : POVM H κ) (S : Finset κ) (t : ℝ) {n : ℕ} (hn : 0 < n) (ρ : Density H) :
    |(∑ k ∈ S, M.probability (((qDriftStep K h hh hpos (t / n)).map^[n]) ρ) k) -
      ∑ k ∈ S, M.probability
        ((ofUnitary (hamiltonianRotation (∑ i, h i • K i) t)).map ρ) k| ≤
          2 * ((∑ i, h i) * t) ^ 2 / n :=
  (M.abs_sum_probability_sub_le_traceDistance _ _ S).trans
    (traceDistance_qDriftStep_iterate_le K h hh hpos hK t hn ρ)

end

end Qudit
