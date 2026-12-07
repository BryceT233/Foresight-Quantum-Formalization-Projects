/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.LowEnergySimulation

/-!
# State-dependent low-energy simulation

Common zero modes are fixed exactly. For general inputs, the energy-tail probability
controls the squared norm of the discarded component.
-/

@[expose] public noncomputable section

open Finset NormedSpace TrotterError TrotterError.Interaction

namespace Qudit

variable {S : Qudit} {N Υ Γ : ℕ} {D : LocalAlgebras N (Operator S)}

private theorem exp_fixes_of_apply_zero {A : Operator S} {v : S.state} (hv : A v = 0) :
    exp A v = v := by
  simpa using Operator.exp_apply_of_eigenvector (z := 0) (by simpa using hv)

/-- Every number of product-formula steps agrees with exact evolution on a common zero mode.
No order condition, time restriction, or normalization is needed. -/
theorem eval_pow_eq_exp_of_common_zero (P : ProductFormulaData Υ Γ) (A : Fin Γ → Operator S)
    {v : S.state} (hv : ∀ j, A j v = 0) (s t : ℝ) (r : ℕ) :
    (P.eval A s ^ r) v = exp (t • ∑ j, A j) v := by
  have he : exp (t • ∑ j, A j) v = v := exp_fixes_of_apply_zero (by simp [LinearMap.sum_apply, hv])
  have hf (i : Fin Υ × Fin Γ) : P.evalFactor A i s v = v := by
    apply exp_fixes_of_apply_zero
    simp [ProductFormulaData.generator, hv]
  have hlist (l : List (Fin Υ × Fin Γ)) : (l.map (fun i ↦ P.evalFactor A i s)).prod v = v := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, hf]
  rw [he]
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ', mul_apply_eq_comp, ih]; exact hlist _

/-- A common zero-energy state of the atoms stays fixed under both grouped evolutions. -/
theorem simulation_eq_of_frustration_free (P : ProductFormulaData Υ Γ) (K : Fin Γ → Interaction D)
    {v : S.state} (hv : ∀ j i, (K j).term i v = 0) (t : ℝ) (r : ℕ) :
    (P.eval (groupGenerator K) (t / r) ^ r) v =
      (exp (t • ∑ j, groupGenerator K j)) v :=
  eval_pow_eq_exp_of_common_zero P _ (fun j ↦ by
    simp [groupGenerator, total, LinearMap.sum_apply, hv]) _ _ _

/-- Zero atomic Hamiltonians give zero projected error already with one time slice. -/
theorem lowEnergySimulationError_one_of_zero (P : ProductFormulaData Υ Γ)
    (K : Fin Γ → Interaction D) (hz : ∀ j i, (K j).term i = 0) (t E : ℝ) :
    lowEnergySimulationError P K E t 1 = 0 := by
  have he : P.eval (groupGenerator K) (t / 1) ^ 1 = exp (t • ∑ j, groupGenerator K j) := by
    ext v
    exact eval_pow_eq_exp_of_common_zero P _ (fun j ↦ by
      simp [groupGenerator, total, hz]) _ _ _
  simp only [lowEnergySimulationError, Nat.cast_one, he, sub_self, zero_mul, norm_zero]

/-- The probability of the high-energy outcome equals the squared tail amplitude. -/
theorem re_inner_projection_eq_norm_sq {Q : Operator S} (hQ : IsStarProjection Q) (v : S.state) :
    (inner ℂ v (Q v)).re = ‖Q v‖ ^ 2 := by
  have hid := congrArg (fun A : Operator S ↦ A v) hQ.isIdempotentElem.eq
  change Q (Q v) = Q v at hid
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), (LinearMap.isSymmetric_iff_isSelfAdjoint Q).mpr
    hQ.isSelfAdjoint, hid]
  rfl

private theorem norm_unitary_le_one (U : unitary (Operator S)) : ‖U.val‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial (Operator S) with h | h
  · rw [Subsingleton.elim U.val 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_coe_unitary U).le

/-- A unitary approximation on a window extends to a vector with a nonzero energy tail. -/
theorem norm_sub_unitary_apply_le (U V : unitary (Operator S)) (Q : Operator S) (v : S.state) :
    ‖(U.val - V.val) v‖ ≤ ‖(U.val - V.val) * Q‖ * ‖v‖ + 2 * ‖(1 - Q) v‖ := by
  let X := U.val - V.val
  have hn : ‖X‖ ≤ 2 := (norm_sub_le ..).trans (by
    linarith [norm_unitary_le_one U, norm_unitary_le_one V])
  have hap (A : Operator S) (x : S.state) : ‖A x‖ ≤ ‖A‖ * ‖x‖ := by
    simpa only [LinearMap.coe_toContinuousLinearMap', Operator.norm_toContinuousLinearMap] using
      (LinearMap.toContinuousLinearMap A).le_opNorm x
  have he : X v = (X * Q) v + X ((1 - Q) v) := by
    simp [mul_apply_eq_comp, map_sub]
  change ‖X v‖ ≤ _
  rw [he]
  exact (norm_add_le ..).trans (add_le_add (hap _ _) ((hap _ _).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))))

/-- The vector error for `r` slices is controlled by one projected slice and the tail amplitude. -/
theorem norm_simulation_apply_le (P : ProductFormulaData Υ Γ) (K : Fin Γ → Interaction D)
    (E t : ℝ) {r : ℕ} (hr : 0 < r) {v : S.state} (hv : ‖v‖ = 1) :
    let A := groupGenerator K
    let Q := Operator.energyProjection (pooled K).total (pooled K).isSymmetric_total E
    ‖(P.eval A (t / r) ^ r - exp (t • ∑ j, A j)) v‖ ≤
      r * lowEnergyStepError P K E (t / r) + 2 * ‖(1 - Q) v‖ := by
  intro A Q
  have h := norm_sub_unitary_apply_le
    ((productFormulaEvolution P A (star_groupGenerator K) (t / r)) ^ r)
    (exactEvolution A (star_groupGenerator K) t) Q v
  rw [hv, mul_one] at h
  exact h.trans (add_le_add_left (lowEnergySimulationError_le P K E t hr) _)

/-- Splitting the total vector budget equally between the restricted error and the tail. -/
theorem norm_simulation_apply_le_of_tail (P : ProductFormulaData Υ Γ)
    (K : Fin Γ → Interaction D) {E t ε : ℝ} (hε : 0 ≤ ε) {r : ℕ} {v : S.state}
    (hv : ‖v‖ = 1) (hbudget : lowEnergySimulationError P K E t r ≤ ε / 2)
    (htail : let Q := Operator.energyProjection (pooled K).total (pooled K).isSymmetric_total E
      (inner ℂ v ((1 - Q) v)).re ≤ (ε / 4) ^ 2) :
    let A := groupGenerator K
    ‖(P.eval A (t / r) ^ r - exp (t • ∑ j, A j)) v‖ ≤ ε := by
  intro A
  let Q := Operator.energyProjection (pooled K).total (pooled K).isSymmetric_total E
  have hQ : IsStarProjection Q := Operator.isStarProjection_energyProjection ..
  change (inner ℂ v ((1 - Q) v)).re ≤ _ at htail
  rw [re_inner_projection_eq_norm_sq hQ.one_sub] at htail
  have h := norm_sub_unitary_apply_le
    ((productFormulaEvolution P A (star_groupGenerator K) (t / r)) ^ r)
    (exactEvolution A (star_groupGenerator K) t) Q v
  rw [hv, mul_one] at h
  apply h.trans
  change lowEnergySimulationError P K E t r + 2 * ‖(1 - Q) v‖ ≤ ε
  linarith [(sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ε / 4)).mp htail]

/-- Energy offset for a Gaussian probability tail and vector error budget `ε`. -/
def gaussianEnergyOffset (N g c ε : ℝ) : ℝ := g * Real.sqrt (2 * N * Real.log (4 / ε) / c)

/-- A Gaussian probability bound at the chosen window suffices for full vector accuracy. -/
theorem norm_simulation_apply_le_of_gaussian (P : ProductFormulaData Υ Γ)
    (K : Fin Γ → Interaction D) {μ t g c ε : ℝ} (hN : 0 < N) (hg : 0 < g) (hc : 0 < c)
    (hε : 0 < ε) (hε' : ε ≤ 1) {r : ℕ} {v : S.state} (hv : ‖v‖ = 1)
    (hbudget : lowEnergySimulationError P K (μ + gaussianEnergyOffset N g c ε) t r ≤ ε / 2)
    (htail : let x := gaussianEnergyOffset N g c ε
      let Q := Operator.energyProjection (pooled K).total (pooled K).isSymmetric_total (μ + x)
      (inner ℂ v ((1 - Q) v)).re ≤ Real.exp (-(c * x ^ 2 / (N * g ^ 2)))) :
    let A := groupGenerator K
    ‖(P.eval A (t / r) ^ r - exp (t • ∑ j, A j)) v‖ ≤ ε := by
  intro A
  let x := gaussianEnergyOffset N g c ε
  let Q := Operator.energyProjection (pooled K).total (pooled K).isSymmetric_total (μ + x)
  have hl : 0 ≤ Real.log (4 / ε) := Real.log_nonneg ((one_le_div hε).mpr (by linarith))
  have hx : c * x ^ 2 / (N * g ^ 2) = 2 * Real.log (4 / ε) := by
    change c * (g * Real.sqrt _) ^ 2 / _ = _
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  apply norm_simulation_apply_le_of_tail P K hε.le hv hbudget
  change (inner ℂ v ((1 - Q) v)).re ≤ Real.exp (-(c * x ^ 2 / (N * g ^ 2))) at htail
  apply htail.trans_eq
  rw [hx, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by positivity)]
  field_simp

end Qudit
