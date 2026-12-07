/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Register.EnergyConcentration
public import FQFP.CQM.Qudit.Error.LowEnergyState
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Low-energy simulation from a tensor-product input
-/

@[expose] public noncomputable section

open Finset Qudit TrotterError TrotterError.Interaction

namespace QuantumProgram

variable {N Υ Γ : ℕ} (D : Fin N → Qudit) (v : (i : Fin N) → UnitState (D i))
variable (P : ProductFormulaData Υ Γ) (K : Fin Γ → Interaction (orderedLocalAlgebras D))

/-- The window, step count and full vector error from local physical inputs. The overlap count
includes the atom itself. Choosing the window enforces the lower threshold for concentration. -/
theorem registerProductState_simulation_accuracy (general : Bool) {k p d : ℕ} {g J ε : ℝ} (t : ℝ)
    (hk : 0 < k) (hg : 0 < g) (hN : 0 < N) (hb : (pooled K).Bounded k g)
    (hpos : ∀ i, ((pooled K).term i).IsPositive) (hne : ∀ i, ((pooled K).support i).Nonempty)
    (hΥ : 1 ≤ Υ) (hc : P.CoeffAbsLeOne) (hp : 1 ≤ p) (ho : P.IsOrderOf p (groupGenerator K))
    (hJ : 0 < J) (hn : ∀ i, ‖(pooled K).term i‖ ≤ J)
    (hd : ∀ i, (overlapNeighborhood (pooled K) i).card ≤ d)
    (hcount : 0 < Fintype.card (pooled K).Label) (hd' : 0 < d) (hε : 0 < ε) (hε' : ε ≤ 1) :
    let ψ := (registerProductState D v).val
    let μ := (inner ℂ ψ ((pooled K).total ψ)).re
    let W : ℝ := 8 * (16 * Fintype.card (pooled K).Label * d * J ^ 2)
    let E := μ + Real.sqrt (2 * W * Real.log (4 / ε))
    let c : ℝ := if general then Υ else (Υ * Γ : ℝ)
    let z := stepEnvelope p c k N (g * |t|) (E * |t|) (ε / 2)
    let r := simulationSteps general p c k (g * |t|) (E * |t|) (ε / 2) z
    let A := groupGenerator K
    0 < r ∧ ‖(P.eval A (t / r) ^ r - NormedSpace.exp (t • ∑ j, A j)) ψ‖ ≤ ε := by
  intro ψ μ W E c z r A
  have hW : 0 < W := by dsimp [W]; positivity
  have hl : 1 ≤ Real.log (4 / ε) := (Real.le_log_iff_exp_le (by positivity)).mpr
    ((Real.exp_one_lt_three.le).trans ((le_div_iff₀ hε).mpr (by linarith)))
  let x := Real.sqrt (2 * W * Real.log (4 / ε))
  have hx : x ^ 2 = 2 * W * Real.log (4 / ε) := Real.sq_sqrt (by positivity)
  have hμ : 0 ≤ μ := by
    have h : 0 ≤ (pooled K).total :=
      sum_nonneg fun i _ ↦ LinearMap.nonneg_iff_isPositive.mpr (hpos i)
    exact (LinearMap.nonneg_iff_isPositive.mp h).re_inner_nonneg_right ψ
  have hE : 0 ≤ E := add_nonneg hμ (Real.sqrt_nonneg _)
  have hsim := lowEnergySimulationError_simulationSteps P K general (t := t) (E := E)
    (ε := ε / 2) (z := z) hk hg hN hb hpos hne hΥ hc hp ho hE (by positivity) (by linarith)
    (le_refl _)
  refine ⟨lowEnergyStepCount_pos .., norm_simulation_apply_le_of_tail P K hε.le
    (registerProductState D v).norm_eq_one hsim ?_⟩
  have ht := registerProductState_energy_tail D v (pooled K) hJ hn hd hcount hd'
    (x := x) (Real.sqrt_nonneg _) (show W ≤ x ^ 2 by
      rw [hx]; nlinarith [mul_le_mul_of_nonneg_left hl hW.le])
  apply ht.trans_eq
  change Real.exp (-(x ^ 2 / W)) = _
  rw [hx, show 2 * W * Real.log (4 / ε) / W = 2 * Real.log (4 / ε) by field_simp,
    Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by positivity)]
  field_simp
/-- Fixed-precision specialization of the product-input count. A mean energy-time of order
`√N` and an extensive concentration scale give a coefficient independent of site count. -/
theorem productState_fixedSteps_le {p : ℕ} {c k N s μ T W U V ε : ℝ} (hc : 0 ≤ c)
    (hk : 0 ≤ k) (hN : 1 ≤ N) (hs : 0 ≤ s) (hμ : 0 ≤ μ) (hT : 0 ≤ T) (hW : 0 ≤ W)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hε : 0 < ε) (hε' : ε ≤ 1) (hmean : μ * T ≤ U * Real.sqrt N)
    (hvar : W * T ^ 2 ≤ V * N) :
    let E := μ + Real.sqrt (2 * W * Real.log (4 / ε))
    let u := E * T
    let j := U + Real.sqrt (2 * V * Real.log (4 / ε))
    let z := stepEnvelope p c k N s u (ε / 2)
    let C := stepEnvelope p c k 1 s j (ε / 2)
    let H := 48 * (Real.log C + 1)
    (simulationSteps false p c k s u (ε / 2) z : ℝ) ≤
      (1 + 2 * c * k * s * (4 + (8 * c * (j + 4 * k * s * H) / (ε / 2)) ^ (p : ℝ)⁻¹)) *
        N ^ (1 / (2 * (p : ℝ))) := by
  intro E u j z C H
  have hl := Real.log_nonneg ((one_le_div hε).mpr (show ε ≤ 4 by linarith))
  have hσ : Real.sqrt (2 * W * Real.log (4 / ε)) * T ≤
      Real.sqrt (2 * V * Real.log (4 / ε)) * Real.sqrt N := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right hvar hl]
  apply fixedSteps_le_sqrt_sites hc hk hN hs (by dsimp [u, E]; positivity) (by positivity)
    (by dsimp [j]; positivity)
  dsimp only [u, E, j]
  linarith only [hmean, hσ]

end QuantumProgram
