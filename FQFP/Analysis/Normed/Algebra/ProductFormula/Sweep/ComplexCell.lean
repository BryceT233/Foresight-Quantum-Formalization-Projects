/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.CellMatching
public import FQFP.Analysis.ODE.ComplexSegment
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Complex extension of one comparison cell

The straight segment implements the same signed real-time propagator as the M4 cell.
Consequently the real Taylor matching gives a removable holomorphic quotient of the
actual complex cell discrepancy, also for noncommuting generators.
-/

@[expose] public noncomputable section

namespace TrotterError

open Filter NormedSpace Asymptotics
open scoped Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
attribute [local instance] clockRealAlgebra

/-- Entire complex extension of the physical time map. -/
def complexSweepTime (u : ℂ) : ℂ := 1 - Complex.exp (1 - Complex.exp u)

/-- The clock speed is the derivative of the physical time at every complex clock. -/
theorem hasDerivAt_complexSweepTime (u : ℂ) :
    HasDerivAt complexSweepTime (sweepDensity u) u := by
  unfold complexSweepTime
  apply (((Complex.hasDerivAt_exp u).const_sub 1).cexp.const_sub 1).congr_deriv
  simp [sweepDensity, show 1 + u - Complex.exp u = (1 - Complex.exp u) + u by ring,
    Complex.exp_add]

/-- At real clocks this extension agrees with the physical time map. -/
theorem complexSweepTime_real (s : ℝ) : complexSweepTime s = (sweepTime s : ℂ) := by
  simp [complexSweepTime, sweepTime]

/-- Comparison propagator along a complex segment of displacement `z`. -/
def sweepComplexCell (H : List A) (q : ℕ) (s z : ℂ) : A :=
  timeOrderedExp (segmentGenerator (fun h u ↦ sweepComparisonGenerator H q u h) s z) 0 1

private theorem continuous_sweepComparisonGenerator_segment (H : List A) (q : ℕ) (s z : ℂ) :
    Continuous (segmentGenerator (fun h u ↦ sweepComparisonGenerator H q u h) s z) :=
  continuous_segmentGenerator (differentiable_sweepComparisonGenerator H q z).continuous s

/-- The complex comparison cell is invertible at every complex displacement. -/
theorem isUnit_sweepComplexCell (H : List A) (q : ℕ) (s z : ℂ) :
    IsUnit (sweepComplexCell H q s z) := by
  have h := isUnit_timeOrderedExp _ (continuous_sweepComparisonGenerator_segment H q s z) 0 1
  rwa [NormedAlgebra.ext_real (normedAlgebraReal A) clockRealAlgebra] at h

/-- The inverse comparison cell propagates backward along the same segment. -/
theorem inverse_sweepComplexCell (H : List A) (q : ℕ) (s z : ℂ) :
    Ring.inverse (sweepComplexCell H q s z) =
      timeOrderedExp (segmentGenerator (fun h u ↦ sweepComparisonGenerator H q u h) s z) 1 0 := by
  have h := inverse_timeOrderedExp _ (continuous_sweepComparisonGenerator_segment H q s z) 0 1
  rwa [NormedAlgebra.ext_real (normedAlgebraReal A) clockRealAlgebra] at h

/-- The comparison cell is entire in the displacement even though its endpoint moves. -/
theorem differentiable_sweepComplexCell (H : List A) (q : ℕ) (s : ℂ) :
    Differentiable ℂ (sweepComplexCell H q s) := by
  let p : Option (Fin (q - 1)) → ℂ → ℂ
    | none => fun _ ↦ 1
    | some j => fun z ↦ z ^ (2 * j.val + 2)
  let B : Option (Fin (q - 1)) → ℂ → A
    | none => fun u ↦ sweepDensity u • H.sum
    | some j => (sweepCorrection H (2 * j.val + 3)).val
  have hp i : Differentiable ℂ (p i) := by cases i <;> dsimp [p] <;> fun_prop
  have hc i : Differentiable ℂ (B i) := by
    cases i with
    | none => exact differentiable_sweepDensity.smul_const _
    | some j => exact (sweepCorrection H _).property
  have he z u : (∑ i, p i z • B i u) = sweepComparisonGenerator H q u z := by
    simp only [Fintype.sum_option, p, B, one_smul, sweepComparisonGenerator, add_right_inj]
    exact Fin.sum_univ_eq_sum_range
      (fun j ↦ z ^ (2 * j + 2) • (sweepCorrection H (2 * j + 3)).val u) _
  change Differentiable ℂ (fun z ↦ timeOrderedExp _ _ _)
  simpa only [he] using differentiable_timeOrderedExp_segment p B hp hc s

/-- Restriction of the straight-segment evolution to a real step is the M4 cell. -/
theorem sweepComplexCell_real (H : List A) (q : ℕ) (s h : ℝ) :
    sweepComplexCell H q s h = sweepComparisonCell H q s h := by
  let L (t : ℝ) := sweepComparisonGenerator H q t h
  have hc : Continuous L :=
    (differentiable_sweepComparisonGenerator H q h).continuous.comp Complex.continuous_ofReal
  let G (t : ℝ) := h • L (s + t * h)
  have hg : Continuous G := (hc.comp (continuous_const.add (continuous_id.mul continuous_const)))
    |>.const_smul h
  have he (t : ℝ) : segmentGenerator (fun z u ↦ sweepComparisonGenerator H q u z) s h t = G t := by
    simp only [G, L, segmentGenerator, clockReal_smul, Complex.ofReal_add, Complex.ofReal_mul]
  have hd (t : ℝ) : HasDerivAt (fun v ↦ timeOrderedExp L s (s + v * h))
      (G t * timeOrderedExp L s (s + t * h)) t := by
    have hh := timeOrderedExp_hasDerivAt L hc s (s + t * h)
    rw [NormedAlgebra.ext_real (normedAlgebraReal A) clockRealAlgebra] at hh
    simpa [Function.comp_def, G, smul_mul_assoc] using hh.scomp t
      (((hasDerivAt_id t).mul_const h).const_add s)
  have hd' := timeOrderedExp_hasDerivAt G hg 0
  rw [NormedAlgebra.ext_real (normedAlgebraReal A) clockRealAlgebra] at hd'
  have hu := ode_solution_unique G hg hd' hd 0 (by simp [timeOrderedExp_initial])
  unfold sweepComplexCell sweepComparisonCell
  rw [NormedAlgebra.ext_real (sweepCellRealAlgebra (A := A)) clockRealAlgebra, funext he]
  simpa only [one_mul] using congrFun hu 1

/-- A real-axis order estimate detects a zero of an entire Banach-valued function.
The quotient extends across zero and is entire on the same complex plane. -/
theorem exists_differentiable_factor_of_isBigO_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} (hf : Differentiable ℂ f) (n : ℕ)
    (h : (fun t : ℝ ↦ f t) =O[𝓝 0] (fun t : ℝ ↦ t ^ n)) :
    ∃ g : ℂ → E, Differentiable ℂ g ∧ ∀ z, f z = z ^ n • g z := by
  obtain ⟨C, _, hC⟩ := h.exists_pos
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖f t‖ ≤ C * t ^ n := by
    filter_upwards [hC.bound.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
    simpa [Real.norm_eq_abs, abs_of_pos (show 0 < t from ht')] using ht
  clear h hC
  induction n generalizing f with
  | zero => exact ⟨f, hf, by simp⟩
  | succ n ih =>
    have hl := (hf.continuous.comp Complex.continuous_ofReal).continuousAt.continuousWithinAt
      (s := Set.Ioi (0 : ℝ)) (x := 0)
    have h₀ : f 0 = 0 := by
      have hh := le_of_tendsto_of_tendsto hl.norm
        ((continuous_const.mul (continuous_id.pow (n + 1))).continuousAt.continuousWithinAt) hb
      simpa using hh
    let d := dslope f 0
    have hd : Differentiable ℂ d := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)
    have he (z : ℂ) : z • d z = f z := by simpa [h₀, d] using sub_smul_dslope f 0 z
    have hbd : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖d t‖ ≤ C * t ^ n := by
      filter_upwards [hb, self_mem_nhdsWithin] with t ht ht'
      have ht₀ : 0 < t := ht'
      rw [← he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀, pow_succ] at ht
      exact (mul_le_mul_iff_right₀ ht₀).mp (by linarith only [ht])
    obtain ⟨g, hg, heg⟩ := ih hd hbd
    exact ⟨g, hg, fun z ↦ by rw [← he z, heg, ← mul_smul, pow_succ']⟩

end TrotterError
