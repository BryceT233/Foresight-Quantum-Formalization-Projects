/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Polygon.Disk
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.CompactClock
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.DressedEvolution
public import FQFP.Analysis.ODE.ConcatenatedEvolution

/-!
# One continuous generator for the comparison polygon

The zero-based index labels vertex `j+1`. Reversing the compact clock on an
inverse vertex gives the inverse propagator, also at complex parameter values.
-/

@[expose] public noncomputable section

namespace TrotterError.PolygonPath

open FQFP NormedSpace
open scoped Topology

/-- Sine of the vertex angle, before squaring the step. -/
def sine (q j : ℕ) := Real.sin (Real.pi * (j + 1 : ℕ) / (2 * q))

/-- The oriented auxiliary clock on one compact tile. -/
def clock (T : ℝ) (j : ℕ) (t : ℝ) :=
  if (j + 1) % 2 = 0 then compactSweepClock T (1 - t) else compactSweepClock T t

/-- The signed clock speed on a vertex. -/
def speed (T : ℝ) (j : ℕ) (t : ℝ) :=
  if (j + 1) % 2 = 0 then -compactSweepSpeed T (1 - t) else compactSweepSpeed T t

/-- The signed speed is the derivative of the oriented clock. -/
theorem hasDerivAt_clock {T : ℝ} (hT : 0 ≤ T) (j : ℕ) (t : ℝ) :
    HasDerivAt (clock T j) (speed T j t) t := by
  unfold clock
  by_cases hj : (j + 1) % 2 = 0
  · simpa [clock, speed, hj, Function.comp_def] using
      (hasDerivAt_compactSweepClock hT (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)
  · simpa [clock, speed, hj] using hasDerivAt_compactSweepClock hT t

/-- The oriented clock speed is continuous. -/
theorem continuous_speed {T : ℝ} (hT : 0 ≤ T) (j : ℕ) : Continuous (speed T j) := by
  unfold speed
  by_cases hj : (j + 1) % 2 = 0
  · simpa [speed, hj, Function.comp_def] using
      ((continuous_compactSweepSpeed hT).comp
        ((continuous_const (y := (1 : ℝ))).sub continuous_id)).neg
  · simpa [speed, hj] using continuous_compactSweepSpeed hT

/-- The clock speed vanishes at both boundaries. -/
theorem speed_endpoints (T : ℝ) (j : ℕ) : speed T j 0 = 0 ∧ speed T j 1 = 0 := by
  obtain ⟨_, _, h₀, h₁⟩ := compactSweepClock_endpoints T
  simp [speed, h₀, h₁]

/-- Every tile stays in the retained auxiliary interval. -/
theorem clock_mem {T : ℝ} (hT : 0 ≤ T) (j : ℕ) (t : ℝ) : clock T j t ∈ Set.Icc 0 T := by
  unfold clock
  split <;> exact compactSweepClock_mem hT _

/-- The correction density is uniformly bounded in both directions. -/
theorem abs_speed_mul_weight_le {T : ℝ} (hT : 0 ≤ T) (j : ℕ) (t : ℝ) :
    |speed T j t| * sweepWeight (clock T j t) ≤ 2 * Real.pi := by
  by_cases hj : (j + 1) % 2 = 0 <;> simp only [clock, speed, hj, ite_true, ite_false, abs_neg]
  all_goals exact abs_compactSweepSpeed_mul_sweepWeight_le hT _

attribute [local instance] sweepCellRealAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]

/-- A homogeneous multiplier allows the same field formula to represent the generator
and the insertion obtained by differentiating with respect to the step. -/
def field (H : List A) (q : ℕ) (T : ℝ) (a : ℕ → ℂ) (j : ℕ) (z : ℂ) (t : ℝ) : A :=
  (speed T j t : ℂ) • ∑ k ∈ Finset.range (q - 1),
    (a k * ((sine q j : ℂ) * z) ^ (2 * k + 2)) • dressedSweepCorrection H (2 * k + 3) (clock T j t)

/-- Derivative of one tile field in the complex step. -/
def fieldDeriv (H : List A) (q : ℕ) (T : ℝ) (j : ℕ) (z : ℂ) (t : ℝ) : A :=
  (speed T j t : ℂ) • ∑ k ∈ Finset.range (q - 1),
    (((2 * k + 2 : ℕ) : ℂ) * (sine q j : ℂ) ^ (2 * k + 2) * z ^ (2 * k + 1)) •
      dressedSweepCorrection H (2 * k + 3) (clock T j t)

/-- Continuous generator on the full word. -/
def generator (H : List A) (q : ℕ) (T : ℝ) (z : ℂ) :=
  concatenateFields (fun j ↦ field H q T (fun _ ↦ 1) j z) (List.range (2 * q - 1))

/-- Parameter derivative on the full word. -/
def generatorDeriv (H : List A) (q : ℕ) (T : ℝ) (z : ℂ) :=
  concatenateFields (fun j ↦ fieldDeriv H q T j z) (List.range (2 * q - 1))

private theorem continuous_field (H : List A) (q : ℕ) {T : ℝ} (hT : 0 ≤ T) (a : ℕ → ℂ) (j : ℕ) :
    Continuous (field H q T a j).uncurry := by
  have hc : Continuous (clock T j) := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_clock hT j t).continuousAt
  unfold field Function.uncurry
  apply (Complex.continuous_ofReal.comp ((continuous_speed hT j).comp continuous_snd)).smul
  apply continuous_finsetSum
  intro k _
  exact (continuous_const.mul ((continuous_const.mul continuous_fst).pow _)).smul
    ((continuous_dressedSweepCorrection H _).comp (hc.comp continuous_snd))

/-- Joint continuity, including the junctions between adjacent vertices. -/
theorem continuous_generator (H : List A) (q : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    Continuous (generator H q T).uncurry :=
  continuous_concatenateFields _ _ (continuous_field H q hT _)
    (fun j z ↦ by simp [field, (speed_endpoints T j).1])
    (fun j z ↦ by simp [field, (speed_endpoints T j).2])

/-- The step derivative is also continuous across junctions. -/
theorem continuous_generatorDeriv (H : List A) (q : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    Continuous (generatorDeriv H q T).uncurry := by
  apply continuous_concatenateFields
  · intro j
    have hc : Continuous (clock T j) := continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_clock hT j t).continuousAt
    unfold fieldDeriv Function.uncurry
    apply (Complex.continuous_ofReal.comp ((continuous_speed hT j).comp continuous_snd)).smul
    exact continuous_finsetSum _ fun k _ ↦ (continuous_const.mul (continuous_fst.pow _)).smul
      ((continuous_dressedSweepCorrection H _).comp (hc.comp continuous_snd))
  · intro j z; simp [fieldDeriv, (speed_endpoints T j).1]
  · intro j z; simp [fieldDeriv, (speed_endpoints T j).2]

/-- Parameter differentiation of the concatenation selects the same tile. -/
theorem hasDerivAt_generator (H : List A) (q : ℕ) (T : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun v ↦ generator H q T v t) (generatorDeriv H q T z t) z := by
  cases h : evolutionTile (List.range (2 * q - 1)) t with
  | none =>
    simpa [generator, generatorDeriv, concatenateFields, h] using (hasDerivAt_const z (0 : A))
  | some p =>
    rcases p with ⟨j, s⟩
    simp only [generator, generatorDeriv, concatenateFields, h, Option.map_some, Option.getD_some,
      Function.uncurry_apply_pair, field, fieldDeriv, one_mul, mul_pow]
    apply HasDerivAt.const_smul (speed T j s : ℂ) (f := fun v : ℂ ↦ ∑ k ∈ Finset.range (q - 1),
      ((sine q j : ℂ) ^ (2 * k + 2) * v ^ (2 * k + 2)) •
        dressedSweepCorrection H (2 * k + 3) (clock T j s))
    apply HasDerivAt.fun_sum
    intro k _
    apply HasDerivAt.smul_const
    convert (hasDerivAt_pow (2 * k + 2) z).const_mul ((sine q j : ℂ) ^ (2 * k + 2)) using 1
    rw [show 2 * k + 2 - 1 = 2 * k + 1 by lia]
    ring

/-- Multiplication by the parameter restores the homogeneous power in every differentiated term. -/
theorem smul_generatorDeriv (H : List A) (q : ℕ) (T : ℝ) (z : ℂ) (t : ℝ) :
    z • generatorDeriv H q T z t = concatenateFields
      (fun j ↦ field H q T (fun k ↦ (2 * k + 2 : ℕ)) j z) (List.range (2 * q - 1)) t := by
  cases h : evolutionTile (List.range (2 * q - 1)) t with
  | none => simp [generatorDeriv, concatenateFields, h]
  | some p =>
    rcases p with ⟨j, s⟩
    simp only [generatorDeriv, concatenateFields, h, Option.map_some, Option.getD_some,
      Function.uncurry_apply_pair, field, fieldDeriv, mul_pow]
    rw [smul_comm z, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_smul, pow_succ z (2 * k + 1)]
    congr 1
    ring

private theorem field_eq (H : List A) (q : ℕ) (T : ℝ) (j : ℕ) (z : ℂ) (s : ℝ) :
    field H q T (fun _ ↦ 1) j z s = (speed T j s : ℂ) •
      dressedSweepGenerator H q ((polygonNode q (j + 1) : ℂ) * z ^ 2) (clock T j s) := by
  simp only [field, one_mul, dressedSweepGenerator]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hn : (polygonNode q (j + 1) : ℂ) = (sine q j : ℂ) ^ 2 := by simp [sine, polygonNode]
  rw [hn, ← mul_pow, ← pow_mul, Nat.mul_add, Nat.mul_one]

/-- The entire comparison polygon on a common finite cutoff is the evolution under one
concatenated generator. This identity holds at complex as well as real steps. -/
theorem timeOrderedExp_generator [NormOneClass A] (H : List A) (q : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (z : ℂ) : timeOrderedExp (generator H q T z) 0 (2 * q - 1 : ℕ) =
      polygonMap q (dressedSweepEvolution H q T) (z ^ 2) := by
  let l := List.range (2 * q - 1)
  let f j := field H q T (fun _ ↦ 1) j z
  have hc (j : ℕ) : Continuous (f j) := by
    have hp : Continuous (fun t : ℝ ↦ (z, t)) := continuous_const.prodMk continuous_id
    exact Continuous.comp (g := (field H q T (fun _ ↦ 1) j).uncurry) (f := fun t : ℝ ↦ (z, t))
      (continuous_field H q hT _ j) hp
  have he := timeOrderedExp_concatenateFields l f hc
    (fun j ↦ by simp [f, field, (speed_endpoints T j).1])
    (fun j ↦ by simp [f, field, (speed_endpoints T j).2])
  simp only [l, List.length_range] at he
  apply he.trans
  apply congrArg List.prod
  apply List.map_congr_left
  intro j _
  let y := (polygonNode q (j + 1) : ℂ) * z ^ 2
  let G := dressedSweepGenerator H q y
  have hG : Continuous G := continuous_finsetSum _ fun k _ ↦
    (continuous_dressedSweepCorrection H _).const_smul _
  have hf (s : ℝ) : f j s = speed T j s • G (clock T j s) := by
    rw [show f j s = _ from field_eq H q T j z s]
    change _ = @SMul.smul ℝ A (sweepCellRealAlgebra (A := A)).toSMul _ _
    rw [NormedAlgebra.ext_real (sweepCellRealAlgebra (A := A)) clockRealAlgebra]
    exact (clockReal_smul _ _).symm
  rw [funext hf, timeOrderedExp_reparam _ hG _ _ (hasDerivAt_clock hT j) (continuous_speed hT j)]
  obtain ⟨hz, ho, _, _⟩ := compactSweepClock_endpoints T
  by_cases hj : (j + 1) % 2 = 0
  · simp only [clock, hj, ite_true, sub_zero, sub_self, hz, ho]
    let u : Aˣ := ⟨timeOrderedExp G 0 T, timeOrderedExp G T 0, timeOrderedExp_mul_inv_self G hG 0 T,
      timeOrderedExp_inv_mul_self G hG 0 T⟩
    exact (Ring.inverse_unit u).symm
  · simp [clock, hj, hz, ho, dressedSweepEvolution, G, y]

end TrotterError.PolygonPath
