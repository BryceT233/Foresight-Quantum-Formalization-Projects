/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.PolygonSimulation

/-!
# Polygon cost with a system-size independent growth bound

The step duration is fixed using only the number of layers and their locality.
The system size enters the order only through the requested logarithmic accuracy.
-/

@[expose] public noncomputable section

namespace QuantumProgram

open TrotterError

/-- Intervals per unit time sufficient for the intrinsic small-growth hypothesis. -/
def localPolygonIntervalRate (m k : ℕ) : ℝ :=
  max 1 (3 * (k : ℝ) ^ 2 / polygonGrowthThreshold m)

/-- Error prefactor absorbed into the local simulation order. -/
def localPolygonErrorFactor (m k : ℕ) : ℝ :=
  max 1 (polygonTimeErrorConstant m * (2 * k * (m.choose 2 : ℝ)) * (3 * (k : ℝ) ^ 2))

/-- The order and interval count of the local polygon, with no system-size dependent time step. -/
def localPolygonCircuit (m k N : ℕ) (t ε : ℝ) :=
  let q := polygonPrecisionOrder (localPolygonErrorFactor m k) (N * t / ε)
  repeatedPolygonCircuit m q ⌈t * localPolygonIntervalRate m k⌉₊ t

/-- Layer-count prefactor for Theorem 1(b), independent of the number of sites. -/
def localPolygonCostConstant (m k : ℕ) : ℝ :=
  (localPolygonIntervalRate m k + 1) *
    max 1 (136 * ((2 * m - 1 : ℕ) : ℝ) / polygonUniformRadius m) *
    polygonOrderCostFactor (localPolygonErrorFactor m k)

/-- The layer-count prefactor is positive. -/
theorem localPolygonCostConstant_pos (m k : ℕ) : 0 < localPolygonCostConstant m k := by
  have h : 1 ≤ localPolygonIntervalRate m k := le_max_left ..
  unfold localPolygonCostConstant
  have hF := (polygonPrecisionOrder_cost (localPolygonErrorFactor m k) (le_max_left ..)).1
  have hG : (0 : ℝ) < max 1 (136 * ((2 * m - 1 : ℕ) : ℝ) / polygonUniformRadius m) :=
    zero_lt_one.trans_le (le_max_left ..)
  exact mul_pos (mul_pos (by linarith) hG) hF

/-- Time and precision estimate under the two numerical consequences of local structure. -/
theorem localPolygonCircuit_error_cost {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [StarRing A] [CStarRing A] [StarModule ℂ A] {m : ℕ}
    (H : Fin m → A) (hH : ∀ i, star (H i) = H i) (k N : ℕ)
    (hJ : commutatorGrowth H ≤ 3 * (k : ℝ) ^ 2)
    (ha : pairCommutatorNormSum H ≤ 2 * k * (m.choose 2 : ℝ) * N)
    {t ε : ℝ} (ht : 1 ≤ t) (hε : 0 < ε) :
    let V := localPolygonCircuit m k N t ε
    let L := max 2 (Real.log (N * t / ε))
    ‖hamiltonianCircuitOperator H hH V - hamiltonianEvolution H t‖ ≤ ε ∧
      (exponentialCount V : ℝ) ≤ localPolygonCostConstant m k * t * L ^ 2 * Real.log L ^ 2 := by
  let S := localPolygonIntervalRate m k
  let M := ⌈t * S⌉₊
  let τ := t / M
  let E := localPolygonErrorFactor m k
  let y := N * t / ε
  let q := polygonPrecisionOrder E y
  let K := 3 * (k : ℝ) ^ 2
  let B := 2 * (k : ℝ) * (m.choose 2 : ℝ)
  let F := polygonTimeErrorConstant m
  have hF : 1 ≤ F := le_max_left ..
  have hE : 1 ≤ E := le_max_left ..
  have hS : 1 ≤ S := le_max_left ..
  have ht₀ := zero_lt_one.trans_le ht
  have hM : 0 < M := Nat.ceil_pos.mpr (mul_pos ht₀ (zero_lt_one.trans_le hS))
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hceil : t * S ≤ M := Nat.le_ceil _
  have hτ : 0 ≤ τ := div_nonneg ht₀.le hM'.le
  have hτ₁ : τ ≤ 1 := (div_le_one hM').mpr
    ((le_mul_of_one_le_right ht₀.le hS).trans hceil)
  have htime : τ * M = t := div_mul_cancel₀ _ hM'.ne'
  have hthreshold := polygonGrowthThreshold_pos m
  have hK : K ≤ S * polygonGrowthThreshold m := (div_le_iff₀ hthreshold).mp (le_max_right ..)
  have hs : τ * commutatorGrowth H ≤ polygonGrowthThreshold m := by
    calc
      _ ≤ τ * (S * polygonGrowthThreshold m) := mul_le_mul_of_nonneg_left (hJ.trans hK) hτ
      _ = (t * S / M) * polygonGrowthThreshold m := by dsimp only [τ]; ring
      _ ≤ _ := mul_le_of_le_one_left hthreshold.le ((div_le_one hM').mpr hceil)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hspec : 2 ≤ q ∧ E * y ≤ (4 : ℝ) ^ q := by
    rcases hy.eq_or_lt with hz | hp
    · have hq : (2 : ℝ) ≤ q := (le_max_left 2 (Real.log y)).trans
        ((le_add_of_nonneg_right (Real.log_nonneg hE)).trans (Nat.le_ceil _))
      exact ⟨by exact_mod_cast hq, by rw [← hz, mul_zero]; positivity⟩
    · exact polygonPrecisionOrder_spec hE hp
  obtain ⟨hq, hprec⟩ := hspec
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by lia)
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  constructor
  · apply (norm_repeatedPolygonCircuit_sub_le_of_small H hH hq hM ht₀.le (.inr hs)).trans
    have hα := pairCommutatorNormSum_nonneg H
    have hJ₀ := commutatorGrowth_nonneg H
    have herr : polygonErrorConstant m * polygonUniformRadius m ^ 2 ≤ F := le_max_right ..
    calc
      _ ≤ (M : ℝ) * (F * (τ ^ 2 * (B * N)) * (τ * K) / ((q : ℝ) ^ 2 * 4 ^ q)) := by gcongr
      _ = ((F * B * K) * (N * t) / 4 ^ q) * (τ ^ 2 / (q : ℝ) ^ 2) := by
        rw [← htime]; ring
      _ ≤ (F * B * K) * (N * t) / 4 ^ q := by
        apply mul_le_of_le_one_right (by positivity [zero_lt_one.trans_le hF])
        apply (div_le_one (by positivity [zero_lt_one.trans_le hq₁])).mpr
        exact (pow_le_one₀ hτ hτ₁).trans (one_le_pow₀ hq₁)
      _ ≤ E * (N * t) / 4 ^ q := by gcongr; exact le_max_right ..
      _ ≤ ε := by
        apply (div_le_iff₀ (by positivity)).mpr
        exact (show E * (N * t) = ε * (E * y) by dsimp only [y]; field_simp).le.trans
          (mul_le_mul_of_nonneg_left hprec hε.le)
  · let G := 136 * ((2 * m - 1 : ℕ) : ℝ) / polygonUniformRadius m
    let L := polygonAccuracy y
    have hG : 0 ≤ G := by dsimp [G]; positivity [polygonUniformRadius_pos m]
    have hcount := exponentialCount_polygonCircuit_half_le m hq
    have hupper : (M : ℝ) ≤ t * (S + 1) := by
      exact (Nat.ceil_lt_add_one (mul_nonneg ht₀.le (zero_le_one.trans hS))).le.trans (by linarith)
    have horder := (polygonPrecisionOrder_cost E hE).2 0 y le_rfl
    simp only [zero_mul, zero_add] at horder
    let r := polygonUniformRadius m / q
    let p := polygonCircuit m q (r / 2) r
    change ((M * exponentialCount (scaleGateTimes τ p) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul, exponentialCount_scaleGateTimes]
    calc
      _ ≤ (t * (S + 1)) * (G * (q : ℝ) ^ 2 * Real.log q ^ 2) := by gcongr
      _ = t * (S + 1) * G * ((q : ℝ) ^ 2 * Real.log q ^ 2) := by ring
      _ ≤ t * (S + 1) * max 1 G * (polygonOrderCostFactor E * (L ^ 2 * Real.log L ^ 2)) := by
        gcongr
        exact le_max_right ..
      _ = _ := by
        change _ = ((S + 1) * max 1 G * polygonOrderCostFactor E) * t * L ^ 2 * Real.log L ^ 2
        ring

end QuantumProgram
