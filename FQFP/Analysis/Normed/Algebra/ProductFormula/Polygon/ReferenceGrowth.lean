/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Polygon.ReferencePath
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Polygon.ReferenceNorm
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Commutator.LogDeriv

/-!
# Polygon cancellation at small commutator growth

All vertices share one finite auxiliary cutoff. In the interaction picture the
whole concatenation has small integrated commutator weight. A logarithmic speed
estimate gives the uniform remainder before the cutoff is taken to infinity.
-/

@[expose] public noncomputable section

namespace TrotterError

open Filter Set Finset NormedSpace FQFP Metric Asymptotics
open scoped Topology
attribute [local instance] sweepCellRealAlgebra

/-- Uniform density constant for the dressed correction on a compressed tile. -/
def polygonWeightConstant (m : ℕ) : ℝ :=
  2 * Real.pi * 8 * (2 * sweepCoefficientBase m) ^ 3 * (6 * (2 * Real.exp 4) ^ 3)

/-- The cubic density constant is positive for every arity. -/
theorem polygonWeightConstant_pos (m : ℕ) : 0 < polygonWeightConstant m := by
  unfold polygonWeightConstant
  positivity [sweepCoefficientBase_pos m]

/-- Intrinsic threshold for dressing the clock correction by the exact evolution. -/
def polygonGrowthThreshold (m : ℕ) : ℝ :=
  min sweepGrowthThreshold (1 / (4 * Real.exp 4 * (m + 1)))

/-- The order-independent radius numerator for both branches of the polygon estimate. -/
def polygonUniformRadius (m : ℕ) : ℝ :=
  min (polygonRadius m) (1 / (1 + 32 * sweepCoefficientBase m + 4 * polygonWeightConstant m))

/-- The common radius is positive. -/
theorem polygonUniformRadius_pos (m : ℕ) : 0 < polygonUniformRadius m := by
  apply lt_min (polygonRadius_pos m)
  positivity [polygonWeightConstant_pos m, sweepCoefficientBase_pos m]

/-- The small-growth branch allows a positive interval at each arity. -/
theorem polygonGrowthThreshold_pos (m : ℕ) : 0 < polygonGrowthThreshold m :=
  lt_min sweepGrowthThreshold_pos (by positivity)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
variable {m q : ℕ}

open PolygonPath in
private theorem norm_smul_deriv_polygonPath_le [NormOneClass A] (H : Fin m → A)
    {T r K : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r) (hK : IsCommutatorGrowthBound H K)
    (hK₀ : 0 < K) (h₄ : 2 * Real.exp 4 * K ≤ 1) (hm : 2 * Real.exp 1 * m * K ≤ 1 / 2)
    (hqr : (2 * sweepCoefficientBase m) * (4 * q) * r ≤ 1 / 4) {z : ℂ} (hz : ‖z‖ ≤ r)
    (hb : ((2 * q - 1 : ℕ) : ℝ) * (polygonWeightConstant m * K ^ 3 * r ^ 2) ≤ 1 / 2) :
    let G := generator (List.ofFn H) q T
    let n : ℝ := (2 * q - 1 : ℕ)
    ‖z • (deriv (fun v ↦ timeOrderedExp (G v) 0 n) z * timeOrderedExp (G z) n 0)‖ ≤
      pairCommutatorNormSum H / (6 * K ^ 2) * (polygonWeightConstant m * K ^ 3 * r ^ 2) * n := by
  obtain ⟨ι, _, w, γ, hw, hcγ, hsum, hweight⟩ :=
    exists_dressed_sweepCorrection_expansion (A := A) m q
  let l := List.range (2 * q - 1)
  let v (s : ℝ) := 1 - (sweepTime s : ℂ)
  let γj (a : ℕ → ℂ) (i : ι) (j : ℕ) (t : ℝ) :=
    (speed T j t : ℂ) * γ a (v (clock T j t)) (clock T j t) ((sine q j : ℂ) * z) i
  let c (a : ℕ → ℂ) (i : ι) := concatenateFields (γj a i) l
  let P (a : ℕ → ℂ) := concatenateFields (fun j ↦ field (List.ofFn H) q T a j z) l
  have hc (a : ℕ → ℂ) (i : ι) : Continuous (c a i) := by
    have hcj (j : ℕ) : Continuous (γj a i j) := by
      have hclk : Continuous (clock T j) := continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_clock hT j t).continuousAt
      have hsw : Continuous sweepTime := continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_sweepTime t).continuousAt
      exact (Complex.continuous_ofReal.comp (continuous_speed hT j)).mul
        ((hcγ a i).comp
          ((continuous_const.sub (Complex.continuous_ofReal.comp (hsw.comp hclk))).prodMk
            ((Complex.continuous_ofReal.comp hclk).prodMk continuous_const)))
    have hh := continuous_concatenateFields (P := Unit) l (fun j _ ↦ γj a i j)
      (fun j ↦ (hcj j).comp continuous_snd) (fun j _ ↦ by simp [γj, (speed_endpoints T j).1])
      (fun j _ ↦ by simp [γj, (speed_endpoints T j).2])
    exact hh.comp ((continuous_const (y := ())).prodMk continuous_id)
  have he (a : ℕ → ℂ) (t : ℝ) : HasSum (fun i ↦ c a i t • (w i).eval H) (P a t) := by
    cases ht : evolutionTile l t with
    | none => simp [P, c, concatenateFields, ht, hasSum_zero]
    | some p =>
      rcases p with ⟨j, s⟩
      simp only [c, P, concatenateFields, ht, Option.map_some, Option.getD_some,
        Function.uncurry_apply_pair, γj, mul_smul, field]
      apply HasSum.const_smul
      have hh := hsum H a (v (clock T j s)) (clock T j s) ((sine q j : ℂ) * z)
      simpa only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        dressedSweepCorrection, List.sum_ofFn, v, mul_smul] using hh
  have hbound (a : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 2 * k + 2) (t : ℝ)
      (I : Finset ι) : ∑ i ∈ I, ‖c a i t‖ * (w i).growthWeight K 1 ≤
        polygonWeightConstant m * K ^ 3 * r ^ 2 := by
    cases ht : evolutionTile l t with
    | none =>
      simp only [c, concatenateFields, ht, Option.map_none, Option.getD_none, norm_zero,
        zero_mul, sum_const_zero]
      positivity [polygonWeightConstant_pos m]
    | some p =>
      rcases p with ⟨j, s⟩
      let u := clock T j s
      have hu : 0 ≤ u := (clock_mem hT j s).1
      have htime := monotone_sweepTime hu
      rw [sweepTime_zero] at htime
      have htime₁ : sweepTime u ≤ 1 := by
        dsimp [sweepTime]; linarith [Real.exp_pos (1 - Real.exp u)]
      have hv : ‖v u‖ ≤ 1 := by
        change ‖(1 : ℂ) - ↑(sweepTime u)‖ ≤ 1
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr htime₁)]
        linarith
      have hv' : 2 * Real.exp 1 * m * K * ‖v u‖ ≤ 1 / 2 :=
        (mul_le_of_le_one_right (by positivity) hv).trans hm
      have hzj : ‖(sine q j : ℂ) * z‖ ≤ r := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)).trans hz
      obtain ⟨B, hB, hle⟩ := hweight hK.1 h₄ hr hqr a ha (v u) hv' u _ hzj
      have hnon i : 0 ≤ ‖γ a (v u) u ((sine q j : ℂ) * z) i‖ * (w i).growthWeight K 1 :=
        mul_nonneg (norm_nonneg _) (by unfold CommutatorWord.growthWeight; positivity)
      have hsub := (hB.summable.sum_le_tsum I (fun i _ ↦ hnon i)).trans (hB.tsum_eq.le.trans hle)
      simp only [c, concatenateFields, ht, Option.map_some, Option.getD_some,
        Function.uncurry_apply_pair, γj, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_assoc, ← mul_sum]
      apply (mul_le_mul_of_nonneg_left hsub (abs_nonneg _)).trans
      calc
        _ = (8 * (2 * sweepCoefficientBase m) ^ 3 * (6 * (2 * Real.exp 4 * K) ^ 3) * r ^ 2) *
            (|speed T j s| * sweepWeight u) := by ring
        _ ≤ _ * (2 * Real.pi) := by
          exact mul_le_mul_of_nonneg_left (abs_speed_mul_weight_le hT j s)
            (by positivity [sweepCoefficientBase_pos m])
        _ = _ := by unfold polygonWeightConstant; ring
  have h := norm_smul_deriv_timeOrderedExp_mul_reverse_le H hK hK₀
    (generator (List.ofFn H) q T) (generatorDeriv (List.ofFn H) q T)
    (continuous_generator _ _ hT) (continuous_generatorDeriv _ _ hT)
    (hasDerivAt_generator (List.ofFn H) q T)
    z (Nat.cast_nonneg _) (by positivity [polygonWeightConstant_pos m]) hb
    w hw (c (fun _ ↦ 1)) (c (fun k ↦ (2 * k + 2 : ℕ))) (hc _) (he _) (fun t ↦ by
      rw [smul_generatorDeriv]; exact he _ _) (fun t _ I ↦ hbound _ (fun k ↦ by
        rw [norm_one]; linarith [Nat.cast_nonneg (α := ℝ) k]) t I)
    (fun t _ I ↦ hbound _ (fun k ↦ by
      rw [Complex.norm_natCast]; push_cast; rfl) t I)
  rw [NormedAlgebra.ext_real (parameterRealAlgebra (A := A)) sweepCellRealAlgebra] at h
  exact h

private theorem growth_radius_conditions {m q : ℕ} (hq : 2 ≤ q) {K : ℝ} (hK : 0 ≤ K)
    (hsmall : K ≤ polygonGrowthThreshold m) :
    let r := polygonUniformRadius m / q
    2 * Real.exp 4 * K ≤ 1 ∧ 2 * Real.exp 1 * m * K ≤ 1 / 2 ∧
      (2 * sweepCoefficientBase m) * (4 * q) * r ≤ 1 / 4 ∧
      ((2 * q - 1 : ℕ) : ℝ) * (polygonWeightConstant m * K ^ 3 * r ^ 2) ≤ 1 / 2 := by
  let R := polygonUniformRadius m
  let r := R / q
  let C := sweepCoefficientBase m
  let W := polygonWeightConstant m
  have hC := (sweepCoefficientBase_pos m).le
  have hW := (polygonWeightConstant_pos m).le
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (by lia : 1 ≤ q)
  have hq₀ : (0 : ℝ) < q := by linarith
  have hR : 0 < R := polygonUniformRadius_pos m
  have hr : 0 ≤ r := div_nonneg hR.le hq₀.le
  have hRq : r * q = R := div_mul_cancel₀ _ hq₀.ne'
  have h₁ : K ≤ 1 := hsmall.trans ((min_le_left ..).trans (min_le_left ..))
  have hk := (le_div_iff₀ (by positivity : 0 < 4 * Real.exp 4 * ((m : ℝ) + 1))).mp
    (hsmall.trans (min_le_right ..))
  have h₄ : 2 * Real.exp 4 * K ≤ 1 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (mul_nonneg (Real.exp_pos 4).le hK)]
  have hm : 2 * Real.exp 1 * m * K ≤ 1 / 2 := by
    calc
      _ ≤ 2 * Real.exp 4 * m * K := by gcongr; norm_num
      _ ≤ _ := by nlinarith [mul_nonneg (Real.exp_pos 4).le hK]
  have hden : 1 ≤ 1 + 32 * C + 4 * W := by dsimp [C,W]; linarith
  have hRden := (le_div_iff₀ (zero_lt_one.trans_le hden)).mp
    (min_le_right (polygonRadius m) (1 / (1 + 32 * C + 4 * W)))
  change R * (1 + 32 * C + 4 * W) ≤ 1 at hRden
  have hR₁ : R ≤ 1 := (min_le_right ..).trans ((div_le_one (zero_lt_one.trans_le hden)).mpr hden)
  have hr₁ : r ≤ 1 := (div_le_self hR.le hq').trans hR₁
  refine ⟨h₄, hm, ?_, ?_⟩
  · change (2 * C) * (4 * q) * r ≤ _
    nlinarith [mul_nonneg hR.le (show 0 ≤ W from hW)]
  · have hn : ((2 * q - 1 : ℕ) : ℝ) ≤ 2 * q := by exact_mod_cast (show 2*q-1 ≤ 2*q by lia)
    change _ * (W * K ^ 3 * r ^ 2) ≤ _
    calc
      _ ≤ (2 * q : ℝ) * (W * 1 * r ^ 2) := by
        gcongr
        exact pow_le_one₀ hK h₁
      _ = 2 * W * R * r := by rw [← hRq]; ring
      _ ≤ 2 * W * R := mul_le_of_le_one_right (by positivity) hr₁
      _ ≤ _ := by nlinarith [mul_nonneg hR.le (show 0 ≤ C from hC)]

variable [StarRing A] [CStarRing A] [StarModule ℂ A] [StarModule ℝ A]

private theorem node_sq (q j : ℕ) (t : ℂ) :
    (polygonNode q (j + 1) : ℂ) * t ^ 2 = ((PolygonPath.sine q j : ℂ) * t) ^ 2 := by
  simp [polygonNode, PolygonPath.sine, mul_pow]

open PolygonPath in
private theorem norm_polygonMap_dressed_le [NormOneClass A] (H : Fin m → A)
    (hH : ∀ i, star (H i) = -H i) (hq : 2 ≤ q) {T : ℝ} (hT : 0 ≤ T)
    (hJ₀ : 0 < commutatorGrowth H) (hsmall : commutatorGrowth H ≤ polygonGrowthThreshold m)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδr : δ ≤ polygonUniformRadius m / q) :
    let r := polygonUniformRadius m / q
    ‖polygonMap q (dressedSweepEvolution (List.ofFn H) q T) ((δ : ℂ) ^ 2) - 1‖ ≤
      polygonWeightConstant m * pairCommutatorNormSum H * commutatorGrowth H *
        r ^ 2 * (δ / r) ^ (2 * q) := by
  let K := commutatorGrowth H
  let l := List.ofFn H
  let r := polygonUniformRadius m / q
  let n : ℝ := (2 * q - 1 : ℕ)
  let G := generator l q T
  let U (z : ℂ) := timeOrderedExp (G z) 0 n
  let M := (pairCommutatorNormSum H / (6 * K ^ 2)) * (polygonWeightConstant m * K ^ 3 * r) * n
  have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr (by lia)
  have hr : 0 < r := div_pos (polygonUniformRadius_pos m) hq₀
  have hl : ∀ x ∈ l, star x = -x := by simpa [l] using hH
  have hc := continuous_generator l q hT
  have hG (z : ℂ) : Continuous (G z) :=
    Continuous.comp (g := (generator l q T).uncurry) (f := fun t : ℝ ↦ (z, t)) hc
      (continuous_const.prodMk continuous_id)
  have hU : Differentiable ℂ U := by
    intro z
    have hh := hasDerivAt_timeOrderedExp_parameter G (generatorDeriv l q T) hc
      (continuous_generatorDeriv l q hT) (hasDerivAt_generator l q T) 0 n z
    rw [NormedAlgebra.ext_real (parameterRealAlgebra (A := A)) sweepCellRealAlgebra] at hh
    exact hh.differentiableAt
  have hunit (z : ℂ) : IsUnit (U z) := isUnit_timeOrderedExp _ (hG z) 0 n
  have he z : U z = polygonMap q (dressedSweepEvolution l q T) (z ^ 2) :=
    timeOrderedExp_generator l q hT z
  have hreal (t : ℝ) : U t ∈ unitary A := by
    rw [he, polygonMap]
    apply Submonoid.list_prod_mem
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    rw [node_sq]
    have hu := dressedSweepEvolution_mem_unitary l hl q T ((sine q j * t) ^ 2)
    simp only [Complex.ofReal_pow, Complex.ofReal_mul] at hu
    split
    · let u : unitary A := ⟨_, hu⟩
      rw [show Ring.inverse (u : A) = (↑u⁻¹ : A) from Ring.inverse_unit (Unitary.toUnits u)]
      exact (u⁻¹).property
    · exact hu
  obtain ⟨h₄, hm, hqr, hb⟩ := growth_radius_conditions hq hJ₀.le hsmall
  have hbound (z : ℂ) (hz : z ∈ sphere (0 : ℂ) r) :
      ‖deriv U z * Ring.inverse (U z)‖ ≤ M := by
    have hz' : ‖z‖ = r := by simpa [mem_sphere] using hz
    have hh := norm_smul_deriv_polygonPath_le H hT hr.le
      (isCommutatorGrowthBound_commutatorGrowth H) hJ₀ h₄ hm hqr hz'.le hb
    let u : Aˣ := ⟨U z, timeOrderedExp (G z) n 0, timeOrderedExp_mul_inv_self _ (hG z) 0 n,
      timeOrderedExp_inv_mul_self _ (hG z) 0 n⟩
    rw [show Ring.inverse (U z) = timeOrderedExp (G z) n 0 from Ring.inverse_unit u]
    dsimp only at hh
    rw [norm_smul, hz'] at hh
    apply (mul_le_mul_iff_right₀ hr).mp
    exact hh.trans_eq (by dsimp only [M, K, n, r]; ring)
  let k := 2 * q - 1
  have hk : k + 1 = 2 * q := by dsimp [k]; lia
  have hmatch : (fun t : ℝ ↦ U t - 1) =O[𝓝 0] (fun t : ℝ ↦ t ^ (k + 1)) := by
    simp_rw [he, hk]
    exact isBigO_polygonMap_sq_sub_one ((differentiable_dressedSweepEvolution l q T).analyticAt _)
      (dressedSweepEvolution_zero l q T) hq
  have hh := norm_sub_le_of_logDeriv_sub_le (S := fun _ ↦ (1 : A)) (differentiable_const _) hU
    (fun _ ↦ isUnit_one) hunit (fun _ ↦ (unitary A).one_mem) hreal k hmatch hr
    (fun z hz ↦ by simpa using hbound z hz) (x := δ) ⟨hδ, hδr⟩
  rw [he] at hh
  apply hh.trans
  rw [show (k : ℝ) + 1 = 2 * q by exact_mod_cast hk, hk]
  have hn : n ≤ 2 * q := by dsimp only [n]; exact_mod_cast (show 2 * q - 1 ≤ 2 * q by lia)
  have ha := pairCommutatorNormSum_nonneg H
  have hw := (polygonWeightConstant_pos m).le
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (div_nonneg hδ hr.le) _)
  apply (div_le_iff₀ (by positivity : 0 < 2 * (q : ℝ))).mpr
  calc
    M * r ≤ (pairCommutatorNormSum H / (6 * K ^ 2)) * (polygonWeightConstant m * K ^ 3 * r) *
        (2 * q) * r := by dsimp only [M]; gcongr
    _ ≤ _ := by
      change _ ≤ polygonWeightConstant m * pairCommutatorNormSum H * K * r ^ 2 * (2 * q)
      field_simp
      nlinarith [mul_nonneg (mul_nonneg ha (show 0 ≤ K from hJ₀.le)) hw]

/-- Intrinsic reference-polygon bound on the full real step interval, including zero growth. -/
theorem norm_polygonMap_sweepRelativeEvolution_le_of_growth (H : Fin m → A)
    (hH : ∀ i, star (H i) = -H i) (hq : 2 ≤ q)
    (hsmall : commutatorGrowth H ≤ polygonGrowthThreshold m) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδr : δ ≤ polygonUniformRadius m / q) :
    let r := polygonUniformRadius m / q
    ‖polygonMap q (sweepRelativeEvolution (List.ofFn H) q) ((δ : ℂ) ^ 2) - 1‖ ≤
      polygonWeightConstant m * pairCommutatorNormSum H * commutatorGrowth H *
        r ^ 2 * (δ / r) ^ (2 * q) := by
  have hl : ∀ x ∈ List.ofFn H, star x = -x := by simpa using hH
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim (polygonMap ..) 1, sub_self, norm_zero]
    positivity [polygonWeightConstant_pos m, pairCommutatorNormSum_nonneg H,
      commutatorGrowth_nonneg H, polygonUniformRadius_pos m]
  rcases (commutatorGrowth_nonneg H).eq_or_lt with hzero | hpos
  · have he (z : ℂ) : sweepRelativeEvolution (List.ofFn H) q z = 1 := by
      rw [← sweepRelativeEvolution_zero (List.ofFn H) hl q]
      simp only [sweepRelativeEvolution, sweepFullEvolution_eq_exp_of_growth_zero H hzero.symm]
    simp [polygonMap, he, ← hzero]
  apply le_of_tendsto _ ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦
    norm_polygonMap_dressed_le H hH hq hT hpos hsmall hδ hδr)
  apply Tendsto.norm
  apply Tendsto.sub_const
  unfold polygonMap
  induction List.range (2 * q - 1) with
  | nil => exact tendsto_const_nhds
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    apply Tendsto.mul _ ih
    rw [node_sq]
    let t := PolygonPath.sine q j * δ
    have hh := tendsto_dressedSweepEvolution (List.ofFn H) hl q (t : ℂ)
    have hu := sweepRelativeEvolution_mem_unitary (List.ofFn H) hl q t
    simp only [t, Complex.ofReal_mul] at hh hu
    split
    · let u : unitary A := ⟨_, hu⟩
      exact (differentiableAt_inverse (𝕜 := ℂ) (Unitary.toUnits u).isUnit).continuousAt.tendsto.comp
        hh
    · exact hh

/-- The uniform remainder constant for the entire reference polygon. -/
def polygonReferenceConstant (m : ℕ) : ℝ :=
  max (9 * polygonCorrectionConstant m * Real.exp 1) (polygonWeightConstant m)

/-- Reference-polygon estimate under either alternative of Theorem 2, at the same radius. -/
theorem norm_polygonMap_sweepRelativeEvolution_le (H : Fin m → A)
    (hH : ∀ i, star (H i) = -H i) (hq : 2 ≤ q)
    (hsmall : generatorNormSum H ≤ (q : ℝ) ^ (2 / 3 : ℝ) ∨
      commutatorGrowth H ≤ polygonGrowthThreshold m) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδr : δ ≤ polygonUniformRadius m / q) :
    let r := polygonUniformRadius m / q
    ‖polygonMap q (sweepRelativeEvolution (List.ofFn H) q) ((δ : ℂ) ^ 2) - 1‖ ≤
      polygonReferenceConstant m * pairCommutatorNormSum H * commutatorGrowth H *
        r ^ 2 * (δ / r) ^ (2 * q) := by
  let r := polygonUniformRadius m / q
  let R := polygonRadius m / q
  have ha := pairCommutatorNormSum_nonneg H
  have hJ := commutatorGrowth_nonneg H
  have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr (by lia)
  have hr : 0 < r := div_pos (polygonUniformRadius_pos m) hq₀
  have hrR : r ≤ R := div_le_div_of_nonneg_right (min_le_left ..) hq₀.le
  rcases hsmall with hN | hK
  · have hh := norm_polygonMap_sweepRelativeEvolution_le_of_norm H hH hq hN hδ (hδr.trans hrR)
    apply hh.trans
    have he (c v : ℝ) : c * pairCommutatorNormSum H * commutatorGrowth H * v ^ 2 *
        (δ / v) ^ (2 * q) = (c * pairCommutatorNormSum H * commutatorGrowth H) *
          (v ^ 2 * (δ / v) ^ (2 * q)) := by ring
    rw [he, he]
    have hp : 0 < polygonReferenceConstant m := (polygonWeightConstant_pos m).trans_le
      (le_max_right ..)
    apply mul_le_mul _ (sq_mul_div_pow_antitone_radius hr hrR hδ (by lia))
      (by positivity [hr.trans_le hrR]) (by positivity)
    gcongr; exact le_max_left ..
  · apply (norm_polygonMap_sweepRelativeEvolution_le_of_growth H hH hq hK hδ hδr).trans
    gcongr
    exact le_max_right ..

end TrotterError
