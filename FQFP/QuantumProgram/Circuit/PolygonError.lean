/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.PolygonSweep
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Polygon.ReferenceGrowth

/-!
# Error transfer for the finite polygon circuit

The alternating unitary product retains the same norm error when a vertex is
inverted. The cubic cutoff and infinite-sweep errors can therefore be summed
before estimating the normalized comparison polygon.
-/

@[expose] public noncomputable section

namespace QuantumProgram

open TrotterError NormedSpace FQFP
attribute [local instance] sweepCellRealAlgebra

private def signedVertex {G : Type*} [Group G] (j : ℕ) (g : G) : G :=
  if j % 2 = 1 then g else g⁻¹

private theorem norm_signed_prod_sub_le {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    (l : List ℕ) (f g : ℕ → unitary A) {b : ℝ} (h : ∀ j ∈ l, ‖(f j : A) - g j‖ ≤ b) :
    ‖(((l.map fun j ↦ signedVertex j (f j)).prod : unitary A) : A) -
      ((l.map fun j ↦ signedVertex j (g j)).prod : unitary A)‖ ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]
    apply (unitary_mul_error ..).trans
    rw [add_comm]
    apply add_le_add (ih (fun k hk ↦ h k (List.mem_cons_of_mem _ hk)))
    have hj := h j List.mem_cons_self
    unfold signedVertex
    split
    · exact hj
    · change ‖star (f j : A) - star (g j : A)‖ ≤ b
      rwa [← star_sub, norm_star]

private theorem normalize_signed_prod {G : Type*} [Group G] (f : ℕ → G) (u : G) (n : ℕ) :
    ((List.range' 1 (2 * n + 1)).map fun j ↦ signedVertex j (f j * u⁻¹)).prod =
      ((List.range' 1 (2 * n + 1)).map fun j ↦ signedVertex j (f j)).prod * u⁻¹ := by
  induction n with
  | zero => simp [signedVertex]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by lia,
      List.range'_1_concat, List.range'_1_concat]
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, ih]
    have he : (1 + (2 * n + 1)) % 2 ≠ 1 := by lia
    have ho : (1 + (2 * n + 1 + 1)) % 2 = 1 := by lia
    simp [signedVertex, he, ho, mul_assoc]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
variable [StarRing A] [CStarRing A] [StarModule ℂ A] [StarModule ℝ A] {m : ℕ}

private def comparisonVertex (X : Fin m → A) (hX : ∀ i, star (X i) = -X i)
    (q : ℕ) (δ : ℝ) (j : ℕ) : unitary A :=
  ⟨_, sweepFullEvolution_mem_unitary (List.ofFn X) (by simpa using hX) q (polygonStep q δ j)⟩

private def exactVertex (X : Fin m → A) (hX : ∀ i, star (X i) = -X i) : unitary A :=
  ⟨exp (List.ofFn X).sum, by
    simpa [sweepFullEvolution_zero] using
      sweepFullEvolution_mem_unitary (List.ofFn X) (by simpa using hX) 0 0⟩

private theorem comparison_prod_normalized (X : Fin m → A) (hX : ∀ i, star (X i) = -X i)
    {q : ℕ} (hq : 0 < q) (δ : ℝ) :
    polygonMap q (sweepRelativeEvolution (List.ofFn X) q) ((δ : ℂ) ^ 2) =
      ((((polygonVertices q).map fun j ↦ signedVertex j (comparisonVertex X hX q δ j)).prod *
        (exactVertex X hX)⁻¹ : unitary A) : A) := by
  let f := comparisonVertex X hX q δ
  let u := exactVertex X hX
  have hn := normalize_signed_prod f u (q - 1)
  rw [show 2 * (q - 1) + 1 = 2 * q - 1 by lia] at hn
  change _ = ((((List.range' 1 (2 * q - 1)).map fun j ↦ signedVertex j (f j)).prod * u⁻¹ :
    unitary A) : A)
  rw [← hn, List.range'_eq_map_range, List.map_map]
  change _ = (unitary A).subtype (List.prod _)
  rw [map_list_prod]
  unfold polygonMap
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  have hs : (polygonNode q (i + 1) : ℂ) * (δ : ℂ) ^ 2 =
      ((polygonStep q δ (i + 1) : ℝ) : ℂ) ^ 2 := by
    norm_cast
    unfold polygonNode polygonStep
    rw [show Real.pi * ((i + 1 : ℕ) : ℝ) / (2 * q) =
      Real.pi / 2 * (((i + 1 : ℕ) : ℝ) / q) by ring]
    ring
  dsimp only [Function.comp_apply]
  rw [Nat.add_comm 1 i, hs]
  let a := f (i + 1) * u⁻¹
  change (if (i + 1) % 2 = 0 then Ring.inverse (a : A) else (a : A)) =
    ((signedVertex (i + 1) a : unitary A) : A)
  by_cases he : (i + 1) % 2 = 0
  · simp only [signedVertex, he, ite_true, Nat.zero_ne_one, ite_false]
    exact Ring.inverse_unit (Unitary.toUnits a)
  · have ho : (i + 1) % 2 = 1 := by lia
    simp [signedVertex, ho]

/-- Replacing all finite vertices by their comparison evolutions in the normalized
polygon costs at most an arity-dependent multiple of the target error. The radius
numerator may be decreased to accommodate the comparison polygon's analytic bound. -/
theorem norm_polygonCircuit_sub_exp_le (H : Fin m → A) (hH : ∀ i, star (H i) = H i)
    {q : ℕ} (hq : 2 ≤ q) {r₀ δ : ℝ} (hr : 0 < r₀) (hrR : r₀ ≤ sweepUniformRadius m)
    (hδ : 0 < δ) (hδr : δ ≤ r₀ / q)
    (hsmall : generatorNormSum H ≤ (q : ℝ) ^ (2 / 3 : ℝ) ∨
      commutatorGrowth H ≤ sweepGrowthThreshold) :
    let X := (-Complex.I) • H
    let r := r₀ / q
    ‖(((polygonCircuit m q δ r).denote
      (exponentialGate X (star_neg_I_smul_of_selfAdjoint hH)) : unitary A) : A) -
        exp (List.ofFn X).sum‖ ≤
      (((2 * (m : ℝ) + 1) / 3) / r₀ ^ 2 + sweepUniformConstant m) *
        pairCommutatorNormSum H * commutatorGrowth H * r ^ 2 * (δ / r) ^ (2 * q) +
      ‖polygonMap q (sweepRelativeEvolution (List.ofFn X) q) ((δ : ℂ) ^ 2) - 1‖ := by
  let X := (-Complex.I) • H
  let hX := star_neg_I_smul_of_selfAdjoint hH
  let r := r₀ / q
  let R := sweepUniformRadius m / q
  let x := (δ / r) ^ (2 * q)
  let a := pairCommutatorNormSum H * commutatorGrowth H
  let k := (2 * (m : ℝ) + 1) / 3
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr (by lia)
  have hr' : 0 < r := div_pos hr hq'
  have hrR' : r ≤ R := div_le_div_of_nonneg_right hrR hq'.le
  have hx : 0 ≤ x := pow_nonneg (div_nonneg hδ.le hr'.le) _
  have hx₁ : x ≤ 1 := pow_le_one₀ (div_nonneg hδ.le hr'.le) ((div_le_one hr').mpr hδr)
  have ha : 0 ≤ a := mul_nonneg (pairCommutatorNormSum_nonneg H) (commutatorGrowth_nonneg H)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hC := (sweepUniformConstant_pos m).le
  let f j := finiteSweep X hX (polygonStep q δ j) (polygonCutoff q δ r j)
  let g := comparisonVertex X hX q δ
  let P := ((polygonVertices q).map fun j ↦ signedVertex j (g j)).prod
  have hv (j : ℕ) (hj : j ∈ polygonVertices q) :
      ‖(f j : A) - g j‖ ≤ k * a * (x / (4 * q)) ^ 3 +
        sweepUniformConstant m * a / (2 * q + 1) * (r ^ 2 * x) := by
    have hj' := mem_polygonVertices.mp hj
    have hs := polygonStep_pos hj' hδ
    have hsd : polygonStep q δ j ≤ δ := mul_le_of_le_one_right hδ.le (Real.sin_le_one _)
    have h₁ := norm_finiteSweep_sub_infiniteSweep_le_hamiltonian H hH hs (polygonCutoff q δ r j)
    have h₂ := norm_infiniteSweep_sub_sweepFullEvolution_le_hamiltonian H hH hq hsmall hs
      (hsd.trans (hδr.trans hrR'))
    apply (norm_sub_le_norm_sub_add_norm_sub _ (infiniteSweep X hX _ hs : A) _).trans
    apply add_le_add (h₁.trans ?_) (h₂.trans ?_)
    · change k * _ * _ * _ ≤ _
      rw [mul_assoc k]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sweepTail_pos ..).le
        (sweepTail_polygonCutoff_le hj' hδ hδr) _) (mul_nonneg hk ha)
    · calc
        _ = sweepUniformConstant m * a / (2 * q + 1) *
            (R ^ 2 * (polygonStep q δ j / R) ^ (2 * q)) := by dsimp [R, a]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (sq_mul_div_pow_antitone_radius hr' hrR' hs.le (by lia)).trans
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (div_nonneg hs.le hr'.le)
                (div_le_div_of_nonneg_right hsd hr'.le) _) (sq_nonneg r))
  have hl : ((polygonVertices q).length : ℝ) ≤ 2 * q := by
    simp only [polygonVertices, List.length_range']
    exact_mod_cast (show 2 * q - 1 ≤ 2 * q by lia)
  have hcut : (2 * q : ℝ) * (x / (4 * q)) ^ 3 ≤ r ^ 2 * x / r₀ ^ 2 := by
    have hxx : x ^ 3 ≤ x := by simpa using pow_le_pow_of_le_one hx hx₁ (by decide : 1 ≤ 3)
    dsimp only [r]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg r₀) (sub_nonneg.mpr hxx),
      mul_nonneg (sq_nonneg r₀) hx]
  have hreplace := (norm_signed_prod_sub_le (polygonVertices q) f g hv).trans
    (mul_le_mul_of_nonneg_right hl (by positivity))
  have hb : (2 * q : ℝ) / (2 * q + 1) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith
  have herr : ‖((((polygonVertices q).map fun j ↦ signedVertex j (f j)).prod : unitary A) : A) -
      (P : A)‖ ≤ (k / r₀ ^ 2 + sweepUniformConstant m) * a * r ^ 2 * x := by
    apply hreplace.trans
    calc
      _ = k * a * ((2 * q : ℝ) * (x / (4 * q)) ^ 3) +
          sweepUniformConstant m * a * (r ^ 2 * x) * ((2 * q : ℝ) / (2 * q + 1)) := by ring
      _ ≤ k * a * (r ^ 2 * x / r₀ ^ 2) + sweepUniformConstant m * a * (r ^ 2 * x) :=
        add_le_add (mul_le_mul_of_nonneg_left hcut (mul_nonneg hk ha))
          (mul_le_of_le_one_right (by positivity) hb)
      _ = _ := by ring
  have hnorm : ‖(P : A) - exp (List.ofFn X).sum‖ =
      ‖polygonMap q (sweepRelativeEvolution (List.ofFn X) q) ((δ : ℂ) ^ 2) - 1‖ := by
    rw [comparison_prod_normalized X hX (by lia)]
    let u := exactVertex X hX
    change ‖(P : A) - (u : A)‖ = ‖(P : A) * (↑u⁻¹ : A) - 1‖
    conv_rhs => rw [← show (u : A) * (↑u⁻¹ : A) = 1 from
      congrArg Subtype.val (mul_inv_cancel u), ← sub_mul, CStarRing.norm_mul_coe_unitary]
  dsimp only
  rw [denote_polygonCircuit]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (P : A) _).trans
  rw [hnorm]
  apply add_le_add _ le_rfl
  exact herr.trans_eq (by dsimp only [k, a]; ring)

/-- Arity-dependent prefactor for the finite polygon in either smallness regime. -/
def polygonErrorConstant (m : ℕ) : ℝ :=
  ((2 * (m : ℝ) + 1) / 3) / polygonUniformRadius m ^ 2 + sweepUniformConstant m +
    polygonReferenceConstant m

private theorem polygonUniformRadius_div_le_one {q : ℕ} (hq : 2 ≤ q) :
    polygonUniformRadius m / q ≤ 1 := by
  have hr : polygonUniformRadius m ≤ 1 := by
    apply (min_le_right ..).trans
    apply div_le_one_of_le₀ <;>
      linarith [sweepCoefficientBase_pos m, polygonWeightConstant_pos m]
  exact (div_le_self (polygonUniformRadius_pos m).le
    (by exact_mod_cast (by lia : 1 ≤ q))).trans hr

private theorem polygonCircuit_error_cost_aux (H : Fin m → A) (hH : ∀ i, star (H i) = H i)
    {q : ℕ} (hq : 2 ≤ q) (hsmall : generatorNormSum H ≤ (q : ℝ) ^ (2 / 3 : ℝ) ∨
      commutatorGrowth H ≤ polygonGrowthThreshold m)
    {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ polygonUniformRadius m / q) :
    let r := polygonUniformRadius m / q
    let V := polygonCircuit m q δ r
    let X := (-Complex.I) • H
    ‖((V.denote (exponentialGate X (star_neg_I_smul_of_selfAdjoint hH)) : unitary A) : A) -
        exp (List.ofFn X).sum‖ ≤ polygonErrorConstant m * pairCommutatorNormSum H *
          commutatorGrowth H * r ^ 2 * (δ / r) ^ (2 * q) ∧
      (exponentialCount V : ℝ) ≤ (34 * ((2 * m - 1 : ℕ) : ℝ)) * ((q : ℝ) * Real.log q / δ) *
        Real.log (q * Real.log (Real.exp 1 * r / δ)) := by
  let X := (-Complex.I) • H
  have hs : generatorNormSum X ≤ (q : ℝ) ^ (2 / 3 : ℝ) ∨
      commutatorGrowth X ≤ polygonGrowthThreshold m := by
    rcases hsmall with hnorm | hJ
    · exact .inl (by simpa [X, generatorNormSum, norm_smul] using hnorm)
    · exact .inr (by simpa only [X, commutatorGrowth_smul, norm_neg, Complex.norm_I, one_mul]
                       using hJ)
  have hp := norm_polygonMap_sweepRelativeEvolution_le X
    (star_neg_I_smul_of_selfAdjoint hH) hq hs hδ.le hδr
  simp only [X, pairCommutatorNormSum_smul, commutatorGrowth_smul, norm_neg, Complex.norm_I,
    one_pow, one_mul] at hp
  have he := norm_polygonCircuit_sub_exp_le H hH hq (polygonUniformRadius_pos m)
    ((min_le_left ..).trans (polygonRadius_le_uniform m)) hδ hδr
    (hsmall.imp_right fun h ↦ h.trans (min_le_left ..))
  constructor
  · exact he.trans ((add_le_add le_rfl hp).trans_eq (by unfold polygonErrorConstant; ring))
  · apply exponentialCount_polygonCircuit_le m hq hδ hδr
    exact hδr.trans (polygonUniformRadius_div_le_one hq)

/-- A common arity-dependent constant for the error and the exponential count in Theorem 2. -/
def polygonCircuitConstant (m : ℕ) : ℝ :=
  max (polygonErrorConstant m) (34 * ((2 * m - 1 : ℕ) : ℝ))

/-- The common prefactor is strictly positive even for the empty family. -/
theorem polygonCircuitConstant_pos (m : ℕ) : 0 < polygonCircuitConstant m := by
  apply lt_of_lt_of_le _ (le_max_left ..)
  have hR : 0 < polygonReferenceConstant m := (polygonWeightConstant_pos m).trans_le
    (le_max_right ..)
  unfold polygonErrorConstant
  positivity [sweepUniformConstant_pos m]

/-- Theorem 2 for the specified finite circuit, with one constant throughout both regimes. -/
theorem polygonCircuit_error_cost (H : Fin m → A) (hH : ∀ i, star (H i) = H i)
    {q : ℕ} (hq : 2 ≤ q) (hsmall : generatorNormSum H ≤ (q : ℝ) ^ (2 / 3 : ℝ) ∨
      commutatorGrowth H ≤ polygonGrowthThreshold m)
    {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ polygonUniformRadius m / q) :
    let r := polygonUniformRadius m / q
    let V := polygonCircuit m q δ r
    let X := (-Complex.I) • H
    ‖((V.denote (exponentialGate X (star_neg_I_smul_of_selfAdjoint hH)) : unitary A) : A) -
        exp (List.ofFn X).sum‖ ≤ polygonCircuitConstant m * pairCommutatorNormSum H *
          commutatorGrowth H * r ^ 2 * (δ / r) ^ (2 * q) ∧
      (exponentialCount V : ℝ) ≤ polygonCircuitConstant m * ((q : ℝ) * Real.log q / δ) *
        Real.log (q * Real.log (Real.exp 1 * r / δ)) := by
  let r := polygonUniformRadius m / q
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by lia)
  have hr : 0 < r := hδ.trans_le hδr
  obtain ⟨he, hc⟩ := polygonCircuit_error_cost_aux H hH hq hsmall hδ hδr
  constructor
  · apply he.trans
    have ha := pairCommutatorNormSum_nonneg H
    have hJ := commutatorGrowth_nonneg H
    gcongr
    exact le_max_left ..
  · apply hc.trans
    have hlog : 1 ≤ Real.log (Real.exp 1 * r / δ) := by
      conv_lhs => rw [← Real.log_exp 1]
      apply Real.log_le_log (Real.exp_pos _)
      exact (le_div_iff₀ hδ).mpr (mul_le_mul_of_nonneg_left hδr (Real.exp_pos _).le)
    have hlog' := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq₁ hlog)
    have hqlog := Real.log_nonneg hq₁
    gcongr
    exact le_max_right ..

/-- Taking half the uniform radius makes the native count independent of the Hamiltonians. -/
theorem exponentialCount_polygonCircuit_half_le (m : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    let r := polygonUniformRadius m / q
    (exponentialCount (polygonCircuit m q (r / 2) r) : ℝ) ≤
      (136 * ((2 * m - 1 : ℕ) : ℝ) / polygonUniformRadius m) * (q : ℝ) ^ 2 *
        (Real.log q) ^ 2 := by
  let r := polygonUniformRadius m / q
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := by linarith
  have hr : 0 < r := div_pos (polygonUniformRadius_pos m) hq₀
  have hc := exponentialCount_polygonCircuit_le m hq (half_pos hr) (half_le_self hr.le)
    ((half_le_self hr.le).trans (polygonUniformRadius_div_le_one hq))
  have hlog : Real.log (q * Real.log (Real.exp 1 * r / (r / 2))) ≤ 2 * Real.log q := by
    rw [show Real.exp 1 * r / (r / 2) = Real.exp 1 * 2 by field_simp,
      Real.log_mul (Real.exp_pos 1).ne' (by norm_num), Real.log_exp]
    calc
      _ ≤ Real.log ((q : ℝ) * q) := by
        apply Real.log_le_log (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
        gcongr
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = _ := by rw [Real.log_mul hq₀.ne' hq₀.ne']; ring
  apply hc.trans
  calc
    _ ≤ (34 * ((2 * m - 1 : ℕ) : ℝ)) * ((q : ℝ) * Real.log q / (r / 2)) *
        (2 * Real.log q) := by
      exact mul_le_mul_of_nonneg_left hlog
        (by positivity [Real.log_nonneg (by linarith : 1 ≤ (q : ℝ))])
    _ = _ := by dsimp only [r]; field_simp; ring

/-- At half the working radius the circuit has exponentially small error and uses at most
an arity-dependent constant times `q² log² q` native exponentials. -/
theorem polygonCircuit_half_error_cost (H : Fin m → A) (hH : ∀ i, star (H i) = H i)
    {q : ℕ} (hq : 2 ≤ q) (hsmall : generatorNormSum H ≤ (q : ℝ) ^ (2 / 3 : ℝ) ∨
      commutatorGrowth H ≤ polygonGrowthThreshold m) :
    let r := polygonUniformRadius m / q
    let V := polygonCircuit m q (r / 2) r
    let X := (-Complex.I) • H
    ‖((V.denote (exponentialGate X (star_neg_I_smul_of_selfAdjoint hH)) : unitary A) : A) -
        exp (List.ofFn X).sum‖ ≤ (polygonErrorConstant m * polygonUniformRadius m ^ 2) *
          pairCommutatorNormSum H * commutatorGrowth H / ((q : ℝ) ^ 2 * 4 ^ q) ∧
      (exponentialCount V : ℝ) ≤ (136 * ((2 * m - 1 : ℕ) : ℝ) / polygonUniformRadius m) *
        (q : ℝ) ^ 2 * (Real.log q) ^ 2 := by
  let r := polygonUniformRadius m / q
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := by linarith
  have hr : 0 < r := div_pos (polygonUniformRadius_pos m) hq₀
  have he := (polygonCircuit_error_cost_aux H hH hq hsmall (half_pos hr) (half_le_self hr.le)).1
  constructor
  · apply he.trans_eq
    change _ * r ^ 2 * (r / 2 / r) ^ (2 * q) = _
    rw [show r / 2 / r = (1 / 2 : ℝ) by field_simp, pow_mul]
    norm_num
    dsimp only [r]
    rw [div_pow, one_div, inv_pow]
    ring
  · exact exponentialCount_polygonCircuit_half_le m hq

end QuantumProgram
