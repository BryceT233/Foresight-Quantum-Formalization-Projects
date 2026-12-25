/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

/-
the-matter-lab/fqchem @ a4e0da36f74e29b52dd3681a57dc1938bb3d0b36
FQChem/Properties/ResponseAndEstimation/BellSampling.lean
readout and squaredPauliExpectation motivate localSign and mean_score.
FQChem/Properties/ResponseAndEstimation/BellConfidence.lean
score_mean and predictMagnitude motivate the simultaneous magnitude guarantee.
We measure commuting XX and ZZ checks on corresponding sites of two copies.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Circuit.PauliString.Sampling
public import FQFP.QuantumProgram.Circuit.PauliString.Stabilizer
public import FQFP.Probability.Moments.MedianOfMeans

/-! # Bell measurement of two identical registers

The first n bits record XX signs and the next n record ZZ signs. Their negative
product gives YY. One record serves all words, with no sign information about
the single-copy expectation.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Qudit Qudit.PauliString MeasureTheory ProbabilityTheory

namespace QuantumProgram.PauliString.BellSampling

variable {n : ℕ}

/-- Two equal Pauli words on separate copies. -/
def doubled (g : Fin n → Fin 4) := (observable g).tensor (observable g)

private theorem doubled_val (g : Fin n → Fin 4) :
    (doubled g).val = Operator.tensor (toOperator g) (toOperator g) := by
  simp [doubled, Observable.tensor, observable_val]

private theorem tensor_id (H : Qudit) :
    Operator.tensor (1 : Operator H) (1 : Operator H) = 1 :=
  map_one (Operator.tensorOneHom H H)

theorem doubled_commute (g h : Fin n → Fin 4) : Commute (doubled g).val (doubled h).val := by
  have hw : mulIndex g h = mulIndex h g :=
    funext fun i => (show ∀ x y, pauliMul x y = pauliMul y x by decide) (g i) (h i)
  have he (x y : Fin 4) : pauliMulPhase x y ^ 2 = pauliMulPhase y x ^ 2 := by
    fin_cases x <;> fin_cases y <;> simp [pauliMulPhase]
  change (doubled g).val * (doubled h).val = (doubled h).val * (doubled g).val
  simp only [doubled_val, Operator.tensor_mul_tensor, toOperator_mul, Operator.tensor_smul_left,
    Operator.tensor_smul_right, smul_smul, ← sq, ← Finset.prod_pow, hw]
  exact congrArg (· • _) (Finset.prod_congr rfl fun i _ => he (g i) (h i))

/-- The order of the single-pair stabilizer generators. -/
def checks (n : ℕ) : Fin (n + n) → Observable (RegisterSpace n ⊗ RegisterSpace n) :=
  Fin.append (fun i => doubled (singleSite i 1)) (fun i => doubled (singleSite i 3))

theorem checks_sq (i : Fin (n + n)) : (checks n i).val * (checks n i).val = 1 := by
  have h (g : Fin n → Fin 4) : (doubled g).val * (doubled g).val = 1 := by
    change Operator.tensor (observable g).val (observable g).val *
      Operator.tensor (observable g).val (observable g).val = _
    rw [Operator.tensor_mul_tensor, observable_mul_self, tensor_id]
  cases i using Fin.addCases <;> simp only [checks, Fin.append_left, Fin.append_right, h]

theorem checks_commute (i j : Fin (n + n)) : Commute (checks n i).val (checks n j).val := by
  cases i using Fin.addCases <;> cases j using Fin.addCases
    <;> simp only [checks, Fin.append_left, Fin.append_right, doubled_commute]

/-- Joint Bell readout of n pairs, using two sign bits per pair. -/
def measurement (n : ℕ) : POVM (RegisterSpace n ⊗ RegisterSpace n) (Fin (n + n) → Bool) :=
  POVM.ofOrthogonalResolution (Observable.jointResolution (checks n) checks_sq checks_commute)

variable (b : Fin (n + n) → Bool)

/-- Eigenvalue of the doubled letter, including the minus sign from Y = iXZ. -/
def localSign (i : Fin n) (a : Fin 4) : ℝ :=
  let x : ℝ := if b (Fin.castAdd n i) then -1 else 1
  let z : ℝ := if b (Fin.natAdd n i) then -1 else 1
  ![1, x, -(x * z), z] a

private theorem single_eigen (i : Fin n) (a : Fin 4) :
    (doubled (singleSite i a)).val * (measurement n).op b =
      (localSign b i a : ℂ) • (measurement n).op b := by
  have h (j : Fin (n + n)) : (checks n j).val * (measurement n).op b =
      (if b j then -1 else 1 : ℂ) • (measurement n).op b :=
    Observable.mul_jointProjector _ _ checks_sq checks_commute j
  have hx := h (Fin.castAdd n i)
  have hz := h (Fin.natAdd n i)
  simp only [checks, Fin.append_left, Fin.append_right] at hx hz
  fin_cases a
  · have he : singleSite i 0 = 0 := by ext; simp [singleSite]
    simp [he, doubled_val, toOperator_zero, tensor_id, localSign]
  · simpa [localSign, apply_ite Complex.ofReal] using hx
  · have hy : toOperator (singleSite i 2) =
        Complex.I • (toOperator (singleSite i 1) * toOperator (singleSite i 3)) := by
      let e := (registerBasis (ZBasis 2) n).toBasis
      apply (LinearMap.toMatrix e e).injective
      simp only [map_smul, LinearMap.toMatrix_mul, e, toOperator, LinearMap.toMatrix_toLin,
        pauliString_singleSite_y]
    have hd : (doubled (singleSite i 2)).val =
        (-1 : ℂ) • ((doubled (singleSite i 1)).val * (doubled (singleSite i 3)).val) := by
      simp only [doubled_val, hy, Operator.tensor_smul_left, Operator.tensor_smul_right,
        smul_smul, Complex.I_mul_I, Operator.tensor_mul_tensor]
    change (doubled (singleSite i 2)).val * _ = _
    rw [hd, smul_mul_assoc, mul_assoc, hz, mul_smul_comm, hx]
    simp [localSign, apply_ite Complex.ofReal, mul_comm]
    split_ifs <;> simp
  · simpa [localSign, apply_ite Complex.ofReal] using hz

/-- Product of local signs for one target word. -/
def score (g : Fin n → Fin 4) (b : Fin (n + n) → Bool) := ∏ i, localSign b i (g i)

theorem eigen (g : Fin n → Fin 4) :
    (doubled g).val * (measurement n).op b = (score g b : ℂ) • (measurement n).op b := by
  have aux (s : Finset (Fin n)) (a : Fin n → Fin 4) (ha : ∀ i ∉ s, a i = 0) :
      (doubled a).val * (measurement n).op b =
        ((∏ i ∈ s, localSign b i (a i) : ℝ) : ℂ) • (measurement n).op b := by
    induction s using Finset.induction_on generalizing a with
    | empty =>
      rw [show a = 0 from funext fun i => ha i (by simp)]
      simp [doubled_val, toOperator_zero, tensor_id]
    | @insert i s hi ih =>
      let r := Function.update a i 0
      have hr (j : Fin n) (hj : j ∉ s) : r j = 0 := by
        by_cases he : j = i
        · simp [r, he]
        rw [show r j = a j from Function.update_of_ne he _ _, ha j (by simp [he, hj])]
      have hs : toOperator (singleSite i (a i)) * toOperator r = toOperator a := by
        let e := (registerBasis (ZBasis 2) n).toBasis
        apply (LinearMap.toMatrix e e).injective
        simp only [LinearMap.toMatrix_mul, e, r, toOperator, LinearMap.toMatrix_toLin,
          pauliString_split]
      have hd : (doubled a).val = (doubled (singleSite i (a i))).val * (doubled r).val := by
        rw [doubled_val, doubled_val, doubled_val, Operator.tensor_mul_tensor, hs]
      have hp : ∏ j ∈ s, localSign b j (r j) = ∏ j ∈ s, localSign b j (a j) :=
        Finset.prod_congr rfl fun j hj => by
          rw [show r j = a j from Function.update_of_ne (by rintro rfl; contradiction) _ _]
      rw [hd, mul_assoc, ih r hr, hp, mul_smul_comm, single_eigen, smul_smul,
        Finset.prod_insert hi, Complex.ofReal_mul, mul_comm]
  exact aux Finset.univ g (by simp)

theorem score_sq (g : Fin n → Fin 4) : score g b ^ 2 = 1 := by
  rw [score, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  generalize g i = a
  fin_cases a <;> simp [localSign]

variable (ρ : Density (RegisterSpace n))

/-- The state consists of independent copies, with entanglement allowed within each. -/
def law := ((measurement n).bornPMF (ρ.tensor ρ)).toMeasure

instance : IsProbabilityMeasure (law ρ) := by unfold law; infer_instance

theorem mean_score (g : Fin n → Fin 4) :
    ∫ b, score g b ∂law ρ = (observable g).expectation ρ ^ 2 := by
  rw [law, POVM.integral_bornPMF, sq, ← Observable.expectation_tensor]
  have hs : (doubled g).val = ∑ b, (score g b : ℂ) • (measurement n).op b := by
    simp_rw [← eigen, ← Finset.mul_sum, POVM.sum_op, mul_one]
  change _ = (ρ.tensor ρ).expectation (doubled g).val
  rw [hs, Density.expectation_sum]
  exact Finset.sum_congr rfl fun b _ => by
    rw [Complex.coe_smul, Density.expectation_smul, POVM.probability]

theorem variance_score (g : Fin n → Fin 4) :
    variance (score g) (law ρ) = 1 - (observable g).expectation ρ ^ 4 := by
  rw [variance_eq_sub (Sampling.squareIntegrable _ _), mean_score]
  simp only [Pi.pow_apply, score_sq, integral_const, probReal_univ, one_smul, ← pow_mul]

private theorem magnitude_error {x y ε : ℝ} (he : 0 < ε) (h : |y - x ^ 2| < ε ^ 2) :
    |Real.sqrt y - (|x|)| < ε := by
  rw [← sq_abs x] at h
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  have hn := Real.sqrt_nonneg y
  have ha := abs_nonneg x
  have hs : y ≤ Real.sqrt y ^ 2 := by
    rcases le_total 0 y with hy | hy
    · exact (Real.sq_sqrt hy).symm.le
    · exact hy.trans (sq_nonneg _)
  rw [abs_lt]
  constructor
  · by_contra! hbad
    nlinarith [mul_nonneg he.le hn]
  · by_cases hy : y < 0
    · rw [Real.sqrt_eq_zero_of_nonpos hy.le]
      linarith
    by_contra! hbad
    nlinarith [Real.sq_sqrt (le_of_not_gt hy), mul_nonneg he.le ha]

open MedianOfMeans

/-- All magnitudes share the same two-copy records. Each record costs two preparations. -/
theorem simultaneous {T : Type*} [Fintype T] [Nonempty T] (w : T → Fin n → Fin 4)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let N := shots 1 (ε ^ 2)
    let K := blocks (Fintype.card T) δ
    (productLaw (law ρ) N K).real {ω | ∃ t,
      ε ≤ |Real.sqrt (median (blocks_pos _ Fintype.card_pos hδ hδ1)
        (fun j => blockMean (score (w t)) (ω j))) - (|(observable (w t)).expectation ρ|)|} ≤ δ := by
  intro N K
  have hv (t : T) : variance (score (w t)) (law ρ) ≤ 1 := by
    rw [variance_score]
    exact sub_le_self _ (by positivity)
  have hc := iid_confidence (law ρ) (fun t => score (w t)) (fun _ => measurable_of_finite _)
    (fun _ => Sampling.squareIntegrable _ _) (fun t => (observable (w t)).expectation ρ ^ 2)
    (fun t => mean_score ρ (w t)) hv (sq_pos_of_pos hε) hδ hδ1
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hc
  rintro ω ⟨t, ht⟩
  exact ⟨t, le_of_not_gt fun h => (magnitude_error hε h).not_ge ht⟩

end QuantumProgram.PauliString.BellSampling
