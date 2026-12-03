/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.PolygonError
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Polygon.TimeSubdivision

/-!
# Polygon simulation at prescribed time and precision

Use the half-radius polygon on rescaled Hamiltonians and implement its rescaling by
multiplying native gate times. The exact commuting circuit uses one gate per term.
-/

@[expose] public noncomputable section

namespace QuantumProgram

open TrotterError NormedSpace
attribute [local instance] sweepCellRealAlgebra

/-- Multiply every signed gate time by the duration of a simulation interval. -/
def scaleGateTimes {ι : Type*} (τ : ℝ) :
    StructuredCircuit (ExponentialGate ι) → StructuredCircuit (ExponentialGate ι)
  | .skip => .skip
  | .gate (i, s) => .gate (i, s * τ)
  | .seq p q => .seq (scaleGateTimes τ p) (scaleGateTimes τ q)
  | .repeat n p => .repeat n (scaleGateTimes τ p)

/-- Scaling times preserves the count, including repeated blocks. -/
theorem exponentialCount_scaleGateTimes {ι : Type*} (τ : ℝ)
    (p : StructuredCircuit (ExponentialGate ι)) :
    exponentialCount (scaleGateTimes τ p) = exponentialCount p := by
  induction p with
  | skip => rfl
  | gate g => rfl
  | seq p q hp hq => exact congrArg₂ (· + ·) hp hq
  | «repeat» n p hp => exact congrArg (n • ·) hp

/-- Equal-duration polygon blocks with native times expressed for the original generators. -/
def repeatedPolygonCircuit (m q M : ℕ) (t : ℝ) : StructuredCircuit (ExponentialGate (Fin m)) :=
  let r := polygonUniformRadius m / q
  .repeat M (scaleGateTimes (t / M) (polygonCircuit m q (r / 2) r))

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Use the rational algebra obtained by restricting the given complex scalars. -/
local instance simulationRatAlgebra : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
variable [StarRing A] [CStarRing A] [StarModule ℂ A] {m : ℕ}

/-- Real time in the sweep respects the adjoint inherited from the complex algebra. -/
local instance sweepTimeStarModule : StarModule ℝ A where
  star_smul t x := by simp only [sweepCellReal_smul, star_smul, star_trivial, Complex.star_def,
    Complex.conj_ofReal]

/-- Operator denoted by a circuit of signed exponentials for self-adjoint Hamiltonian terms. -/
def hamiltonianCircuitOperator (H : Fin m → A) (hH : ∀ i, star (H i) = H i)
    (p : StructuredCircuit (ExponentialGate (Fin m))) : A :=
  (p.denote (exponentialGate ((-Complex.I) • H) (star_neg_I_smul_of_selfAdjoint hH)) : unitary A)

/-- Exact Schrödinger evolution at the requested physical time. -/
def hamiltonianEvolution (H : Fin m → A) (t : ℝ) : A :=
  exp ((t : ℂ) • ∑ i, (-Complex.I) • H i)

omit [CompleteSpace A] [StarRing A] [CStarRing A] [StarModule ℂ A] in
/-- The target operator is the exponential of the sum of the physical Hamiltonians. -/
theorem hamiltonianEvolution_eq (H : Fin m → A) (t : ℝ) :
    hamiltonianEvolution H t = exp (((-Complex.I) * (t : ℂ)) • ∑ i, H i) := by
  rw [hamiltonianEvolution, ← Finset.smul_sum, smul_smul, mul_comm]

omit [CompleteSpace A] [CStarRing A] in
private theorem scaled_selfAdjoint (H : Fin m → A) (hH : ∀ i, star (H i) = H i) (τ : ℝ) :
    ∀ i, star (((τ : ℂ) • H) i) = ((τ : ℂ) • H) i := by
  intro i
  simp [star_smul, hH]

private theorem denote_scaleGateTimes (H : Fin m → A) (hH : ∀ i, star (H i) = H i)
    (τ : ℝ) (p : StructuredCircuit (ExponentialGate (Fin m))) :
    hamiltonianCircuitOperator H hH (scaleGateTimes τ p) =
      hamiltonianCircuitOperator ((τ : ℂ) • H) (scaled_selfAdjoint H hH τ) p := by
  induction p with
  | skip => rfl
  | gate g =>
    change exp ((g.2 * τ) • ((-Complex.I) • H g.1)) =
      exp (g.2 • ((-Complex.I) • ((τ : ℂ) • H g.1)))
    simp only [sweepCellReal_smul, Complex.ofReal_mul, mul_smul,
      smul_comm (-Complex.I) (τ : ℂ)]
  | seq p q hp hq => exact congrArg₂ (· * ·) hq hp
  | «repeat» n p hp => exact congrArg (· ^ n) hp

omit [CompleteSpace A] [StarRing A] [CStarRing A] [StarModule ℂ A] in
private theorem sum_scaled_generator (H : Fin m → A) (τ : ℝ) :
    (List.ofFn ((-Complex.I) • ((τ : ℂ) • H))).sum = (τ : ℂ) • ∑ i, (-Complex.I) • H i := by
  rw [List.sum_ofFn, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ smul_comm (-Complex.I) (τ : ℂ) (H i)

private theorem unitary_pow_error {B : Type*} [NormedRing B] [StarRing B] [CStarRing B]
    (u v : unitary B) (n : ℕ) :
    ‖((u ^ n : unitary B) : B) - (v ^ n : unitary B)‖ ≤ n * ‖(u : B) - v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc
      _ ≤ ‖((u ^ n : unitary B) : B) - (v ^ n : unitary B)‖ + ‖(u : B) - v‖ :=
        unitary_mul_error ..
      _ ≤ (n : ℝ) * ‖(u : B) - v‖ + ‖(u : B) - v‖ := add_le_add ih le_rfl
      _ = _ := by push_cast; ring

/-- Repeating the same block adds at most one copy of its norm error per interval. -/
theorem norm_repeatedPolygonCircuit_sub_le_of_small (H : Fin m → A) (hH : ∀ i, star (H i) = H i)
    {q M : ℕ} (hq : 2 ≤ q) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t)
    (hstep : (t / M) * generatorNormSum H ≤ (q : ℝ) ^ (2 / 3 : ℝ) ∨
      (t / M) * commutatorGrowth H ≤ polygonGrowthThreshold m) :
    let τ := t / M
    ‖hamiltonianCircuitOperator H hH (repeatedPolygonCircuit m q M t) -
        hamiltonianEvolution H t‖ ≤
      M * ((polygonErrorConstant m * polygonUniformRadius m ^ 2) *
        (τ ^ 2 * pairCommutatorNormSum H) * (τ * commutatorGrowth H) / ((q : ℝ) ^ 2 * 4 ^ q)) := by
  let τ := t / M
  let K := (τ : ℂ) • H
  let hK := scaled_selfAdjoint H hH τ
  let r := polygonUniformRadius m / q
  let p := polygonCircuit m q (r / 2) r
  let X (i : Fin m) := (-Complex.I) • H i
  have hτ : 0 ≤ τ := div_nonneg ht (Nat.cast_nonneg _)
  have hs : generatorNormSum K ≤ (q : ℝ) ^ (2 / 3 : ℝ) ∨
      commutatorGrowth K ≤ polygonGrowthThreshold m := by
    simpa only [K, generatorNormSum, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hτ, Finset.mul_sum, commutatorGrowth_real_smul, abs_of_nonneg hτ]
      using hstep
  have he := (polygonCircuit_half_error_cost K hK hq hs).1
  change ‖hamiltonianCircuitOperator K hK p - exp (List.ofFn ((-Complex.I) • K)).sum‖ ≤ _ at he
  rw [sum_scaled_generator, pairCommutatorNormSum_real_smul, commutatorGrowth_real_smul,
    abs_of_nonneg hτ] at he
  change ‖(hamiltonianCircuitOperator H hH (scaleGateTimes τ p)) ^ M - exp ((t : ℂ) • ∑ i, X i)‖ ≤ _
  rw [denote_scaleGateTimes]
  let U : unitary A := ⟨exp ((τ : ℂ) • ∑ i, X i), by
    apply exp_mem_unitary_of_mem_skewAdjoint
    rw [skewAdjoint.mem_iff, star_smul, sum_skewAdjoint X (star_neg_I_smul_of_selfAdjoint hH)]
    simp⟩
  have hpow : exp ((t : ℂ) • ∑ i, X i) = (U : A) ^ M := by
    change _ = exp _ ^ M
    rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul (R := ℂ), smul_smul]
    congr 2
    dsimp only [τ]
    push_cast
    field_simp [show (M : ℂ) ≠ 0 by exact_mod_cast hM.ne']
  rw [hpow]
  exact (unitary_pow_error (p.denote (exponentialGate ((-Complex.I) • K)
    (star_neg_I_smul_of_selfAdjoint hK))) U M).trans
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))

/-- Repeated-block error under the generator norm hypothesis. -/
theorem norm_repeatedPolygonCircuit_sub_le (H : Fin m → A) (hH : ∀ i, star (H i) = H i)
    {q M : ℕ} (hq : 2 ≤ q) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t)
    (hstep : (t / M) * generatorNormSum H ≤ (q : ℝ) ^ (2 / 3 : ℝ)) :
    let τ := t / M
    ‖hamiltonianCircuitOperator H hH (repeatedPolygonCircuit m q M t) -
        hamiltonianEvolution H t‖ ≤
      M * ((polygonErrorConstant m * polygonUniformRadius m ^ 2) *
        (τ ^ 2 * pairCommutatorNormSum H) * (τ * commutatorGrowth H) / ((q : ℝ) ^ 2 * 4 ^ q)) :=
  norm_repeatedPolygonCircuit_sub_le_of_small H hH hq hM ht (.inl hstep)

/-- Native exponential count for the ceiling partition, retaining the one-interval term. -/
theorem exponentialCount_repeatedPolygonCircuit_le (m : ℕ) {q : ℕ} (hq : 2 ≤ q)
    {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (exponentialCount (repeatedPolygonCircuit m q (polygonIntervals s q) t) : ℝ) ≤
      (136 * ((2 * m - 1 : ℕ) : ℝ) / polygonUniformRadius m) *
        ((s * (q : ℝ) ^ (4 / 3 : ℝ) + (q : ℝ) ^ 2) * Real.log q ^ 2) := by
  let M := polygonIntervals s q
  let r := polygonUniformRadius m / q
  let p := polygonCircuit m q (r / 2) r
  have hc := exponentialCount_polygonCircuit_half_le m hq
  change ((M * exponentialCount (scaleGateTimes (t / M) p) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul, exponentialCount_scaleGateTimes]
  apply (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg M)).trans
  let B := 136 * ((2 * m - 1 : ℕ) : ℝ) / polygonUniformRadius m
  have hB : 0 ≤ B := by dsimp [B]; positivity [polygonUniformRadius_pos m]
  calc
    _ = B * (((M : ℝ) * (q : ℝ) ^ 2) * Real.log q ^ 2) := by dsimp only [B]; ring
    _ ≤ _ := by gcongr; exact polygonIntervals_mul_sq_le hs.le hq

/-- The ceiling partition cancels the growth and order factors in the repeated error. -/
theorem norm_repeatedPolygonCircuit_sub_le_of_intervals (H : Fin m → A)
    (hH : ∀ i, star (H i) = H i) {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    (hN : 0 < generatorNormSum H) :
    let M := polygonIntervals (t * generatorNormSum H) q
    ‖hamiltonianCircuitOperator H hH (repeatedPolygonCircuit m q M t) -
        hamiltonianEvolution H t‖ ≤ max 1 (polygonErrorConstant m * polygonUniformRadius m ^ 2) *
          (pairCommutatorNormSum H * t / generatorNormSum H) / 4 ^ q := by
  let N := generatorNormSum H
  let α := pairCommutatorNormSum H
  let E := max 1 (polygonErrorConstant m * polygonUniformRadius m ^ 2)
  let M := polygonIntervals (t * N) q
  let τ := t / M
  have ha : 0 ≤ α := pairCommutatorNormSum_nonneg H
  have hE : 1 ≤ E := le_max_left ..
  obtain ⟨hM, hMN⟩ := polygonIntervals_spec (mul_pos ht hN) hq
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hτ : 0 ≤ τ := div_nonneg ht.le hM'.le
  have htime : τ * M = t := div_mul_cancel₀ _ hM'.ne'
  have hstep : τ * N ≤ (q : ℝ) ^ (2 / 3 : ℝ) := by
    rw [show τ * N = t * N / M by dsimp [τ]; ring]
    exact (div_le_iff₀ hM').mpr (by simpa only [mul_comm] using hMN)
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by lia)
  have hq' : (0 : ℝ) < q := by linarith
  have hτq : τ * N / q ≤ 1 := by
    apply (div_le_one hq').mpr
    apply hstep.trans
    simpa using Real.rpow_le_rpow_of_exponent_le hq₁ (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hJ : commutatorGrowth H ≤ N :=
    (commutatorGrowth_le_maxGeneratorNorm H).trans (maxGeneratorNorm_le_generatorNormSum H)
  apply (norm_repeatedPolygonCircuit_sub_le H hH hq hM ht.le hstep).trans
  calc
    _ ≤ M * (E * (τ ^ 2 * α) * (τ * N) / ((q : ℝ) ^ 2 * 4 ^ q)) := by
      have hJ₀ := commutatorGrowth_nonneg H
      gcongr
      exact le_max_right ..
    _ = (E * (α * t / N) / 4 ^ q) * (τ * N / q) ^ 2 := by
      rw [← htime]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity [zero_lt_one.trans_le hE])
      (pow_le_one₀ (by positivity) hτq)

/-- The circuit with one gate per generator, in ascending operator-product order. -/
def commutingCircuit (m : ℕ) (t : ℝ) : StructuredCircuit (ExponentialGate (Fin m)) :=
  (List.finRange m).foldr (fun i p ↦ .seq p (.gate (i, t))) .skip

/-- Zero pair-commutator sum gives the exact evolution with one exponential per generator. -/
theorem commutingCircuit_exact (H : Fin m → A) (hH : ∀ i, star (H i) = H i)
    (ha : pairCommutatorNormSum H = 0) (t : ℝ) :
    hamiltonianCircuitOperator H hH (commutingCircuit m t) = hamiltonianEvolution H t ∧
      exponentialCount (commutingCircuit m t) = m := by
  let X (i : Fin m) := (t : ℂ) • (-Complex.I) • H i
  have hc (i j : Fin m) : Commute (X i) (X j) := by
    exact (((((pairCommutatorNormSum_eq_zero_iff H).mp ha i j).smul_left _).smul_right _).smul_left
      _).smul_right _
  let build (l : List (Fin m)) := l.foldr
    (fun i (p : StructuredCircuit (ExponentialGate (Fin m))) ↦ .seq p (.gate (i, t))) .skip
  have hl (l : List (Fin m)) : hamiltonianCircuitOperator H hH (build l) =
      exp (l.map X).sum ∧ exponentialCount (build l) = l.length := by
    induction l with
    | nil => simp [build, hamiltonianCircuitOperator, StructuredCircuit.denote, exponentialCount,
        StructuredCircuit.weightedCost]
    | cons i l ih =>
      have hcomm : Commute (X i) (l.map X).sum := Commute.list_sum_right _ _ fun x hx ↦ by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        exact hc i j
      constructor
      · change exp (t • ((-Complex.I) • H i)) * hamiltonianCircuitOperator H hH (build l) = _
        rw [sweepCellReal_smul, ih.1, List.map_cons, List.sum_cons, exp_add_of_commute hcomm]
      · change exponentialCount (build l) + 1 = l.length + 1
        rw [ih.2]
  simpa only [← List.ofFn_eq_map, List.sum_ofFn, X, ← Finset.smul_sum, List.length_finRange,
    hamiltonianEvolution, build, commutingCircuit] using hl (List.finRange m)

/-- Arity-dependent prefactor used to select the time-simulation order. -/
def polygonTimeErrorConstant (m : ℕ) := max 1 (polygonErrorConstant m * polygonUniformRadius m ^ 2)

/-- Finite native circuit for prescribed time and error, including the commuting case. -/
def polygonSimulationCircuit (H : Fin m → A) (t ε : ℝ) :
    StructuredCircuit (ExponentialGate (Fin m)) :=
  if pairCommutatorNormSum H = 0 then commutingCircuit m t else
    let y := pairCommutatorNormSum H * t / (generatorNormSum H * ε)
    let q := polygonPrecisionOrder (polygonTimeErrorConstant m) y
    repeatedPolygonCircuit m q (polygonIntervals (t * generatorNormSum H) q) t

/-- For commuting Hamiltonians the simulation circuit is exact at every time and precision. -/
theorem polygonSimulationCircuit_exact_of_commuting (H : Fin m → A) (hH : ∀ i, star (H i) = H i)
    (ha : pairCommutatorNormSum H = 0) (t ε : ℝ) :
    hamiltonianCircuitOperator H hH (polygonSimulationCircuit H t ε) = hamiltonianEvolution H t ∧
      exponentialCount (polygonSimulationCircuit H t ε) = m := by
  simpa only [polygonSimulationCircuit, ha, ↓reduceIte] using commutingCircuit_exact H hH ha t

private theorem generatorNormSum_pos_of_pair_pos {B : Type*} [NormedRing B]
    (H : Fin m → B) (ha : 0 < pairCommutatorNormSum H) :
    0 < generatorNormSum H := by
  by_contra! h
  have hz : H = 0 := funext fun i ↦ norm_le_zero_iff.mp
    (((norm_le_maxGeneratorNorm H i).trans (maxGeneratorNorm_le_generatorNormSum H)).trans h)
  simp [hz, pairCommutatorNormSum] at ha

/-- Strictly positive simulation-cost constant fixed before choosing the Hamiltonians. -/
def polygonTimeCostConstant (m : ℕ) : ℝ :=
  max 1 (136 * ((2 * m - 1 : ℕ) : ℝ) / polygonUniformRadius m) *
    polygonOrderCostFactor (polygonTimeErrorConstant m)

/-- The time and precision cost prefactor is positive for every arity. -/
theorem polygonTimeCostConstant_pos (m : ℕ) : 0 < polygonTimeCostConstant m :=
  mul_pos (zero_lt_one.trans_le (le_max_left ..))
    (polygonPrecisionOrder_cost _ (le_max_left ..)).1

/-- Theorem 1(a) for positive pair-commutator norm. The additive quadratic term is the
cost of rounding the number of simulation intervals up to an integer. -/
theorem polygonSimulationCircuit_error_cost (H : Fin m → A) (hH : ∀ i, star (H i) = H i)
    (ha : 0 < pairCommutatorNormSum H) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    let V := polygonSimulationCircuit H t ε
    let L := max 2 (Real.log (pairCommutatorNormSum H * t / (generatorNormSum H * ε)))
    ‖hamiltonianCircuitOperator H hH V - hamiltonianEvolution H t‖ ≤ ε ∧
      (exponentialCount V : ℝ) ≤ polygonTimeCostConstant m *
        ((t * generatorNormSum H * L ^ (4 / 3 : ℝ) + L ^ 2) * Real.log L ^ 2) := by
  let N := generatorNormSum H
  let α := pairCommutatorNormSum H
  let y := α * t / (N * ε)
  let E := polygonTimeErrorConstant m
  let q := polygonPrecisionOrder E y
  let B := 136 * ((2 * m - 1 : ℕ) : ℝ) / polygonUniformRadius m
  have hB : 0 ≤ B := by dsimp only [B]; positivity [polygonUniformRadius_pos m]
  have hN : 0 < N := generatorNormSum_pos_of_pair_pos H ha
  have hy : 0 < y := div_pos (mul_pos ha ht) (mul_pos hN hε)
  have hE : 1 ≤ E := le_max_left ..
  obtain ⟨hq, hprec⟩ := polygonPrecisionOrder_spec hE hy
  simp only [polygonSimulationCircuit, ha.ne', ↓reduceIte]
  constructor
  · apply (norm_repeatedPolygonCircuit_sub_le_of_intervals H hH hq ht hN).trans
    change E * (α * t / N) / 4 ^ q ≤ ε
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ = ε * (E * y) := by dsimp only [y]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hprec hε.le
  · apply (exponentialCount_repeatedPolygonCircuit_le m hq (mul_pos ht hN) t).trans
    have hc := (polygonPrecisionOrder_cost E hE).2 (t * N) y (mul_pos ht hN).le
    let L := polygonAccuracy y
    have hL : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left ..)
    calc
      _ ≤ B * (polygonOrderCostFactor E *
          ((t * N * L ^ (4 / 3 : ℝ) + L ^ 2) * Real.log L ^ 2)) :=
        mul_le_mul_of_nonneg_left hc hB
      _ ≤ _ := by
        change _ ≤ (max 1 B * polygonOrderCostFactor E) * _
        rw [mul_assoc (max 1 B)]
        exact mul_le_mul_of_nonneg_right (le_max_right ..)
          (by positivity [(polygonPrecisionOrder_cost E hE).1])

/-- Qudit program for the same circuit on the original Hamiltonian terms. -/
def polygonSimulationProgram {S : Qudit} (h : Fin m → selfAdjoint (Qudit.Operator S))
    (t ε : ℝ) : UnitaryProgram S :=
  exponentialProgram h (polygonSimulationCircuit (fun i ↦ (h i).val) t ε)

attribute [-instance] sweepCellRealAlgebra in
/-- Qudit semantics for any structured circuit of exponentials on the original terms. -/
theorem toOperator_exponentialProgram_eq_hamiltonianCircuitOperator {S : Qudit}
    (h : Fin m → selfAdjoint (Qudit.Operator S)) (p : StructuredCircuit (ExponentialGate (Fin m))) :
    (exponentialProgram h p).toOperator =
      hamiltonianCircuitOperator (fun i ↦ (h i).val) (fun i ↦ (h i).prop.star_eq) p := by
  rw [toOperator_exponentialProgram, hamiltonianCircuitOperator]
  congr 2
  funext g
  apply Subtype.ext
  change exp (g.2 • schrodingerGenerator (h g.1)) =
    exp (@SMul.smul ℝ _ sweepCellRealAlgebra.toSMul g.2 (schrodingerGenerator (h g.1)))
  apply congrArg exp
  exact (Complex.coe_smul g.2 (schrodingerGenerator (h g.1))).symm.trans
    (sweepCellReal_smul g.2 (schrodingerGenerator (h g.1))).symm

/-- The qudit simulation uses precisely the operator whose error is bounded in Theorem 1(a). -/
theorem toOperator_polygonSimulationProgram {S : Qudit} (h : Fin m → selfAdjoint (Qudit.Operator S))
    (t ε : ℝ) :
    (polygonSimulationProgram h t ε).toOperator =
      hamiltonianCircuitOperator (fun i ↦ (h i).val) (fun i ↦ (h i).prop.star_eq)
        (polygonSimulationCircuit (fun i ↦ (h i).val) t ε) :=
  toOperator_exponentialProgram_eq_hamiltonianCircuitOperator h _

end QuantumProgram
