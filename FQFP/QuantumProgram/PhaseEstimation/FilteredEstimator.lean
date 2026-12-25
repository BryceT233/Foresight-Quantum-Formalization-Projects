/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.EnergyCertificate
public import FQFP.QuantumProgram.PhaseEstimation.Filter
public import FQFP.QuantumProgram.PhaseEstimation.Estimator
import FQFP.CQM.Qudit.State.TensorPower
import FQFP.CQM.Qudit.State.Spectral.OperatorSqrt

/-! # Spectral filtering with the qDRIFT phase estimator

The ideal channel tags each eigenvector with its phase register. Pulling back a joint
outcome gives a positive effect supported on just one basis direction. Consequently
coherences in the input do not change the joint probabilities.
-/

@[expose] public noncomputable section

open scoped TauCeti.DaggerCategory
open CategoryTheory MonoidalCategory DaggerCategory Qudit

namespace Qudit.POVM

variable {H K : Qudit} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- An outcome impossible on all but one basis vector has a rank-at-most-one effect. -/
theorem probability_of_single_support (M : POVM H κ) (j : κ) (b : OrthonormalBasis ι ℂ H.state)
    (i : ι) (hz : ∀ k, k ≠ i → M.probability (Density.pure (UnitState.ofBasis b k)) j = 0)
    (ρ : Density H) :
    M.probability ρ j = (ofBasis b).probability ρ i *
      M.probability (Density.pure (UnitState.ofBasis b i)) j := by
  classical
  let r := M.probability (Density.pure (UnitState.ofBasis b i)) j
  have he (k) (hk : k ≠ i) : M.op j (b k) = 0 :=
    ((M.op j).apply_eq_zero_iff_re_inner_eq_zero (M.positive j) _).mpr
      ((M.probability_pure _ _).symm.trans (hz k hk))
  have hi : inner ℂ (b i) (M.op j (b i)) = (r : ℂ) := by
    rw [show (r : ℂ) = _ from M.probability_eq_trace (Density.pure (UnitState.ofBasis b i)) j,
      Density.op_pure, Operator.trace_mul_outer]
    rfl
  have hb : M.op j (b i) = (r : ℂ) • b i := by
    rw [← b.sum_repr' (M.op j (b i)), Finset.sum_eq_single i, hi]
    · intro k _ hk
      have hs := (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr (M.positive j).isSelfAdjoint
      rw [← hs, he k hk, inner_zero_left, zero_smul]
    · simp
  have hop : M.op j = (r : ℂ) • (ofBasis b).op i := by
    rw [← Operator.sum_outer_basis b (M.op j), Finset.sum_eq_single i, hb,
      Operator.outer_smul_left]
    · rfl
    · intro k _ hk
      rw [he k hk]
      ext
      simp [Operator.outer_apply]
    · simp
  rw [probability, hop, Complex.coe_smul, Density.expectation_smul, mul_comm]
  rfl

theorem probability_tensor_product (P : POVM H ι) (M : POVM K κ) (ρ : Density H)
    (σ : Density K) (i : ι) (j : κ) :
    (P.tensor M).probability (ρ.tensor σ) (i, j) = P.probability ρ i * M.probability σ j :=
  Observable.expectation_tensor ⟨_, (P.positive i).isSelfAdjoint⟩
    ⟨_, (M.positive j).isSelfAdjoint⟩ ρ σ

end Qudit.POVM

namespace QuantumProgram.PhaseEstimation.Filter

open FourierIteration QuantumChannel

variable {H : Qudit} {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ} [NeZero m]
  (b : OrthonormalBasis κ ℂ H.state) (σ : Density H)

/-- Joint readout law on every density from the action on basis states alone. -/
theorem readoutLaw_of_eigen (Φ : QuantumChannel H (H ⊗ Memory m)) (φ : κ → ℝ)
    (hv : ∀ i, Φ.map (Density.pure (UnitState.ofBasis b i)) =
      (Density.pure (UnitState.ofBasis b i)).tensor (Density.pure (eigenRegister m (φ i)))) :
    ReadoutLaw (Φ.map σ) (POVM.ofBasis b) σ φ := by
  classical
  intro i
  let M := ((POVM.ofBasis b).tensor (decoder m)).pullback Φ
  have he (j) : M.probability (Density.pure (UnitState.ofBasis b j)) (i, zeroWord m) =
      (if j = i then 1 else 0) * ‖kernel (2 ^ m) (φ j)‖ ^ 2 := by
    unfold M
    rw [POVM.probability_pullback, hv, POVM.probability_tensor_product,
      POVM.probability_ofBasis_ofBasis, zero_probability]
  rw [← POVM.probability_pullback]
  exact (M.probability_of_single_support (i, zeroWord m) b i
    (fun j hj => by simp [he, hj]) σ).trans (by simp [he])

variable (K : ι → selfAdjoint (Operator H)) (w : ι → ℝ)

/-- Ideal channel with the same target and phase-register layout as the compiled estimator. -/
def idealChannel : (j : ℕ) → QuantumChannel H (H ⊗ Memory j)
  | 0 => (ofIsometry (ρ_ H).inv : QuantumChannel H (H ⊗ 𝟙_ Qudit))
  | j + 1 => (exactPower K w j).comp (idealChannel j)

theorem idealChannel_map (j : ℕ) :
    (idealChannel K w j).map σ =
      trajectory (S := fun n => H ⊗ Memory n) (exactPower K w) (initial σ) j := by
  induction j with
  | zero =>
    rw [idealChannel, trajectory]
    exact σ.tensorCopies_one_eq_map.symm
  | succ j ih => rw [idealChannel, trajectory, map_comp, ih]

theorem ideal_readout (E : κ → ℝ)
    (hv : ∀ i, (∑ j, w j • K j).val (b i) = (E i : ℂ) • b i) :
    ReadoutLaw ((idealChannel K w m).map σ) (POVM.ofBasis b) σ (fun i => E i + 1 / 2) := by
  apply readoutLaw_of_eigen
  intro i
  rw [idealChannel_map, ideal_trajectory K w (UnitState.ofBasis b i) (hv i), Density.tensor_pure]

/-- Filter a possibly degenerate ground space of the simulated observable.
The estimator encodes energy E as E + 1/2 turns. Aliased higher levels are excluded. -/
theorem ground_preparation (hw : ∀ i, 0 ≤ w i) (hK : ∀ i, ‖(K i).val‖ ≤ 1)
    (ε : ℕ → ℝ) (he : ∀ j, 0 < ε j) (A : Observable H) (hA : ∑ i, w i • K i = A)
    (a : A.spectralValues) {Δ : ℝ} (gap : A.GroundGap a Δ)
    (ht : turn (a.val + 1 / 2) = 1) {γ : ℝ} (hg : 0 < γ)
    (hs : ∀ x : A.spectralValues, a.val + Δ ≤ x.val → γ ≤ ‖turn (x.val + 1 / 2) - 1‖)
    (ha : ∑ j ∈ Finset.range m, ε j < A.spectralMeasurement.probability σ a) :
    let out := estimate K w hw ε σ m
    let p := A.spectralMeasurement.probability σ a
    let η := ∑ j ∈ Finset.range m, ε j
    let u := p + (1 - p) * (2 / ((2 ^ m : ℕ) * γ)) ^ 2 + η
    p - η ≤ success out ∧ success out ≤ u ∧
      ∃ hp : 0 < success out, (p - η) / u ≤
        A.spectralMeasurement.probability (retained out hp) a := by
  classical
  let G := Finset.univ.filter (fun i => A.spectralLabel i = a)
  have heig (i) : (∑ j, w j • K j).val (A.eigenbasis i) =
      (A.eigenvalue i : ℂ) • A.eigenbasis i := by rw [hA, A.apply_eigenbasis]
  have h := ideal_readout (m := m) A.eigenbasis σ K w A.eigenvalue heig
  have hm (τ : Density H) : A.spectralMeasurement.probability τ a =
      mass (POVM.ofBasis A.eigenbasis) τ G :=
    POVM.probability_coarseGrain _ _ _ _
  have ht' (i) (hi : i ∈ G) : turn (A.eigenvalue i + 1 / 2) = 1 := by
    change turn ((A.spectralLabel i).val + 1 / 2) = _
    rw [(Finset.mem_filter.mp hi).2, ht]
  have hl (i) (hi : i ∉ G) : ‖kernel (2 ^ m) (A.eigenvalue i + 1 / 2)‖ ^ 2 ≤
      (2 / ((2 ^ m : ℕ) * γ)) ^ 2 :=
    chord_bound (by positivity) hg (hs _ (gap.separation (A.spectralLabel i)
      (fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))))
  have hd := estimate_traceDistance_le K w hw hK ε he σ m
  rw [← idealChannel_map] at hd
  rw [hm] at ha
  simpa only [hm, Certified] using h.certified G ht' hl _ hd ha

end QuantumProgram.PhaseEstimation.Filter
