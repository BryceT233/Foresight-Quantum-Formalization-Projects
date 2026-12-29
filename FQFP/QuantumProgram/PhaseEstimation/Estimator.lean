/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

module

public import FQFP.QuantumProgram.PhaseEstimation.Readout
public import FQFP.CQM.Qudit.Measurement.CoarseGrain
public import FQFP.QuantumProgram.PhaseEstimation.Simulation

/-!
# An executable channel model for the approximate energy measurement

A stage introduces a fresh control in the plus state, simulates its controlled power and
prepends it to the retained Fourier register. The target stays live between stages.
-/

@[expose] public noncomputable section

open scoped TauCeti.DaggerCategory

namespace QuantumProgram.PhaseEstimation

open CategoryTheory MonoidalCategory DaggerCategory Qudit Qudit.Qubit Qudit.QuantumChannel
open FourierIteration
open scoped TensorProduct

variable {H : Qudit} {ι : Type*} [Fintype ι]

/-- Surround a controlled simulation by fresh-control preparation and register reordering. -/
def appendStage (R : Qudit) (Φ : QuantumChannel ((Qubit ⊗ H) ⊗ R) ((Qubit ⊗ H) ⊗ R)) :
    QuantumChannel (H ⊗ R) (H ⊗ (Qubit ⊗ R)) := by
  let prep := ketArrow (phaseState 0).val
  letI : IsIsometry prep := (isIsometry_ketArrow_iff _).2 (phaseState 0).norm_eq_one
  let input := (λ_ (H ⊗ R)).inv ≫ (prep ⊗ₘ 𝟙 (H ⊗ R)) ≫ (α_ Qubit H R).inv
  let output := ((β_ Qubit H).hom ⊗ₘ 𝟙 R) ≫ (α_ H Qubit R).hom
  exact (ofIsometry output).comp (Φ.comp (ofIsometry input))

private lemma appendStage_error (R : Qudit) (Φ Ψ : QuantumChannel ((Qubit ⊗ H) ⊗ R)
    ((Qubit ⊗ H) ⊗ R)) {ε : ℝ} (he : ∀ τ, (Φ.map τ).traceDistance (Ψ.map τ) ≤ ε)
    (ρ : Density (H ⊗ R)) :
    ((appendStage R Φ).map ρ).traceDistance ((appendStage R Ψ).map ρ) ≤ ε := by
  unfold appendStage
  simp only [map_comp]
  exact (traceDistance_map_le _ _ _).trans (he _)

variable (K : ι → selfAdjoint (Operator H)) (w : ι → ℝ)

private lemma idealStage_pure {e : ℝ} (v : UnitState H)
    (hv : (∑ i, w i • K i).val v.val = (e : ℂ) • v.val)
    (R : Qudit) (r : UnitState R) (t : ℝ) :
    (appendStage R (idealStage K w R t)).map (Density.pure (v.tensor r)) =
      Density.pure (v.tensor ((phaseState (t * e + t / 2)).tensor r)) := by
  let U := hamiltonianRotation (∑ i, w i • controlledHamiltonian H (K i)) (-t)
  have he := shifted_eigenphase (t := t) _ (rotation_eigen hv t) 0
  rw [zero_add] at he
  unfold appendStage idealStage stage
  rw [show ofUnitary U = ofIsometry (unitaryHom U) by rfl, ← ofIsometry_id H, ← ofIsometry_id R,
    ← ofIsometry_tensor, ← ofIsometry_comp, ← ofIsometry_tensor]
  simp only [map_comp, map_ofIsometry, Density.map_pure]
  apply congrArg Density.pure
  apply Subtype.ext
  simp only [UnitState.coe_map, UnitState.coe_tensor]
  have hx : TensorProduct.map (phaseShift (t / 2)).asHom.hom LinearMap.id
      ((unitaryHom U).hom ((phaseState 0).val ⊗ₜ[ℂ] v.val)) =
        (phaseState (t * e + t / 2)).val ⊗ₜ[ℂ] v.val := by
    change Operator.tensor (phaseShift (t / 2)).asHom.hom (1 : Operator H)
      (U.val ((phaseState 0).val ⊗ₜ[ℂ] v.val)) = _
    dsimp [U]
    rwa [ideal_residual]
  simp only [hom_comp, LinearMap.comp_apply, hom_tensorHom, hom_id, hom_inv_leftUnitor,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_symm_apply, ketArrow, hom_ofHom,
    hom_inv_associator]
  have hin : TensorProduct.map (ket (phaseState 0).val)
      (LinearMap.id : Operator (H ⊗ R)) ((1 : ℂ) ⊗ₜ[ℂ] (v.val ⊗ₜ[ℂ] r.val)) =
        (phaseState 0).val ⊗ₜ[ℂ] (v.val ⊗ₜ[ℂ] r.val) := by
    rw [TensorProduct.map_tmul, hom_ket_apply, one_smul, LinearMap.id_apply]
  rw [hin, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.comp_apply, hx,
    LinearMap.id_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

/-- Normalized scalar representing a register with no controls. -/
def emptyRegister : UnitState (Memory 0) := ⟨(1 : ℂ), by change inner ℂ (1 : ℂ) 1 = 1; simp⟩

private lemma eigenRegister_zero (φ : ℝ) : eigenRegister 0 φ = emptyRegister := rfl

/-- An empty register together with the live target. -/
def initial (ρ : Density H) : Density (H ⊗ Memory 0) := ρ.tensor (Density.pure emptyRegister)

private lemma initial_pure (v : UnitState H) (φ : ℝ) :
    initial (Density.pure v) = Density.pure (v.tensor (eigenRegister 0 φ)) := by
  rw [eigenRegister_zero]
  exact Density.tensor_pure _ _

/-- The state after building the register with independent averaged qDRIFT powers. -/
def estimate (hw : ∀ i, 0 ≤ w i) (ε : ℕ → ℝ) (ρ : Density H) (m : ℕ) :
    Density (H ⊗ Memory m) :=
  trajectory (S := fun j => H ⊗ Memory j) (fun j =>
    appendStage (Memory j) (sampledStage K w hw (Memory j) (Real.pi * weight j) (ε j)))
    (initial ρ) m

private lemma register_succ (m : ℕ) (e : ℝ) :
    eigenRegister (m + 1) (e + 1 / 2) =
      (phaseState ((Real.pi * weight m) * e + Real.pi * weight m / 2)).tensor
        (eigenRegister m (e + 1 / 2)) := by
  apply Subtype.ext
  change (phaseState _).val ⊗ₜ[ℂ] _ = (phaseState _).val ⊗ₜ[ℂ] _
  congr 2
  · congr 2
    simp [weight, pow_succ]
    ring
  · funext i
    simp [Fin.tail, Fin.val_rev]

/-- One exact controlled power with a new leading control. -/
def exactPower (j : ℕ) : QuantumChannel (H ⊗ Memory j) (H ⊗ Memory (j + 1)) :=
  appendStage (Memory j) (idealStage K w (Memory j) (Real.pi * weight j))

private lemma exactPower_eigen {e : ℝ} (v : UnitState H)
    (hv : (∑ i, w i • K i).val v.val = (e : ℂ) • v.val) (j : ℕ) :
    (exactPower K w j).map (Density.pure (v.tensor (eigenRegister j (e + 1 / 2)))) =
      Density.pure (v.tensor (eigenRegister (j + 1) (e + 1 / 2))) := by
  calc
    _ = Density.pure (v.tensor ((phaseState
      ((Real.pi * weight j) * e + Real.pi * weight j / 2)).tensor
      (eigenRegister j (e + 1 / 2)))) := idealStage_pure K w v hv _ _ _
    _ = _ := congrArg (fun r : UnitState (Qubit ⊗ Memory j) => Density.pure (v.tensor r))
      (register_succ j e).symm

private lemma trajectory_eq {S : ℕ → Qudit}
    (Ψ : ∀ j, QuantumChannel (S j) (S (j + 1))) (ρ : Density (S 0)) (σ : ∀ j, Density (S j))
    (h₀ : ρ = σ 0) (hstep : ∀ j, (Ψ j).map (σ j) = σ (j + 1)) (j : ℕ) :
    trajectory Ψ ρ j = σ j := by
  induction j with
  | zero => exact h₀
  | succ j ih => exact (congrArg (Ψ j).map ih).trans (hstep j)

lemma ideal_trajectory {e : ℝ} (v : UnitState H)
    (hv : (∑ i, w i • K i).val v.val = (e : ℂ) • v.val) (j : ℕ) :
    trajectory (S := fun n => H ⊗ Memory n) (exactPower K w) (initial (Density.pure v)) j =
      Density.pure (v.tensor (eigenRegister j (e + 1 / 2))) := by
  refine trajectory_eq (S := fun n => H ⊗ Memory n) (exactPower K w) _
    (fun n => Density.pure (v.tensor (eigenRegister n (e + 1 / 2)))) ?_
    (exactPower_eigen K w v hv) j
  exact initial_pure v _

/-- The sum of the stage errors controls the joint output, including a coherent target. -/
theorem estimate_traceDistance_le (hw : ∀ i, 0 ≤ w i) (hK : ∀ i, ‖(K i).val‖ ≤ 1)
    (ε : ℕ → ℝ) (he : ∀ j, 0 < ε j) (σ : Density H) (m : ℕ) :
    (estimate K w hw ε σ m).traceDistance
      (trajectory (S := fun n => H ⊗ Memory n) (exactPower K w) (initial σ) m) ≤
        ∑ j ∈ Finset.range m, ε j := by
  unfold estimate
  rw [← zero_add (∑ j ∈ Finset.range m, ε j), ← Density.traceDistance_self (initial σ)]
  apply traceDistance_trajectory_le
  intro j
  exact appendStage_error _ _ _ (stage_traceDistance_le K w hw hK _ (he j))

/-- Trace-distance certificate against the explicit ideal eigenphase register at every depth. -/
theorem estimate_eigen_le (hw : ∀ i, 0 ≤ w i) (hK : ∀ i, ‖(K i).val‖ ≤ 1)
    (ε : ℕ → ℝ) (he : ∀ j, 0 < ε j) {e : ℝ} (v : UnitState H)
    (hv : (∑ i, w i • K i).val v.val = (e : ℂ) • v.val) (m : ℕ) :
    (estimate K w hw ε (Density.pure v) m).traceDistance
      (Density.pure (v.tensor (eigenRegister m (e + 1 / 2)))) ≤ ∑ j ∈ Finset.range m, ε j := by
  have h := estimate_traceDistance_le K w hw hK ε he (Density.pure v) m
  rwa [ideal_trajectory K w v hv] at h

/-- Words outside the allowed circular phase window. -/
def badWords (m : ℕ) (φ δ : ℝ) : Finset (Fin m → Fin 2) := by
  classical
  exact Finset.univ.filter fun y => ¬Within δ (φ - binaryValue y / 2 ^ m)

/-- Discard the target and apply the inverse Fourier gate to the retained controls. -/
def decode (H : Qudit) (m : ℕ) : QuantumChannel (H ⊗ Memory m) (Memory m) :=
  (ofIsometry (qftGate m)†).comp (partialTraceLeft H (Memory m))

private lemma ideal_badWords {m : ℕ} [NeZero m] (φ δ : ℝ) (v : UnitState H) :
    ∑ y ∈ badWords m φ δ, (POVM.ofBasis (registerBasis (ZBasis 2) m)).probability
      ((decode H m).map (Density.pure (v.tensor (eigenRegister m φ)))) y =
        failure (2 ^ m) φ δ := by
  classical
  simp only [decode, map_comp, map_partialTraceLeft, ← Density.tensor_pure,
    Density.partialTraceLeft_tensor, map_ofIsometry, Density.map_pure, inverseGate_probability]
  rw [badWords, Finset.sum_filter, failure, ← Fin.sum_univ_eq_sum_range, ← (wordEquiv m).sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  simp [wordEquiv_val, missed, readout, ite_not]

/-- Report whether a decoded word misses the requested circular phase window. -/
def failureMeasurement (m : ℕ) (φ δ : ℝ) : POVM (Memory m) Bool :=
  (POVM.ofBasis (registerBasis (ZBasis 2) m)).coarseGrain (fun y => decide (y ∈ badWords m φ δ))

/-- At the chosen depth each stage contributes its tolerance once to the failure budget. -/
theorem estimate_success_of_sum_le (hw : ∀ i, 0 ≤ w i) (hK : ∀ i, ‖(K i).val‖ ≤ 1)
    (ε : ℕ → ℝ) (he : ∀ j, 0 < ε j) {e δ p P : ℝ} (v : UnitState H)
    (hv : (∑ i, w i • K i).val v.val = (e : ℂ) • v.val)
    (hd : 0 < δ) (hδ : δ ≤ 1 / 2) (hp : 0 < p)
    (hb : p + ∑ j ∈ Finset.range (confidenceBits δ p), ε j ≤ P) :
    let m := confidenceBits δ p
    let out := (decode H m).map (estimate K w hw ε (Density.pure v) m)
    1 - P ≤ ∑ y ∈ (badWords m (e + 1 / 2) δ)ᶜ,
      (POVM.ofBasis (registerBasis (ZBasis 2) m)).probability out y := by
  classical
  let m := confidenceBits δ p
  let : NeZero m := ⟨(confidenceBits_pos hd hδ).ne'⟩
  let φ := e + 1 / 2
  let M := POVM.ofBasis (registerBasis (ZBasis 2) m)
  let ideal := (decode H m).map (Density.pure (v.tensor (eigenRegister m φ)))
  have ht := ((decode H m).traceDistance_map_le _ _).trans
    (estimate_eigen_le K w hw hK ε he v hv m)
  refine success_of_traceDistance_le M (badWords m φ δ)ᶜ ht ?_ hb
  have hsum := (Finset.sum_add_sum_compl (badWords m φ δ) _).trans (M.sum_probability ideal)
  have hbad := (ideal_badWords (m := m) φ δ v).le.trans (failure_confidenceBits_le hd hδ hp φ)
  exact sub_le_iff_le_add'.mpr (hsum.ge.trans (add_le_add hbad le_rfl))

/-- Single-run success expressed as a sum over the accepted words of the original readout. -/
theorem estimate_success (hw : ∀ i, 0 ≤ w i) (hK : ∀ i, ‖(K i).val‖ ≤ 1)
    (ε : ℕ → ℝ) (he : ∀ j, 0 < ε j) {e δ p P : ℝ} (v : UnitState H)
    (hv : (∑ i, w i • K i).val v.val = (e : ℂ) • v.val)
    (hd : 0 < δ) (hδ : δ ≤ 1 / 2) (hp : 0 < p)
    (hb : p + 2 * ∑ j ∈ Finset.range (confidenceBits δ p), ε j ≤ P) :
    let m := confidenceBits δ p
    let out := (decode H m).map (estimate K w hw ε (Density.pure v) m)
    1 - P ≤ ∑ y ∈ (badWords m (e + 1 / 2) δ)ᶜ,
      (POVM.ofBasis (registerBasis (ZBasis 2) m)).probability out y := by
  apply estimate_success_of_sum_le K w hw hK ε he v hv hd hδ hp
  linarith only [hb, Finset.sum_nonneg (s := Finset.range (confidenceBits δ p))
    (fun j _ => (he j).le)]

/-- The Boolean failure test reports false with probability at least `1 - P`. -/
theorem estimate_success_probability (hw : ∀ i, 0 ≤ w i) (hK : ∀ i, ‖(K i).val‖ ≤ 1)
    (ε : ℕ → ℝ) (he : ∀ j, 0 < ε j) {e δ p P : ℝ} (v : UnitState H)
    (hv : (∑ i, w i • K i).val v.val = (e : ℂ) • v.val)
    (hd : 0 < δ) (hδ : δ ≤ 1 / 2) (hp : 0 < p)
    (hb : p + 2 * ∑ j ∈ Finset.range (confidenceBits δ p), ε j ≤ P) :
    let m := confidenceBits δ p
    let out := (decode H m).map (estimate K w hw ε (Density.pure v) m)
    1 - P ≤ (failureMeasurement m (e + 1 / 2) δ).probability out false := by
  simpa only [failureMeasurement, POVM.probability_notMem] using
    estimate_success K w hw hK ε he v hv hd hδ hp hb

/-- Estimates whose ordinary energy representatives lie inside the requested tolerance. -/
def energyWords (m : ℕ) (Λ E d : ℝ) : Finset (Fin m → Fin 2) := by
  classical
  exact Finset.univ.filter fun y => |E - energy Λ (binaryValue y / 2 ^ m)| ≤ d

/-- Energy estimation with ideal failure budget `p` and total simulation tolerance `B`.
For instance, `p = 2 * P / 3` permits `B = P / 3` at the same register depth. -/
theorem estimate_energy_success_of_budget (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i) (hs : 0 < ∑ i, h i)
    (hK : ∀ i, ‖(K i).val‖ ≤ 1) (v : UnitState H) {E d p B P : ℝ}
    (hv : (∑ i, h i • K i).val v.val = (E : ℂ) • v.val) (hd : 0 < d)
    (hp : 0 < p) (hB : 0 < B) (hb : p + B ≤ P)
    (hl : d / (2 * ∑ i, h i) < E / (2 * ∑ i, h i) + 1 / 2)
    (hr : E / (2 * ∑ i, h i) + 1 / 2 < 1 - d / (2 * ∑ i, h i)) :
    let Λ := ∑ i, h i
    let m := confidenceBits (d / (2 * Λ)) p
    let out := (decode H m).map (estimate K (strengths h) (fun i => div_nonneg (hh i)
      (by positivity)) (tolerance m B) (Density.pure v) m)
    1 - P ≤ ∑ y ∈ energyWords m Λ E d,
      (POVM.ofBasis (registerBasis (ZBasis 2) m)).probability out y := by
  classical
  let Λ := ∑ i, h i
  let e := E / (2 * Λ)
  let δ := d / (2 * Λ)
  let m := confidenceBits δ p
  have hd' : 0 < δ := div_pos hd (by dsimp [Λ]; positivity)
  have hw : δ ≤ 1 / 2 := by dsimp [δ, Λ]; linarith
  have hm : 0 < m := confidenceBits_pos hd' hw
  have hn : ∀ i, 0 ≤ strengths h i := fun i => div_nonneg (hh i) (by positivity)
  have hsuccess := estimate_success_of_sum_le K (strengths h) hn hK (tolerance m B)
    (tolerance_pos hm hB) v (normalized_eigen K h hv) hd' hw hp (P := P)
    (by rwa [sum_tolerance hm])
  apply hsuccess.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun y _ _ => POVM.probability_nonneg _ _ _)
  intro y hy
  have hg : Within δ ((e + 1 / 2) - binaryValue y / 2 ^ m) := by
    simpa [badWords] using hy
  have hbnd : (binaryValue y : ℝ) < 2 ^ m := by
    exact_mod_cast (wordEquiv_val y ▸ (wordEquiv m y).isLt)
  have h := energy_error_le hs.le hl hr (by positivity : 0 ≤ (binaryValue y : ℝ) / 2 ^ m)
    ((div_lt_one (by positivity)).mpr hbnd) hg
  have hE : energy Λ (e + 1 / 2) = E := by dsimp [energy, e, Λ]; field_simp; ring
  have hδ : 2 * Λ * δ = d := by dsimp [δ, Λ]; field_simp
  change |energy Λ (e + 1 / 2) - energy Λ ((binaryValue y : ℝ) / 2 ^ m)| ≤ 2 * Λ * δ at h
  rw [hE, hδ] at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

/-- Single-run energy guarantee for the original weighted Hamiltonian with a guarded eigenphase.
Uses the split `p = 2 P / 3` and the rotation-optimal positive schedule of total size `P / 6`. -/
theorem estimate_energy_success (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i) (hs : 0 < ∑ i, h i)
    (hK : ∀ i, ‖(K i).val‖ ≤ 1) (v : UnitState H) {E d P : ℝ}
    (hv : (∑ i, h i • K i).val v.val = (E : ℂ) • v.val) (hd : 0 < d) (hp : 0 < P)
    (hl : d / (2 * ∑ i, h i) < E / (2 * ∑ i, h i) + 1 / 2)
    (hr : E / (2 * ∑ i, h i) + 1 / 2 < 1 - d / (2 * ∑ i, h i)) :
    let Λ := ∑ i, h i
    let m := confidenceBits (d / (2 * Λ)) (2 * P / 3)
    let out := (decode H m).map (estimate K (strengths h) (fun i => div_nonneg (hh i)
      (by positivity)) (tolerance m (P / 6)) (Density.pure v) m)
    1 - P ≤ ∑ y ∈ energyWords m Λ E d,
      (POVM.ofBasis (registerBasis (ZBasis 2) m)).probability out y :=
  estimate_energy_success_of_budget K h hh hs hK v hv hd (p := 2 * P / 3) (B := P / 6)
    (by positivity) (by positivity) (by linarith) hl hr

/-- For any input density, sample its energy spectral measure and estimate the sampled energy.
Degenerate eigenvalues may occupy several basis labels and each carries its own Born weight. -/
theorem spectral_energy_success {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℂ H.state)
    (ρ : Density H) (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i) (hs : 0 < ∑ i, h i)
    (hK : ∀ i, ‖(K i).val‖ ≤ 1) (E : κ → ℝ) {d P : ℝ} (hd : 0 < d) (hp : 0 < P)
    (hv : ∀ k, (∑ i, h i • K i).val (b k) = (E k : ℂ) • b k)
    (hl : ∀ k, d / (2 * ∑ i, h i) < E k / (2 * ∑ i, h i) + 1 / 2)
    (hr : ∀ k, E k / (2 * ∑ i, h i) + 1 / 2 < 1 - d / (2 * ∑ i, h i)) :
    let Λ := ∑ i, h i
    let m := confidenceBits (d / (2 * Λ)) (2 * P / 3)
    let out k := (decode H m).map (estimate K (strengths h) (fun i => div_nonneg (hh i)
      (by positivity)) (tolerance m (P / 6)) (Density.pure (UnitState.ofBasis b k)) m)
    1 - P ≤ ∑ k, (POVM.ofBasis b).probability ρ k *
      ∑ y ∈ energyWords m Λ (E k) d, (POVM.ofBasis (registerBasis (ZBasis 2) m)).probability
        (out k) y := by
  calc
    _ = ∑ k, (POVM.ofBasis b).probability ρ k * (1 - P) := by
      rw [← Finset.sum_mul, POVM.sum_probability, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (estimate_energy_success K h hh hs hK (UnitState.ofBasis b k) (hv k) hd hp (hl k) (hr k))
      ((POVM.ofBasis b).probability_nonneg ρ k)

end QuantumProgram.PhaseEstimation
