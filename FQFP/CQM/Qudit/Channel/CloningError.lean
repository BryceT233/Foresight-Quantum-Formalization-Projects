/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/MixPairTmul.lean: State.mixPair_tmul becomes Density.mix_tensor.
The identity mapL_convexCombo_sub behind State.mixPair_tmul_self_ne_tmul_mixPair
becomes mix_tensor_sub and Density.traceDistance_mix_tensor, allowing different factors.
AxQM/NC/Ch12/Problem12_4.lean: linearity_forbids_cloning becomes
Density.traceDistance_cloning_mix_of_map_mix, QuantumChannel.traceDistance_cloning_mix
and no_cloning_mix_with_ancilla.
We also bound the error when the two endpoint states are copied only approximately.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.FidelityTraceDistance
import FQFP.CQM.Qudit.Channel.NoCloning

/-!
# The cost of cloning a mixture

Nielsen and Chuang, Problem 12.4. Copying a classical label once and using it twice
produces correlations. Two independent copies of the mixed state have no such correlations.
We quantify the difference in trace distance, with the factor of one half in its definition.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Qudit

variable {H K : Qudit}

namespace Density

/-- Attaching a fixed state preserves binary mixtures. -/
theorem mix_tensor (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (ρ σ : Density H) (τ : Density K) :
    (mix p hp hp' ρ σ).tensor τ = mix p hp hp' (ρ.tensor τ) (σ.tensor τ) := by
  apply Density.ext
  simp only [op_tensor, op_mix, ← Operator.tensorBilinear_apply, LinearMap.map_add₂,
    LinearMap.map_smul₂]

private lemma mix_tensor_sub (c : ℂ) (A B : Operator H) (X Y : Operator K) :
    c • Operator.tensor A X + (1 - c) • Operator.tensor B Y -
      Operator.tensor (c • A + (1 - c) • B) (c • X + (1 - c) • Y) =
      (c * (1 - c)) • Operator.tensor (A - B) (X - Y) := by
  simp only [← Operator.tensorBilinear_apply, map_add, map_sub, map_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  module

/-- Exact trace distance between using the same binary label and sampling it independently
for the two systems. The formula includes both deterministic weights. -/
theorem traceDistance_mix_tensor (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ρ σ : Density H) (τ υ : Density K) :
    (mix p hp hp' (ρ.tensor τ) (σ.tensor υ)).traceDistance
      ((mix p hp hp' ρ σ).tensor (mix p hp hp' τ υ)) =
      2 * p * (1 - p) * ρ.traceDistance σ * τ.traceDistance υ := by
  simp only [traceDistance, op_tensor, op_mix, Complex.ofReal_sub, Complex.ofReal_one]
  rw [mix_tensor_sub, LinearMap.traceNorm_smul, Operator.traceNorm_tensor,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))]
  ring

/-- An affine map that copies the endpoints has a fixed error on their mixture.
Only preservation of the specified binary mixture is needed. -/
theorem traceDistance_cloning_mix_of_map_mix (f : Density H → Density (H ⊗ H))
    {ρ σ : Density H} (hρ : f ρ = ρ.tensor ρ) (hσ : f σ = σ.tensor σ)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : f (mix p hp hp' ρ σ) = mix p hp hp' (f ρ) (f σ)) :
    let μ := mix p hp hp' ρ σ
    (f μ).traceDistance (μ.tensor μ) = 2 * p * (1 - p) * ρ.traceDistance σ ^ 2 := by
  dsimp only
  rw [hm, hρ, hσ, traceDistance_mix_tensor, sq, mul_assoc]

end Density

namespace QuantumChannel

/-- With a common blank and exact copies at the endpoints, the cloning error on a mixture
is determined entirely by its weight and the original trace distance. -/
theorem traceDistance_cloning_mix (Φ : QuantumChannel (H ⊗ K) (H ⊗ H)) (τ : Density K)
    {ρ σ : Density H} (hρ : Φ.map (ρ.tensor τ) = ρ.tensor ρ)
    (hσ : Φ.map (σ.tensor τ) = σ.tensor σ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let μ := Density.mix p hp hp' ρ σ
    (Φ.map (μ.tensor τ)).traceDistance (μ.tensor μ) =
      2 * p * (1 - p) * ρ.traceDistance σ ^ 2 := by
  apply Density.traceDistance_cloning_mix_of_map_mix (fun ω => Φ.map (ω.tensor τ)) hρ hσ
  rw [Density.mix_tensor, map_mix]

/-- A copier for distinct states fails on every proper mixture of them. -/
theorem no_cloning_mix_with_ancilla (Φ : QuantumChannel (H ⊗ K) (H ⊗ H)) (τ : Density K)
    {ρ σ : Density H} (hne : ρ ≠ σ) (hρ : Φ.map (ρ.tensor τ) = ρ.tensor ρ)
    (hσ : Φ.map (σ.tensor τ) = σ.tensor σ) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    let μ := Density.mix p hp.le hp'.le ρ σ
    Φ.map (μ.tensor τ) ≠ μ.tensor μ := by
  dsimp only
  rw [Ne, ← Density.traceDistance_eq_zero_iff, traceDistance_cloning_mix Φ τ hρ hσ]
  have hd := (ρ.traceDistance_eq_zero_iff σ).not.mpr hne
  exact ne_of_gt (mul_pos (mul_pos (mul_pos zero_lt_two hp) (sub_pos.mpr hp'))
    (sq_pos_of_ne_zero hd))

/-- The trace-distance error against two independent copies of one input. -/
def cloningError (Φ : QuantumChannel H (H ⊗ H)) (ρ : Density H) : ℝ :=
  (Φ.map ρ).traceDistance (ρ.tensor ρ)

/-- Even approximate copies cannot fit both endpoints and their mixture arbitrarily well. -/
theorem le_cloningError_mix_add (Φ : QuantumChannel H (H ⊗ H)) (ρ σ : Density H)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    2 * p * (1 - p) * ρ.traceDistance σ ^ 2 ≤
      Φ.cloningError (Density.mix p hp hp' ρ σ) +
        (p * Φ.cloningError ρ + (1 - p) * Φ.cloningError σ) := by
  let μ := Density.mix p hp hp' ρ σ
  let ν := Density.mix p hp hp' (ρ.tensor ρ) (σ.tensor σ)
  have he : ν.traceDistance (μ.tensor μ) = 2 * p * (1 - p) * ρ.traceDistance σ ^ 2 := by
    rw [Density.traceDistance_mix_tensor, sq, mul_assoc]
  rw [← he, Density.traceDistance_comm]
  apply (Density.traceDistance_triangle _ (Φ.map μ) _).trans
  rw [Density.traceDistance_comm (μ.tensor μ)]
  refine add_le_add le_rfl ?_
  rw [map_mix]
  exact Density.traceDistance_mix_le p hp hp' _ _ _ _

/-- In dimension at least two every channel misses some independent double copy by at
least a quarter in trace distance. Two basis states and their midpoint suffice. -/
theorem exists_quarter_le_cloningError (Φ : QuantumChannel H (H ⊗ H))
    (hd : 2 ≤ Module.finrank ℂ H.state) : ∃ ρ, 1 / 4 ≤ Φ.cloningError ρ := by
  let b := stdOrthonormalBasis ℂ H.state
  let i : Fin (Module.finrank ℂ H.state) := ⟨0, by lia⟩
  let j : Fin (Module.finrank ℂ H.state) := ⟨1, by lia⟩
  have hij : i ≠ j := by simp [i, j]
  let ρ := Density.pure (UnitState.ofBasis b i)
  let σ := Density.pure (UnitState.ofBasis b j)
  have hdist : ρ.traceDistance σ = 1 := by
    simp [ρ, σ, Density.traceDistance_pure_pure, b.inner_eq_ite, hij]
  by_contra! h
  have hbound := Φ.le_cloningError_mix_add ρ σ (1 / 2) (by norm_num) (by norm_num)
  rw [hdist] at hbound
  linarith only [hbound, h ρ, h σ, h (Density.mix (1 / 2) (by norm_num) (by norm_num) ρ σ)]

/-- A single channel broadcasts every mixture of perfectly distinguishable endpoints.
Both marginals are exact, while the joint state differs from independent copies
by twice the variance of the binary label. -/
theorem exists_broadcasting_mixtures {ρ σ : Density H} (h : ρ.fidelity σ = 0) :
    ∃ Φ : QuantumChannel H (H ⊗ H), ∀ (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1),
      let μ := Density.mix p hp hp' ρ σ
      (Φ.map μ).partialTraceRight = μ ∧ (Φ.map μ).partialTraceLeft = μ ∧
        Φ.cloningError μ = 2 * p * (1 - p) := by
  obtain ⟨Φ, hρ, hσ⟩ := (exists_cloning_iff ρ σ).mpr (.inr ((ρ.fidelity_eq_zero_iff σ).mp h))
  have hd : ρ.traceDistance σ = 1 := by
    refine le_antisymm (ρ.traceDistance_le_one σ) ?_
    simpa only [h, sub_zero] using ρ.one_sub_fidelity_le_traceDistance σ
  refine ⟨Φ, fun p hp hp' => ?_⟩
  have he := Density.traceDistance_cloning_mix_of_map_mix Φ.map hρ hσ p hp hp'
    (Φ.map_mix p hp hp' ρ σ)
  rw [hd, one_pow, mul_one] at he
  refine ⟨?_, ?_, he⟩ <;>
    simp only [map_mix, hρ, hσ, Density.partialTraceRight_mix, Density.partialTraceLeft_mix,
      Density.partialTraceRight_tensor, Density.partialTraceLeft_tensor]

end QuantumChannel

end Qudit
