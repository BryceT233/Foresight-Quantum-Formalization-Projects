/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/CHSH.lean and AxQM/NC/Ch2/Problem2_3.lean
  isCHSHTuple_tmul and chsh_tmul_sq become Observable.isCHSHTuple_tensor and
  Observable.chsh_sq. PureState.expectation_chsh_tmul_le becomes
  Observable.abs_expectation_chsh_le for mixed inputs and both signs.
  The separability criterion uses FQFP's finite product decompositions.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Star.CHSH
public import FQFP.CQM.Qudit.Measurement.Involution
public import FQFP.CQM.Qudit.State.Composite.Separable
import FQFP.CQM.Qudit.Measurement.PrettyGood

/-!
# CHSH correlations of two quantum systems

Nielsen and Chuang, Problem 2.3, equations (2.233) and (2.234).
We order the settings as `A₀ = R`, `A₁ = Q`, `B₀ = S`, `B₁ = T`.
The last correlation has a minus sign. All bounds apply to mixed states.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Qudit.Observable

variable {H K : Qudit} (A₀ A₁ : Observable H) (B₀ B₁ : Observable K)

/-- The Bell observable with the negative sign on the last pair of settings. -/
def chsh : Observable (H ⊗ K) :=
  A₀.tensor B₀ + A₀.tensor B₁ + A₁.tensor B₀ - A₁.tensor B₁

/-- The four correlations can be measured on separate copies. -/
theorem expectation_chsh (ρ : Density (H ⊗ K)) :
    (chsh A₀ A₁ B₀ B₁).expectation ρ =
      (A₀.tensor B₀).expectation ρ + (A₀.tensor B₁).expectation ρ +
      (A₁.tensor B₀).expectation ρ - (A₁.tensor B₁).expectation ρ := by
  change ρ.expectation ((A₀.tensor B₀).val + (A₀.tensor B₁).val +
    (A₁.tensor B₀).val - (A₁.tensor B₁).val) = _
  rw [Density.expectation_sub, Density.expectation_add, Density.expectation_add]
  rfl

private lemma chsh_val :
    (chsh A₀ A₁ B₀ B₁).val =
      let L := Operator.tensorOneHom H K
      let R := Operator.oneTensorHom H K
      L A₀.val * R B₀.val + L A₀.val * R B₁.val + L A₁.val * R B₀.val - L A₁.val * R B₁.val := by
  simp only [Operator.tensorOneHom_apply, Operator.oneTensorHom_apply, Operator.tensor_mul_tensor,
    mul_one, one_mul]
  rfl

variable (ha : A₀.val * A₀.val = 1) (ha' : A₁.val * A₁.val = 1)
  (hb : B₀.val * B₀.val = 1) (hb' : B₁.val * B₁.val = 1)

include ha ha' hb hb' in
/-- Operators on opposite factors commute, even for incompatible local settings. -/
theorem isCHSHTuple_tensor :
    IsCHSHTuple (Operator.tensorOneHom H K A₀.val) (Operator.tensorOneHom H K A₁.val)
      (Operator.oneTensorHom H K B₀.val) (Operator.oneTensorHom H K B₁.val) where
  A₀_inv := by rw [sq, ← map_mul, ha, map_one]
  A₁_inv := by rw [sq, ← map_mul, ha', map_one]
  B₀_inv := by rw [sq, ← map_mul, hb, map_one]
  B₁_inv := by rw [sq, ← map_mul, hb', map_one]
  A₀_sa := by rw [← map_star, A₀.prop.star_eq]
  A₁_sa := by rw [← map_star, A₁.prop.star_eq]
  B₀_sa := by rw [← map_star, B₀.prop.star_eq]
  B₁_sa := by rw [← map_star, B₁.prop.star_eq]
  A₀B₀_commutes := Operator.commute_tensor_one_one_tensor _ _
  A₀B₁_commutes := Operator.commute_tensor_one_one_tensor _ _
  A₁B₀_commutes := Operator.commute_tensor_one_one_tensor _ _
  A₁B₁_commutes := Operator.commute_tensor_one_one_tensor _ _

include ha ha' hb hb' in
/-- The correction to four times the identity factors into two local commutators. -/
theorem chsh_sq :
    (chsh A₀ A₁ B₀ B₁).val ^ 2 =
      4 - Operator.tensor ⁅A₀.val, A₁.val⁆ ⁅B₀.val, B₁.val⁆ := by
  rw [chsh_val, (isCHSHTuple_tensor A₀ A₁ B₀ B₁ ha ha' hb hb').sq_chsh]
  simp only [Ring.lie_def, ← map_mul, ← map_sub]
  rw [Operator.tensorOneHom_apply, Operator.oneTensorHom_apply, Operator.tensor_mul_tensor,
    mul_one, one_mul]

include ha ha' hb hb' in
private theorem expectation_chsh_le (ρ : Density (H ⊗ K)) :
    (chsh A₀ A₁ B₀ B₁).expectation ρ ≤ 2 * Real.sqrt 2 := by
  have h := ρ.expectation_mono (tsirelson_inequality _ _ _ _
    (isCHSHTuple_tensor A₀ A₁ B₀ B₁ ha ha' hb hb'))
  rw [expectation, chsh_val]
  simpa only [Density.expectation_smul, Density.expectation_one, mul_one, pow_succ _ 2,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using h

include ha ha' hb hb' in
/-- Tsirelson's bound in absolute value for arbitrary finite-dimensional systems. -/
theorem abs_expectation_chsh_le (ρ : Density (H ⊗ K)) :
    |(chsh A₀ A₁ B₀ B₁).expectation ρ| ≤ 2 * Real.sqrt 2 := by
  refine abs_le.mpr ⟨neg_le.mp ?_, expectation_chsh_le A₀ A₁ B₀ B₁ ha ha' hb hb' ρ⟩
  have h := expectation_chsh_le (-A₀) (-A₁) B₀ B₁
    (by change -A₀.val * -A₀.val = 1; rw [neg_mul_neg, ha])
    (by change -A₁.val * -A₁.val = 1; rw [neg_mul_neg, ha']) hb hb' ρ
  have he : (chsh (-A₀) (-A₁) B₀ B₁).val = -(chsh A₀ A₁ B₀ B₁).val := by
    simp only [chsh_val, (selfAdjoint (Operator H)).coe_neg, map_neg, neg_mul]
    abel
  simpa only [expectation, he, Density.expectation, Density.expectationComplex, neg_mul,
    Operator.trace, map_neg, Complex.neg_re] using h

/-- A sign observable has mean in the closed interval from minus one to one. -/
theorem abs_expectation_le_one_of_mul_self (A : Observable H) (h : A.val * A.val = 1)
    (ρ : Density H) : |A.expectation ρ| ≤ 1 := by
  have hv := A.variance_nonneg ρ
  rw [variance, sq A.val, h, Density.expectation_one, sub_nonneg] at hv
  rwa [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]

private lemma abs_chsh_scalar_le {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    |a * c + a * d + b * c - b * d| ≤ 2 := by
  rw [← mul_add, add_sub_assoc, ← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha)
    (mul_le_of_le_one_left (abs_nonneg _) hb)).trans ?_
  rw [abs_le] at hc hd
  rcases abs_choice (c + d) with h | h <;> rcases abs_choice (c - d) with k | k <;>
    rw [h, k] <;> linarith

include ha ha' hb hb' in
/-- Convex combinations of product states obey the classical CHSH bound. -/
theorem abs_expectation_chsh_le_of_isSeparable {ρ : Density (H ⊗ K)} (hρ : ρ.IsSeparable) :
    |(chsh A₀ A₁ B₀ B₁).expectation ρ| ≤ 2 := by
  have hp (σ : Density H) (τ : Density K) :
      |(chsh A₀ A₁ B₀ B₁).expectation (σ.tensor τ)| ≤ 2 := by
    simp only [expectation_chsh, expectation_tensor]
    exact abs_chsh_scalar_le (A₀.abs_expectation_le_one_of_mul_self ha σ)
      (A₁.abs_expectation_le_one_of_mul_self ha' σ)
      (B₀.abs_expectation_le_one_of_mul_self hb τ) (B₁.abs_expectation_le_one_of_mul_self hb' τ)
  obtain ⟨ι, _, w, hw, hs, σ, τ, rfl⟩ := (Density.isSeparable_iff_exists_mixture ρ).mp hρ
  rw [expectation, Density.expectation_mixture]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (show ∑ i, w i * 2 ≤ 2 by rw [← Finset.sum_mul, hs, one_mul]))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (hp _ _) (hw i)

include ha ha' hb hb' in
/-- A CHSH violation certifies entanglement without purity assumptions. -/
theorem isEntangled_of_lt_abs_expectation_chsh {ρ : Density (H ⊗ K)}
    (h : 2 < |(chsh A₀ A₁ B₀ B₁).expectation ρ|) : ρ.IsEntangled :=
  fun hs => h.not_ge (abs_expectation_chsh_le_of_isSeparable A₀ A₁ B₀ B₁ ha ha' hb hb' hs)

include ha ha' hb hb' in
/-- Commuting settings on either side prevent a violation, even for an entangled state. -/
theorem abs_expectation_chsh_le_of_commute (ρ : Density (H ⊗ K))
    (h : Commute A₀.val A₁.val ∨ Commute B₀.val B₁.val) :
    |(chsh A₀ A₁ B₀ B₁).expectation ρ| ≤ 2 := by
  have he : Operator.tensor ⁅A₀.val, A₁.val⁆ ⁅B₀.val, B₁.val⁆ = 0 := by
    rw [← Operator.tensorBilinear_apply, Ring.lie_def, Ring.lie_def]
    rcases h with h | h <;> simp [h.eq]
  have hv := (chsh A₀ A₁ B₀ B₁).variance_nonneg ρ
  rw [variance, chsh_sq A₀ A₁ B₀ B₁ ha ha' hb hb', he, sub_zero, sub_nonneg,
    show (4 : Operator (H ⊗ K)) = (4 : ℝ) • 1 by
      rw [← Nat.cast_ofNat (R := ℝ) (n := 4), Nat.cast_smul_eq_nsmul]; norm_num,
    Density.expectation_smul, Density.expectation_one, mul_one] at hv
  rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
  exact hv.trans_eq (by norm_num)

end Qudit.Observable
