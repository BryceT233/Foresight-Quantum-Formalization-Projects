/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch11/Theorem11_6.lean: State.abs_vonNeumannEntropy_sub_le_fannes and
State.abs_vonNeumannEntropy_sub_le_fannes_weak become the two Density theorems
of the same names. We derive both from TauCeti's sharp matrix bound, extending
the first theorem's range from 2D ≤ 1/e to D ≤ 1/e.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.SpecialFunctions.Fannes
public import FQFP.CQM.Qudit.Entropy.Basic
public import FQFP.CQM.Qudit.Error.TraceDistance
import TauCeti.Analysis.Matrix.Entropy.FannesAudenaert

/-!
# Continuity of von Neumann entropy in trace distance

Entropy is measured in nats. The sharp bound uses the actual trace distance
`D = ‖ρ - σ‖₁ / 2` (Watrous, *The Theory of Quantum Information*, Theorem 5.26).
For an upper bound on the distance, cap the argument at the entropy maximum
`1 - 1/d` before applying monotonicity. The two textbook Fannes bounds use `2D`.
-/

open Real

namespace Qudit.Density

variable {H : Qudit}

-- The same change of coordinates handles the entropy and the trace norm.
private lemma sum_eigenvalues_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H.state) {A : Operator H} (ha : A.IsSymmetric)
    (hm : (LinearMap.toMatrixOrthonormal b A).IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (hm.eigenvalues₀ i) = ∑ i, f (ha.eigenvalues rfl i) := by
  have he : Finset.univ.val.map hm.eigenvalues₀ = Finset.univ.val.map (ha.eigenvalues rfl) := by
    apply Multiset.map_injective (RCLike.ofReal_injective (K := ℂ))
    rw [Multiset.map_map, Multiset.map_map, ← hm.roots_charpoly_eq_eigenvalues₀,
      ← ha.roots_charpoly_eq_eigenvalues rfl]
    exact congrArg Polynomial.roots (LinearMap.charpoly_toMatrix A b.toBasis)
  simpa only [Finset.sum, Multiset.map_map, Function.comp_def] using
    congrArg (fun s : Multiset ℝ => (s.map f).sum) he

public section

variable (ρ σ : Density H)

/-- The Fannes–Audenaert inequality for arbitrary densities, including singular states. -/
theorem abs_sub_vonNeumannEntropy_le_qaryEntropy :
    |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤
      qaryEntropy (Module.finrank ℂ H.state) (ρ.traceDistance σ) := by
  let b := ρ.eigenbasis
  have he (τ : Density H) : (τ.toMatrix b).vonNeumannEntropy = τ.vonNeumannEntropy := by
    rw [(τ.posSemidef_toMatrix b).1.vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀]
    exact sum_eigenvalues_toMatrix b τ.positive.isSymmetric _ negMulLog
  have hm := (ρ.posSemidef_toMatrix b).1.sub (σ.posSemidef_toMatrix b).1
  have ht : RCLike.re (cfc (fun x : ℝ => |x|) (ρ.toMatrix b - σ.toMatrix b)).trace / 2 =
      ρ.traceDistance σ := by
    rw [hm.re_trace_cfc_abs, traceDistance_eq_sum_abs_eigenvalues]
    unfold toMatrix at hm ⊢
    simp only [← map_sub] at hm ⊢
    exact congrArg (· / 2) (sum_eigenvalues_toMatrix b
      (ρ.positive.isSymmetric.sub σ.positive.isSymmetric) hm (fun x => |x|))
  have h := (ρ.posSemidef_toMatrix b).abs_sub_vonNeumannEntropy_le
    (σ.posSemidef_toMatrix b) (ρ.trace_toMatrix b) (σ.trace_toMatrix b)
  rwa [he, he, ht, Fintype.card_fin, ← qaryEntropy_eq_mul_log_add_binEntropy] at h

/-- The dimension alone bounds the absolute entropy difference. -/
theorem abs_sub_vonNeumannEntropy_le_log_finrank :
    |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤ log (Module.finrank ℂ H.state) :=
  abs_sub_le_iff.mpr
    ⟨(sub_le_self _ σ.vonNeumannEntropy_nonneg).trans ρ.vonNeumannEntropy_le_log_finrank,
      (sub_le_self _ ρ.vonNeumannEntropy_nonneg).trans σ.vonNeumannEntropy_le_log_finrank⟩

/-- An upper bound on trace distance gives a monotone entropy guarantee at any tolerance. -/
theorem abs_sub_vonNeumannEntropy_le_of_traceDistance_le {ε : ℝ}
    (h : ρ.traceDistance σ ≤ ε) :
    |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤
      qaryEntropy (Module.finrank ℂ H.state) (min ε (1 - 1 / Module.finrank ℂ H.state)) := by
  have := ρ.nontrivialState
  have hd : 0 < Module.finrank ℂ H.state := Module.finrank_pos
  rcases le_total (1 - 1 / (Module.finrank ℂ H.state : ℝ)) ε with he | he
  · rw [min_eq_right he, qaryEntropy_one_sub_one_div hd]
    exact ρ.abs_sub_vonNeumannEntropy_le_log_finrank σ
  rw [min_eq_left he]
  have hε := (ρ.traceDistance_nonneg σ).trans h
  by_cases hd1 : Module.finrank ℂ H.state = 1
  · simp [hd1] at he
    simpa [hd1, le_antisymm he hε] using ρ.abs_sub_vonNeumannEntropy_le_log_finrank σ
  exact (ρ.abs_sub_vonNeumannEntropy_le_qaryEntropy σ).trans
    ((qaryEntropy_strictMonoOn (by lia)).monotoneOn
      ⟨ρ.traceDistance_nonneg σ, h.trans he⟩ ⟨hε, he⟩ h)

/-- Nielsen and Chuang, Eq. (11.44), valid here for trace distance up to `1/e`. -/
theorem abs_vonNeumannEntropy_sub_le_fannes (h : ρ.traceDistance σ ≤ exp (-1)) :
    |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤
      2 * ρ.traceDistance σ * log (Module.finrank ℂ H.state) +
        negMulLog (2 * ρ.traceDistance σ) := by
  by_cases hd : 2 ≤ Module.finrank ℂ H.state
  · exact (ρ.abs_sub_vonNeumannEntropy_le_qaryEntropy σ).trans
      (qaryEntropy_le_fannes hd (ρ.traceDistance_nonneg σ) h)
  have := ρ.nontrivialState
  have hd' : 0 < Module.finrank ℂ H.state := Module.finrank_pos
  have he : 2 * ρ.traceDistance σ ≤ 1 := by
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos 1)] at h
    exact (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1] : 2 ≤ exp 1)
      (ρ.traceDistance_nonneg σ)).trans (by rwa [mul_comm])
  refine (ρ.abs_sub_vonNeumannEntropy_le_log_finrank σ).trans ?_
  rw [show Module.finrank ℂ H.state = 1 by lia, Nat.cast_one, log_one, mul_zero, zero_add]
  exact negMulLog_nonneg (mul_nonneg zero_le_two (ρ.traceDistance_nonneg σ)) he

/-- Nielsen and Chuang, Eq. (11.45), with the unconditional constant in nats. -/
theorem abs_vonNeumannEntropy_sub_le_fannes_weak :
    |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤
      2 * ρ.traceDistance σ * log (Module.finrank ℂ H.state) + exp (-1) := by
  by_cases hd : 2 ≤ Module.finrank ℂ H.state
  · exact (ρ.abs_sub_vonNeumannEntropy_le_qaryEntropy σ).trans
      (qaryEntropy_le_fannes_weak hd (ρ.traceDistance_nonneg σ) (ρ.traceDistance_le_one σ))
  have := ρ.nontrivialState
  have hd' : 0 < Module.finrank ℂ H.state := Module.finrank_pos
  refine (ρ.abs_sub_vonNeumannEntropy_le_log_finrank σ).trans ?_
  rw [show Module.finrank ℂ H.state = 1 by lia, Nat.cast_one, log_one, mul_zero, zero_add]
  exact (exp_pos _).le

end

end Qudit.Density
