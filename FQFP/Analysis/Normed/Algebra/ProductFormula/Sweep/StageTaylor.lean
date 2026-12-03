/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Clock.Taylor

/-!
# Taylor expansion of a product of clock characteristics

Composition uses the Cauchy product of the differential operators. The Taylor
coefficients are allowed to be evaluated at the moving terminal clock, so that
the inner remainder is estimated at the clock reached by the outer factor.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP Asymptotics Finset NormedSpace
open scoped Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
attribute [local instance] clockRealAlgebra

/-- Truncated action of an operator series, evaluated at the terminal clock. -/
def clockTaylorValue (P : ℕ → Module.End ℚ (entireClockAlgebra A)) (v : entireClockAlgebra A)
    (n : ℕ) (h z : ℝ) : A := ∑ k ∈ range (n + 1), h ^ k • (P k v).val z

/-- Differential operator of one signed, weighted physical stage. -/
def sweepStageField (p : ℚ × A) := clockField (clockDerivative A) p.1 (sweepClockPotential p.2)

/-- Homogeneous Taylor coefficient of the physical clock stages. -/
def sweepStageCoeff (l : List (ℚ × A)) (k : ℕ) : Module.End ℚ (entireClockAlgebra A) :=
  expListTerm (l.map sweepStageField) k

private theorem taylorValue_cons (p : ℚ × A) (l : List (ℚ × A)) (v : entireClockAlgebra A)
    (n : ℕ) (h z : ℝ) :
    let V k := sweepStageCoeff l k v
    clockTaylorValue (sweepStageCoeff (p :: l)) v n h z =
      ∑ k ∈ range (n + 1), h ^ k • ∑ i ∈ range (n + 1 - k),
        ((i.factorial : ℝ)⁻¹ * h ^ i) • ((sweepStageField p ^ i) (V k)).val z := by
  let V k := sweepStageCoeff l k v
  let f (k i : ℕ) := h ^ k • (((i.factorial : ℝ)⁻¹ * h ^ i) • ((sweepStageField p ^ i) (V k)).val z)
  have he (m : ℕ) : h ^ m • (sweepStageCoeff (p :: l) m v).val z =
      ∑ k ∈ range (m + 1), f k (m - k) := by
    rw [sweepStageCoeff, List.map_cons, expListTerm, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum (t : Finset ℕ) (g : ℕ → entireClockAlgebra A) :
        (∑ i ∈ t, g i).val = ∑ i ∈ t, (g i).val := map_sum (entireClockAlgebra A).val g t
    simp only [LinearMap.sum_apply, hsum, Finset.sum_apply, Finset.smul_sum]
    apply sum_congr rfl
    intro k hk
    have hh : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    change h ^ m • (((m - k).factorial : ℚ)⁻¹ • ((sweepStageField p ^ (m - k)) (V k)).val z) = _
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    simp only [f, smul_smul, Rat.cast_inv, Rat.cast_natCast]
    congr 1
    rw [show h ^ m = h ^ k * h ^ (m - k) by rw [← pow_add, Nat.add_sub_of_le hh]]
    ring
  change (∑ m ∈ range (n + 1), _) = _
  rw [sum_congr rfl (fun m _ ↦ he m), sum_range_diag_flip]
  simp [f, V, Finset.smul_sum]

/-- At every finite order the physical product is represented by the exponential
list of clock fields up to an error of the next order, at any affine terminal clock. -/
theorem sweepStageProduct_sub_taylor_isBigO (l : List (ℚ × A)) (hl : ∀ p ∈ l, p.1 ≠ 0)
    (v : entireClockAlgebra A) (s c : ℝ) (n : ℕ) :
    (fun h : ℝ ↦ sweepStageProduct l h (fun u : ℝ ↦ v.val u) (s + c * h) -
      clockTaylorValue (sweepStageCoeff l) v n h (s + c * h)) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ (n + 1)) := by
  induction l generalizing c n with
  | nil =>
    simpa [sweepStageProduct, clockTaylorValue, sweepStageCoeff, expListTerm, ite_apply, apply_ite,
      Finset.sum_ite_eq', smul_ite] using
      (isBigO_zero (fun h : ℝ ↦ h ^ (n + 1)) (𝓝 0) : (0 : ℝ → A) =O[𝓝 0] _)
  | cons p l ih =>
    let z (h : ℝ) := s + c * h
    let u (h : ℝ) := s + (c + (p.1 : ℝ)) * h
    let E (h : ℝ) := exp (((sweepTime (u h) - sweepTime (z h)) / p.1) • p.2)
    let V k := sweepStageCoeff l k v
    let G (j : ℕ) (h : ℝ) := sweepStageAction p h (fun t : ℝ ↦ (V j).val t) (z h)
    let J (j : ℕ) (h : ℝ) := ∑ i ∈ range (n + 1 - j), ((i.factorial : ℝ)⁻¹ * h ^ i) •
      ((sweepStageField p ^ i) (V j)).val (z h)
    have hp := hl p List.mem_cons_self
    have hu (h : ℝ) : z h + (p.1 : ℝ) * h = u h := by dsimp [z, u]; ring
    have he (h : ℝ) (w : ℝ → A) : sweepStageAction p h w (z h) = E h * w (u h) := by
      simp [sweepStageAction, hp, hu, E]
    have hE : Continuous E := by unfold E u z sweepTime; fun_prop
    have hold := ih (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) (c + p.1) n
    have h₁ : (fun h : ℝ ↦ E h * (sweepStageProduct l h (fun t : ℝ ↦ v.val t) (u h) -
        clockTaylorValue (sweepStageCoeff l) v n h (u h))) =O[𝓝 0]
          (fun h : ℝ ↦ h ^ (n + 1)) := by
      simpa only [one_mul] using (hE.continuousAt.isBigO_one (F := ℝ)).mul hold
    have hj (j : ℕ) (hj : j ∈ range (n + 1)) :
        (fun h : ℝ ↦ h ^ j • (G j h - J j h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ (n + 1)) := by
      have hj' := mem_range.mp hj
      have h := sweepStageAction_sub_taylor_isBigO p.1 hp p.2 (V j) s c (n - j)
      have hs := (isBigO_refl (fun h : ℝ ↦ h ^ j) (𝓝 0)).smul h
      simpa only [G, J, z, sweepStageField, show n - j + 1 = n + 1 - j by lia,
        smul_eq_mul, ← pow_add, show j + (n + 1 - j) = n + 1 by lia] using hs
    have h₂ := IsBigO.fun_sum hj
    refine (h₁.add h₂).congr_left (fun h ↦ ?_)
    change _ = sweepStageAction p h _ (z h) - _
    rw [he, taylorValue_cons]
    simp only [G, J, he, z, clockTaylorValue, mul_sub, mul_sum, mul_smul_comm, smul_sub,
      sum_sub_distrib, V, sweepStageProduct]
    abel

/-- Taylor expansion of an actual physical Strang step applied to the constant state.
Its coefficients are evaluated at the moving terminal time `s + h`. -/
theorem suzuki2_sweep_sub_taylor_isBigO {m : ℕ} (H : Fin m → A) (s : ℝ) (n : ℕ) :
    (fun h : ℝ ↦ suzuki2 H (sweepTime (s + h) - sweepTime s) -
      clockTaylorValue (sweepStageCoeff (strangClockStages (-1) (List.ofFn H))) 1 n h (s + h))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (n + 1)) := by
  have hb (p : ℚ × A) (hp : p ∈ strangClockStages (-1) (List.ofFn H)) : p.1 ≠ 0 := by
    have := abs_speed_strangClockStages (-1) (List.ofFn H) hp
    intro he
    norm_num [he] at this
  simpa only [one_mul, sweepStageProduct_eq_suzuki2, OneMemClass.coe_one, Pi.one_apply, mul_one]
    using sweepStageProduct_sub_taylor_isBigO _ hb 1 s 1 n

end TrotterError
