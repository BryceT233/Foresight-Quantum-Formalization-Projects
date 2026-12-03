/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Local.Bracket
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Local.CommutatorAction

/-!
# System-size independent commutator growth

Each successive bracket contributes one phase and at most one more generator
support. Its per-site norm budget grows factorially with the word length.
-/

@[expose] public noncomputable section

namespace TrotterError

open Finset
attribute [local instance] LieRing.ofAssociativeRing
variable {N m : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
variable [StarRing A] [StarModule ℂ A] {D : LocalAlgebras N A}

private theorem exists_word_interaction (P : Fin m → Interaction D) {k : ℕ} {g : ℝ} (hg : 0 ≤ g)
    (hp : ∀ i, (P i).Bounded k g) (w : CommutatorWord (Fin m)) :
    ∃ (Q : Interaction D) (u : ℂ), ‖u‖ = 1 ∧ Q.total = u • w.eval (fun i ↦ (P i).total) ∧
      Q.Bounded (w.degree * k) (g * (2 * k * g) ^ w.tail.length * w.degree.factorial) := by
  induction w using CommutatorWord.snoc_induction with
  | single i =>
    exact ⟨P i, 1, norm_one, by simp, by simpa [CommutatorWord.degree] using hp i⟩
  | step w i ih =>
    obtain ⟨Q, u, hu, he, hQ⟩ := ih
    refine ⟨(P i).bracket Q, Complex.I * u, by simp [hu], ?_, ?_⟩
    · rw [Interaction.total_bracket, he, CommutatorWord.eval_snoc, lie_smul, smul_smul]
    · have h := (P i).bounded_bracket Q hg (by positivity) (hp i) hQ
      rw [CommutatorWord.degree_snoc, Nat.add_mul, one_mul, Nat.add_comm (w.degree * k) k,
        Nat.factorial_succ]
      change Interaction.Bounded _ _ (_ * _ ^ (w.tail ++ [i]).length * _)
      rw [List.length_append, List.length_singleton, pow_succ]
      convert h using 1; push_cast; ring

/-- Uniform local bound on the intrinsic growth scale, for arbitrary specified interactions. -/
theorem commutatorGrowth_le_of_local [CompleteSpace A] [CStarRing A]
    (P : Fin m → Interaction D) {k : ℕ} {g : ℝ} (hg : 0 ≤ g) (hp : ∀ i, (P i).Bounded k g) :
    commutatorGrowth (fun i ↦ (P i).total) ≤ 3 * (k : ℝ) ^ 2 * g := by
  let H (i : Fin m) := (P i).total
  have hw (w : CommutatorWord (Fin m)) := exists_word_interaction P hg hp w
  have hspace (n : ℕ) : commutatorFiltration (𝕜 := ℂ) H n ≤ D.localSpace (n * k) := by
    apply Submodule.span_le.mpr
    rintro x (rfl | ⟨w, hn, rfl⟩)
    · exact D.mem_localSpace (s := ∅) (by simp) (Subalgebra.one_mem _)
    · obtain ⟨Q, u, hu, he, hQ⟩ := hw w
      have hm := Q.total_mem (fun j ↦ (hQ.1 j).trans (Nat.mul_le_mul_right k hn))
      rw [he] at hm
      have hu₀ : u ≠ 0 := by intro h; simp [h] at hu
      change w.eval (fun i ↦ (P i).total) ∈ D.localSpace (n * k)
      simpa only [smul_smul, inv_mul_cancel₀ hu₀, one_smul] using
        (D.localSpace (n * k)).smul_mem u⁻¹ hm
  apply IsCommutatorGrowthBound.commutatorGrowth_le
  refine ⟨by positivity, fun w n _ X hX ↦ ?_⟩
  obtain ⟨Q, u, hu, he, hQ⟩ := hw w
  have h := Q.norm_lie_le hQ (by positivity) (hspace n hX)
  rw [he, smul_lie, norm_smul, hu, one_mul] at h
  apply h.trans
  push_cast
  let d := w.tail.length
  change 6 * (g * (2 * k * g) ^ d * w.degree.factorial) * (w.degree * k) * (n * k) * ‖X‖ ≤ _
  by_cases hk : k = 0
  · simp [hk, w.degree_pos.ne']
  have hd : (w.degree : ℝ) ≤ (3 * (k : ℝ)) ^ d := by
    exact_mod_cast (show d + 1 ≤ (3 * k) ^ d from
      (show d + 1 ≤ 2 ^ d from Nat.lt_two_pow_self).trans (by gcongr; lia))
  calc
    _ = (n * (w.degree.factorial : ℝ) * (6 * k ^ 2 * g) * (2 * k * g) ^ d * ‖X‖) *
        w.degree := by ring
    _ ≤ _ * (3 * k) ^ d := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by
      change _ = n * (w.degree.factorial : ℝ) * (2 * (3 * k ^ 2 * g)) ^ (d + 1) * ‖X‖
      rw [pow_succ _ d, show 2 * (3 * (k : ℝ) ^ 2 * g) = (2 * k * g) * (3 * k) by ring,
        mul_pow (2 * (k : ℝ) * g) (3 * k) d]
      ring

end TrotterError
