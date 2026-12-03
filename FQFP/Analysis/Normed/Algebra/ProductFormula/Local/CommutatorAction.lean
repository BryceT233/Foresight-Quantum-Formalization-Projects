/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Local.Interaction
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Local.Action
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The local commutator action inequality

For a matching of supports, imaginary-time conjugation of one local operator
only involves the overlapping terms. For general interactions a greedy matching
applied to a norming functional gives the site-strength factor.
-/

@[expose] public noncomputable section

namespace TrotterError.Interaction

open Finset NormedSpace
attribute [local instance] LieRing.ofAssociativeRing
variable {N : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable [StarRing A] [CStarRing A] [StarModule ℂ A] {D : LocalAlgebras N A}

/-- A matching of unit-norm interactions acts on the entire local span with norm `≤ 6 k`. -/
theorem norm_lie_le_of_disjoint (P : Interaction D)
    (hd : Pairwise fun i j ↦ Disjoint (P.support i) (P.support j))
    (hn : ∀ i, ‖P.term i‖ ≤ 1) {k : ℕ} (hk : 0 < k) {X : A} (hX : X ∈ D.localSpace k) :
    ‖⁅P.total, X⁆‖ ≤ 6 * k * ‖X‖ := by
  classical
  apply norm_lie_le_of_local_parts P.star_total hX (Nat.cast_pos.mpr hk)
  rintro Y ⟨s, hs, hY⟩
  let hit (i : P.Label) := ¬ Disjoint s (P.support i)
  let Q := ∑ i ∈ univ.filter hit, P.term i
  let R := ∑ i ∈ univ.filter (fun i ↦ ¬ hit i), P.term i
  have he : P.total - Q = R := sub_eq_iff_eq_add.mpr
    ((sum_filter_add_sum_filter_not univ hit P.term).symm.trans (add_comm ..))
  refine ⟨Q, ?_, ?_, ?_⟩
  · rw [he]
    apply Commute.sum_left
    intro i hi
    apply Commute.sum_right
    intro j hj
    have hij : i ≠ j := fun e ↦ (mem_filter.mp hj).2 (e ▸ (mem_filter.mp hi).2)
    exact D.commute (hd hij) (P.supported i) (P.supported j)
  · rw [he]
    apply Commute.sum_left
    intro i hi
    exact D.commute (not_not.mp (mem_filter.mp hi).2).symm (P.supported i) hY
  · apply (norm_sum_le ..).trans
    have ho := P.overlap_le s (P.strength_le_one hd hn)
    simpa [sum_filter, hit] using ho.trans (by exact_mod_cast (show s.card * 1 ≤ k by lia))

private theorem exists_matching_of_weights {ι : Type*} (s : Finset ι) (support : ι → Finset (Fin N))
    (w c : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i) (B : ℝ)
    (hne : ∀ i ∈ s, (support i).Nonempty)
    (hB : ∀ i ∈ s, ∑ j ∈ s, (if Disjoint (support i) (support j) then 0 else w j) ≤ B) :
    ∃ T ⊆ s, (T : Set ι).Pairwise (fun i j ↦ Disjoint (support i) (support j)) ∧
      ∑ i ∈ s, w i * c i ≤ B * ∑ i ∈ T, c i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨i, hi, hmax⟩ := s.exists_max_image c hs
    let T := s.filter fun j ↦ Disjoint (support i) (support j)
    have hsub : T ⊆ s := filter_subset ..
    have hiT : i ∉ T := by simpa [T, hi] using (hne i hi).ne_empty
    have hlt : T ⊂ s := lt_of_le_of_ne hsub (fun e ↦ hiT (e ▸ hi))
    obtain ⟨U, hU, hdis, hsum⟩ := ih T hlt (fun j hj ↦ hne j (hsub hj)) (fun j hj ↦
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by split <;> simp [hw])).trans
        (hB j (hsub hj)))
    refine ⟨insert i U, insert_subset hi (hU.trans hsub), ?_, ?_⟩
    · rw [coe_insert, Set.pairwise_insert]
      exact ⟨hdis, fun j hj _ ↦ ⟨(mem_filter.mp (hU hj)).2, (mem_filter.mp (hU hj)).2.symm⟩⟩
    · let hit := s.filter fun j ↦ ¬ Disjoint (support i) (support j)
      have hh : ∑ j ∈ hit, w j * c j ≤ B * c i := by
        calc
          _ ≤ ∑ j ∈ hit, w j * c i := sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hmax _ (mem_filter.mp hj).1) (hw j)
          _ = (∑ j ∈ hit, w j) * c i := (sum_mul ..).symm
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (hc i)
            simpa [hit, sum_filter] using hB i hi
      have hpart := sum_filter_add_sum_filter_not s (fun j ↦ Disjoint (support i) (support j))
        (fun j ↦ w j * c j)
      rw [← hpart, sum_insert (fun h ↦ hiT (hU h)), mul_add, add_comm (B * c i)]
      exact add_le_add hsum hh

/-- Local commutator action for an arbitrary Hermitian interaction and any complex local
operator. The right side contains the norm of the whole operator. -/
theorem norm_lie_le (P : Interaction D) {k l : ℕ} {g : ℝ} (hP : P.Bounded k g)
    (hg : 0 ≤ g) {X : A} (hX : X ∈ D.localSpace l) :
    ‖⁅P.total, X⁆‖ ≤ 6 * g * k * l * ‖X‖ := by
  classical
  have hempty {Y : A} (hY : Y ∈ D.onSites ∅) {Z : A} {r : ℕ} (hZ : Z ∈ D.localSpace r) :
      Commute Y Z := by
    induction hZ using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s, _, hs⟩ := hz
      exact D.commute (by simp) hY hs
    | zero => exact Commute.zero_right _
    | add _ _ _ _ hx hy => exact hx.add_right hy
    | smul a _ _ hx => exact hx.smul_right a
  by_cases hl : l = 0
  · subst l
    have hz : X ∈ D.onSites ∅ := by
      induction hX using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨s, hs, hx⟩ := hx
        simpa [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)] using hx
      | zero => exact Subalgebra.zero_mem _
      | add _ _ _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | smul a _ _ hx => exact Subalgebra.smul_mem _ hx a
    simp [Ring.lie_def, (hempty hz (P.total_mem hP.1)).symm.eq]
  obtain ⟨φ, hφ, hnorm⟩ := exists_dual_vector'' ℂ (⁅P.total, X⁆)
  let w (i : P.Label) := ‖P.term i‖
  let V (i : P.Label) := ((w i : ℂ)⁻¹) • P.term i
  let score (i : P.Label) := (φ ⁅V i, X⁆).re
  let c (i : P.Label) := max 0 (score i)
  let Y (i : P.Label) := if 0 ≤ score i then V i else 0
  have hV i : ‖V i‖ ≤ 1 := by
    simp only [V, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ w i from norm_nonneg _)]
    by_cases hz : w i = 0
    · simp [hz]
    · exact (inv_mul_cancel₀ hz).le
  have hc i : (φ ⁅Y i, X⁆).re = c i := by
    dsimp only [Y, c]
    split <;> rename_i hh
    · exact (max_eq_right hh).symm
    · simp [max_eq_left (le_of_not_ge hh)]
  have he i : (φ ⁅P.term i, X⁆).re ≤ w i * c i := by
    have hv : (w i : ℂ) • V i = P.term i := by
      by_cases hz : w i = 0
      · simp [hz, norm_eq_zero.mp (show ‖P.term i‖ = 0 from hz)]
      · simp [V, smul_smul, hz]
    conv_lhs => rw [← hv, smul_lie, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (norm_nonneg _)
  let active := univ.filter (fun i ↦ (P.support i).Nonempty)
  obtain ⟨T, _, hdis, hsum⟩ := exists_matching_of_weights active P.support w c
    (fun _ ↦ norm_nonneg _) (fun _ ↦ le_max_left ..) ((k : ℝ) * g)
    (fun _ hi ↦ (mem_filter.mp hi).2) (fun i _ ↦ by
      apply (sum_le_sum_of_subset_of_nonneg (subset_univ active) (fun _ _ _ ↦ by
        split <;> simp [w])).trans
      exact (P.overlap_le (P.support i) hP.2).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hP.1 i) hg))
  let Q : Interaction D :=
    { Label := ↥T
      support := fun i ↦ P.support i
      term := fun i ↦ Y i
      supported := fun i ↦ by
        dsimp only [Y]; split
        · exact Subalgebra.smul_mem _ (P.supported i) _
        · exact Subalgebra.zero_mem _
      hermitian := fun i ↦ by dsimp only [Y]; split <;> simp [V, star_smul, P.hermitian] }
  have hQ := Q.norm_lie_le_of_disjoint (fun i j hij ↦ hdis i.property j.property
    (fun e ↦ hij (Subtype.ext e))) (fun i ↦ by
      change ‖Y _‖ ≤ 1
      dsimp only [Y]; split
      · exact hV _
      · simp) (Nat.pos_of_ne_zero hl) hX
  have hscore : ∑ i ∈ T, c i ≤ 6 * l * ‖X‖ := by
    have hh : (φ ⁅Q.total, X⁆).re = ∑ i ∈ T, c i := by
      simp only [total, Q, sum_lie, map_sum, Complex.re_sum, hc, Finset.sum_coe_sort]
    rw [← hh]
    exact (Complex.re_le_norm _).trans ((φ.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hφ).trans hQ))
  have hfull : ‖⁅P.total, X⁆‖ = ∑ i ∈ active, (φ ⁅P.term i, X⁆).re := by
    have hh : (φ ⁅P.total, X⁆).re = ‖⁅P.total, X⁆‖ := congrArg Complex.re hnorm
    rw [← hh, total, sum_lie, map_sum, Complex.re_sum]
    apply (sum_subset (subset_univ active) _).symm
    intro i _ hi
    have hs : P.support i = ∅ := by simpa [active] using hi
    have hc' := hempty (hs ▸ P.supported i) hX
    simp [Ring.lie_def, hc'.eq]
  rw [hfull]
  exact ((sum_le_sum (fun i _ ↦ he i)).trans hsum).trans
    ((mul_le_mul_of_nonneg_left hscore (by positivity)).trans_eq (by ring))

end TrotterError.Interaction
