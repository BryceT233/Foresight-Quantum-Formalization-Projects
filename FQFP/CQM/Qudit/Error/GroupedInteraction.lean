/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Local.Grouping
public import FQFP.CQM.Qudit.Error.EnergyLeakage

/-!
# Grouped and atomic commutator words

The sum of the incident strengths is computed on all labelled atoms. Each
tuple of atoms determines exactly one tuple of groups.
-/

@[expose] public noncomputable section

open Finset Qudit
attribute [local instance] LieRing.ofAssociativeRing
namespace TrotterError.Interaction

variable {S : Qudit} {N Γ : ℕ} {D : LocalAlgebras N (Operator S)}

/-- Schrödinger generators of the groups. -/
def groupGenerator (K : Fin Γ → Interaction D) (j : Fin Γ) : Operator S := -Complex.I • (K j).total

theorem star_groupGenerator (K : Fin Γ → Interaction D) (j : Fin Γ) :
    star (groupGenerator K j) = -groupGenerator K j := by
  simp [groupGenerator, star_smul, star_total]

theorem sum_groupGenerator (K : Fin Γ → Interaction D) :
    ∑ j, groupGenerator K j = -Complex.I • (pooled K).total := by rw [pooled_total, smul_sum]; rfl

theorem isSymmetric_total (K : Interaction D) : K.total.IsSymmetric :=
  (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr K.star_total

private lemma nestedComm_smul {q : ℕ} (a : ℂ) (X : Fin (q + 1) → Operator S) :
    nestedComm (fun j ↦ a • X j) = a ^ (q + 1) • nestedComm X := by
  induction q with
  | zero => simp [nestedComm]
  | succ q ih =>
    rw [nestedComm, ih (fun i ↦ X i.castSucc), nestedComm, smul_lie, lie_smul, smul_smul,
      pow_succ' a (q + 1)]

private def atomTupleEquiv (K : Fin Γ → Interaction D) (n : ℕ) :
    (Σ w : Fin n → Fin Γ, ∀ i, (K (w i)).Label) ≃ (Fin n → (pooled K).Label) where
  toFun x i := ⟨x.1 i, x.2 i⟩
  invFun x := ⟨fun i ↦ (x i).1, fun i ↦ (x i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Summing a linear observation of grouped words costs at most the norm sum
of the same observation on the atomic brackets of the pooled Hamiltonian. -/
theorem sum_norm_map_groupGenerator_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (K : Fin Γ → Interaction D) (f : Operator S →ₗ[ℂ] V) (q : ℕ) :
    ∑ w : Fin (q + 1) → Fin Γ, ‖f (nestedComm (groupGenerator K ∘ w))‖ ≤
      ∑ a, ‖f ((nestedBracket (fun _ : Fin (q + 1) ↦ pooled K)).term a)‖ := by
  let L (w : Fin (q + 1) → Fin Γ) := nestedBracket (K ∘ w)
  have he (w : Fin (q + 1) → Fin Γ) :
      ‖f (nestedComm (groupGenerator K ∘ w))‖ = ‖f (L w).total‖ := by
    change ‖f (nestedComm (fun i ↦ -Complex.I • (K (w i)).total))‖ = _
    dsimp only [L]
    rw [nestedComm_smul, total_nestedBracket]
    simp [map_smul, norm_smul]
  calc
    _ ≤ ∑ w : Fin (q + 1) → Fin Γ, ∑ a, ‖f ((L w).term a)‖ := by
      apply sum_le_sum
      intro w _
      rw [he, total, map_sum]
      exact norm_sum_le ..
    _ = ∑ w : Fin (q + 1) → Fin Γ, ∑ a : ∀ i, (K (w i)).Label,
        ‖f (nestedComm (fun i ↦ (K (w i)).term (a i)))‖ := by
      apply sum_congr rfl
      intro w _
      rw [← (nestedLabelEquiv (K ∘ w)).sum_comp (fun a ↦ ‖f ((L w).term a)‖)]
      simp [L, nestedBracket_term, map_smul, norm_smul, Function.comp_def]
    _ = _ := by
      rw [← (nestedLabelEquiv (fun _ : Fin (q + 1) ↦ pooled K)).sum_comp
        (fun a ↦ ‖f ((nestedBracket (fun _ : Fin (q + 1) ↦ pooled K)).term a)‖)]
      simp only [nestedBracket_term, map_smul, norm_smul, norm_pow, Complex.norm_I,
        one_pow, one_mul]
      rw [← (atomTupleEquiv K (q + 1)).sum_comp, Fintype.sum_sigma]
      rfl

end TrotterError.Interaction
