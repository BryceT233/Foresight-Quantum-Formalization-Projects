/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.RingTheory.PowerSeries.Noncommutative.WordCoefficients
public import Mathlib.Data.Fintype.Perm

/-!
# Uniform relabeling of word coefficients

After permutation averaging, words of a given length with distinct letters
have the same coefficient. On a multiplicity profile with distinct letters,
this coefficient is determined by the image under `forgetOrder`.
-/

@[expose] public noncomputable section

open Finset

namespace FQFP.WordCoefficient

variable {α : Type*}

private lemma relabel_comp (σ τ : Equiv.Perm α) (p : MonoidAlgebra ℝ (FreeMonoid α)) :
    relabel σ (relabel τ p) = relabel (σ * τ : Equiv.Perm α) p := by
  change ((relabel σ).comp (relabel τ)) p = _
  simp only [relabel, ← MonoidAlgebra.mapDomainAlgHom_comp, ← FreeMonoid.map_comp]
  rfl

section Average

variable [Fintype α] [DecidableEq α]

/-- Average the word coefficients over every relabeling permutation. -/
def permutationAverage (p : MonoidAlgebra ℝ (FreeMonoid α)) :
    MonoidAlgebra ℝ (FreeMonoid α) :=
  (Fintype.card (Equiv.Perm α) : ℝ)⁻¹ • ∑ σ : Equiv.Perm α, relabel σ p

/-- Relabeling permutes the terms of a uniform average. -/
lemma relabel_permutationAverage (σ : Equiv.Perm α) (p : MonoidAlgebra ℝ (FreeMonoid α)) :
    relabel σ (permutationAverage p) = permutationAverage p := by
  simp only [permutationAverage, map_smul, map_sum, relabel_comp]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm α => relabel τ p)

/-- A relabeling-invariant image of the coefficients agrees with that of their uniform average. -/
lemma forgetOrder_permutationAverage (p : MonoidAlgebra ℝ (FreeMonoid α))
    (h : ∀ σ : Equiv.Perm α, forgetOrder (relabel σ p) = forgetOrder p) :
    forgetOrder (permutationAverage p) = forgetOrder p := by
  have hc : (Fintype.card (Equiv.Perm α) : ℝ) ≠ 0 := by
    rw [Fintype.card_perm]
    exact_mod_cast (Nat.factorial_ne_zero _)
  simp only [permutationAverage, map_smul, map_sum, h, sum_const, card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Average

/-- Constant-weight exponential coefficients are invariant under relabeling. -/
lemma relabel_uniformTerm [Fintype α] (σ : Equiv.Perm α) (q : ℝ) (s : ℕ) :
    relabel σ (uniformTerm q s) = uniformTerm q s := by
  simp only [uniformTerm, map_smul, map_pow, map_sum, relabel_letter]
  rw [Equiv.sum_comp σ]

private lemma exists_relabel_of_multiplicities_eq {v w : FreeMonoid α}
    (h : multiplicities v = multiplicities w) (hw : w.toList.Nodup) :
    ∃ σ : Equiv.Perm α, FreeMonoid.map σ v = w := by
  have hp : v.toList.Perm w.toList := Multiset.coe_eq_coe.mp h
  have hlen := hp.length_eq
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair v.toList.get
    (w.toList.get ∘ Fin.cast hlen) (hp.nodup_iff.mpr hw).injective_get
    (hw.injective_get.comp (Fin.cast_injective hlen))
  refine ⟨σ, FreeMonoid.ext_iff.mpr ?_⟩
  rw [FreeMonoid.toList_map, ← List.ofFn_get v.toList, List.map_ofFn]
  conv_rhs => rw [← List.ofFn_get w.toList]
  exact (congrArg List.ofFn (funext hσ)).trans (List.ofFn_congr hlen.symm _).symm

private lemma coeff_eq_zero_of_forgetOrder_eq_zero
    (p : MonoidAlgebra ℝ (FreeMonoid α)) (h : forgetOrder p = 0)
    (hinv : ∀ σ : Equiv.Perm α, relabel σ p = p) (w : FreeMonoid α) (hw : w.toList.Nodup) :
    p.coeff w = 0 := by
  classical
  let fiber := p.coeff.support.filter fun v => multiplicities v = multiplicities w
  have hfiber : ∑ v ∈ fiber, p.coeff v = 0 := by
    have hv := congrArg (fun z : MonoidAlgebra ℝ (Multiplicative (Multiset α)) =>
      z.coeff (multiplicities w)) h
    change (p.coeff.mapDomain multiplicities) (multiplicities w) = 0 at hv
    simpa only [Finsupp.mapDomain_apply_eq_sum, fiber] using hv
  by_contra hn
  have hmem : w ∈ fiber := mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hn, rfl⟩
  have hconst : ∀ v ∈ fiber, p.coeff v = p.coeff w := by
    intro v hv
    obtain ⟨σ, hσ⟩ := exists_relabel_of_multiplicities_eq (mem_filter.mp hv).2 hw
    rw [← coeff_relabel σ p v, hinv σ, hσ]
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul] at hfiber
  exact hn ((mul_eq_zero.mp hfiber).resolve_left (by exact_mod_cast card_ne_zero.mpr ⟨w, hmem⟩))

/-- Invariant coefficient sums with the same multiplicities agree on every distinct-letter word. -/
lemma coeff_eq_of_forgetOrder_eq
    (p q : MonoidAlgebra ℝ (FreeMonoid α)) (h : forgetOrder p = forgetOrder q)
    (hp : ∀ σ : Equiv.Perm α, relabel σ p = p) (hq : ∀ σ : Equiv.Perm α, relabel σ q = q)
    (w : FreeMonoid α) (hw : w.toList.Nodup) :
    p.coeff w = q.coeff w := by
  have hzero := coeff_eq_zero_of_forgetOrder_eq_zero (p - q)
    (by rw [map_sub, h, sub_self]) (fun σ => by rw [map_sub, hp, hq]) w hw
  exact sub_eq_zero.mp hzero

/-- Every word in the exponential of a uniform sum has the same factorial coefficient. -/
lemma coeff_uniformTerm [Fintype α] (q : ℝ) (s : ℕ) (w : Fin s → α) :
    (uniformTerm q s).coeff (FreeMonoid.ofList (List.ofFn w)) = q ^ s / s.factorial := by
  classical
  rw [uniformTerm_eq_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [sum_eq_single w]
  · simp
  · intro v _ h
    have hne : FreeMonoid.ofList (List.ofFn v) ≠ FreeMonoid.ofList (List.ofFn w) :=
      fun hv => h (List.ofFn_injective (congrArg FreeMonoid.toList hv))
    simp [hne]
  · simp

end FQFP.WordCoefficient
