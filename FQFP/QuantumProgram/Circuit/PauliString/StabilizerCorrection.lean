/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/StabilizerCodeProjector.lean: toMat_mul_codeProjector becomes
signedCheck_mul_projector. AxQM/Concrete/StabilizerErrorCorrection.lean:
codeProjector_conj_toMat_eq_zero, codeProjector_satisfiesKL and
codeProjector_isCorrectableErrorSet become sandwich_eq_zero_of_syndrome_ne_zero,
knillLaflamme_iff_syndrome and exists_recovery_of_syndrome.
We use signed sectors and binary cosets, and prove necessity even for redundant checks.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.PauliString.StabilizerGenerators
public import FQFP.CQM.Qudit.ErrorCorrection.Channel
import FQFP.CQM.Qudit.ErrorCorrection.Projector

/-!
# Stabilizer correction in binary coordinates

Nielsen and Chuang, Theorem 10.8. Errors with different syndromes have orthogonal
images. Errors with equal syndrome may differ by a stabilizer and a global phase.
A commuting word outside the row span acts nontrivially on every nonempty sector.
-/

public section

open CategoryTheory DaggerCategory Qudit Qudit.PauliString

namespace QuantumProgram.PauliString

variable {m n : ℕ} {ι : Type*} {L : Qudit}
variable (g : Fin m → Fin n → Fin 4) (b : Fin m → Bool)
  (hc : ∀ i j, Commute (toOperator (g i)) (toOperator (g j)))

include hc

/-- Each signed generator fixes every vector in its sector. -/
theorem signedCheck_mul_projector (i : Fin m) :
    signedCheck (g i) (b i) * syndromeProjector g b = syndromeProjector g b := by
  have he := Observable.mul_jointProjector (fun j => observable (g j)) b
    (fun j => observable_mul_self (g j)) (by simpa only [observable_val] using hc) i
  simp only [observable_val] at he
  rw [signedCheck, smul_mul_assoc, syndromeProjector, he, smul_smul]
  split <;> simp

private lemma projection : IsStarProjection (syndromeProjector g b) :=
  Observable.isStarProjection_jointProjector _ _ (fun i => observable_mul_self (g i))
    (by simpa only [observable_val] using hc)

/-- A detected Pauli error takes the input out of the selected sector. -/
theorem sandwich_eq_zero_of_syndrome_ne_zero (p : Fin n → Fin 4) (hs : syndrome g p ≠ 0) :
    syndromeProjector g b * toOperator p * syndromeProjector g b = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
  have he := exchange p (g i)
  rw [checkSign, ite_eq_right (show checkSymplectic (checkRow p) (checkRow (g i)) ≠ 0 from hi),
    neg_one_smul] at he
  let C := signedCheck (g i) (b i)
  let P := syndromeProjector g b
  have hcp : C * P = P := signedCheck_mul_projector g b hc i
  have hpc : P * C = P := by
    have h := (Observable.commute_jointProjector (fun j => observable (g j)) b
      (X := toOperator (g i)) (by simpa only [observable_val] using hc i)).smul_left
      (if b i then -1 else 1 : ℂ)
    exact h.symm.eq.trans hcp
  have ha : toOperator p * C = -(C * toOperator p) := by
    unfold C
    rw [signedCheck, mul_smul_comm, smul_mul_assoc, he, smul_neg]
  have h : P * toOperator p * P = -(P * toOperator p * P) := by
    calc
      _ = P * (toOperator p * C) * P := by simp only [mul_assoc, hcp]
      _ = _ := by rw [ha, mul_neg, neg_mul, ← mul_assoc, hpc]
  exact (smul_eq_zero.mp (show (2 : ℂ) • (P * toOperator p * P) = 0 by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact h)).resolve_left two_ne_zero

/-- Every product of signed checks fixes the corresponding sector. -/
theorem mul_projector_of_mem_closure {A : Operator (RegisterSpace n)}
    (ha : A ∈ Submonoid.closure (Set.range fun j => signedCheck (g j) (b j))) :
    A * syndromeProjector g b = syndromeProjector g b := by
  induction ha using Submonoid.closure_induction with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx
    exact signedCheck_mul_projector g b hc i
  | one => exact one_mul _
  | mul _ _ _ _ h₁ h₂ => rw [mul_assoc, h₂, h₁]

/-- A consistent signed stabilizer has nonzero trace even with redundant checks.
Each additional row either preserves the sector or halves its dimension. -/
theorem trace_syndromeProjector_ne_zero
    (hn : -1 ∉ Submonoid.closure (Set.range fun i => signedCheck (g i) (b i))) :
    (syndromeProjector g b).trace ≠ 0 := by
  induction m with
  | zero =>
    have h := trace_syndromeProjector_mul_pow g b linearIndependent_empty_type
    rw [pow_zero, mul_one] at h
    rw [h]; exact pow_ne_zero _ two_ne_zero
  | succ m ih =>
    let S := Submonoid.closure (Set.range fun i => signedCheck (g i) (b i))
    have ht : Set.range (fun j => signedCheck (Fin.tail g j) (Fin.tail b j)) ⊆ S := by
      rintro _ ⟨j, rfl⟩
      exact Submonoid.subset_closure ⟨j.succ, rfl⟩
    have hc' : ∀ i j, Commute (toOperator (Fin.tail g i)) (toOperator (Fin.tail g j)) :=
      fun i j => hc i.succ j.succ
    have h := ih (Fin.tail g) (Fin.tail b) hc' (fun he => hn (Submonoid.closure_le.mpr ht he))
    rw [syndromeProjector_succ]
    by_cases hrow : checkRow (g 0) ∈ Submodule.span (ZMod 2)
        (Set.range fun j => checkRow (Fin.tail g j))
    · rw [← Set.image_univ] at ht hrow
      have hm := signedCheck_mem_closure_of_mem_span hn (Fin.tail g) (Fin.tail b) _ ht
        (a := b 0) (Submonoid.subset_closure ⟨0, rfl⟩) hrow
      rw [Set.image_univ] at hm
      have hf := mul_projector_of_mem_closure (Fin.tail g) (Fin.tail b) hc' hm
      have hcomm := Observable.commute_jointProjector (fun j => observable (Fin.tail g j))
        (Fin.tail b) (X := toOperator (g 0)) (fun j => by
          rw [observable_val]; exact hc 0 j.succ)
      rw [signedCheck, smul_mul_assoc, hcomm.eq] at hf
      rw [hf, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
      exact h
    · have hz := trace_syndromeProjector_mul_of_notMem (Fin.tail g) (Fin.tail b) (g 0) hrow
      simp only [Operator.trace, map_smul, map_add] at hz h ⊢
      rw [hz, smul_zero, add_zero, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero two_ne_zero) h

/-- The selected sector is nonempty exactly when the signed checks are consistent. -/
theorem syndromeProjector_ne_zero_iff :
    syndromeProjector g b ≠ 0 ↔
      -1 ∉ Submonoid.closure (Set.range fun i => signedCheck (g i) (b i)) := by
  constructor
  · intro hp hm
    have h := mul_projector_of_mem_closure g b hc hm
    rw [neg_one_mul, neg_eq_iff_add_eq_zero, ← two_smul ℂ] at h
    exact hp ((smul_eq_zero.mp h).resolve_left two_ne_zero)
  · intro hn he
    exact trace_syndromeProjector_ne_zero g b hc hn (by rw [he, Operator.trace, map_zero])

/-- Independent commuting rows admit any choice of signs. -/
theorem neg_one_notMem_of_linearIndependent
    (hi : LinearIndependent (ZMod 2) fun i => checkRow (g i)) :
    -1 ∉ Submonoid.closure (Set.range fun i => signedCheck (g i) (b i)) := by
  apply (syndromeProjector_ne_zero_iff g b hc).mp
  intro hz
  have ht := trace_syndromeProjector_mul_pow g b hi
  rw [hz, Operator.trace, map_zero, zero_mul] at ht
  exact pow_ne_zero n (two_ne_zero : (2 : ℂ) ≠ 0) ht.symm

/-- Canonical encoding of the joint eigenspace by subspace inclusion. -/
noncomputable abbrev syndromeEncoding :
    Qudit.of (LinearMap.range (syndromeProjector g b)) ⟶ RegisterSpace n :=
  ofLinearIsometry (LinearMap.range (syndromeProjector g b)).subtypeₗᵢ

/-- The canonical encoding has precisely the desired code projector. -/
theorem syndromeEncoding_comp_adjoint :
    (syndromeEncoding g b).hom ∘ₗ (syndromeEncoding g b).hom.adjoint =
      syndromeProjector g b := by
  let P := syndromeProjector g b
  let J := syndromeEncoding g b
  have hp := projection g b hc
  have h : P ∘ₗ J.hom = J.hom := by
    ext x
    exact (LinearMap.IsIdempotentElem.isProj_range P hp.isIdempotentElem).map_id _ x.property
  have ha := congrArg LinearMap.adjoint h
  rw [LinearMap.adjoint_comp, show P.adjoint = P from hp.isSelfAdjoint] at ha
  have hj : J.hom ∘ₗ P.rangeRestrict = P := rfl
  change J.hom ∘ₗ J.hom.adjoint = P
  rw [← ha, ← hj, ← LinearMap.comp_assoc P.rangeRestrict J.hom,
    hom_adjoint_comp_of_isIsometry J, LinearMap.id_comp]

/-- Products of stabilizers, including degenerate errors, act by a scalar phase. -/
theorem mul_projector_of_mem_span (p : Fin n → Fin 4)
    (hp : checkRow p ∈ Submodule.span (ZMod 2) (Set.range fun i => checkRow (g i))) :
    ∃ c : ℂ, c ^ 4 = 1 ∧ toOperator p * syndromeProjector g b = c • syndromeProjector g b := by
  rw [← Set.image_univ] at hp
  obtain ⟨c, hc4, hm⟩ := exists_product_of_mem_span g b Set.univ hp
  rw [Set.image_univ] at hm
  have he := mul_projector_of_mem_closure g b hc hm
  rw [smul_mul_assoc] at he
  refine ⟨c⁻¹, by rw [inv_pow, hc4, inv_one], ?_⟩
  have hne : c ≠ 0 := fun h => by simp [h] at hc4
  exact (eq_inv_smul_iff₀ hne).mpr he

/-- A Pauli compresses to a scalar precisely when detected or in the stabilizer
up to phase. Excluding minus identity guarantees a nonempty sector. -/
theorem sandwich_scalar_iff
    (hn : -1 ∉ Submonoid.closure (Set.range fun i => signedCheck (g i) (b i))) (p : Fin n → Fin 4) :
    (∃ c : ℂ, syndromeProjector g b * toOperator p * syndromeProjector g b =
      c • syndromeProjector g b) ↔
      (syndrome g p = 0 →
        checkRow p ∈ Submodule.span (ZMod 2) (Set.range fun i => checkRow (g i))) := by
  let P := syndromeProjector g b
  have hpp : P * P = P := (projection g b hc).isIdempotentElem
  constructor
  · rintro ⟨c, he⟩ hs
    by_contra hout
    have hcomm : Commute (toOperator p) P := by
      apply Observable.commute_jointProjector
      intro i
      rw [observable_val]
      have hzero : checkSymplectic (checkRow p) (checkRow (g i)) = 0 := congrFun hs i
      exact (exchange p (g i)).trans (by simp [checkSign, hzero])
    change P * toOperator p * P = c • P at he
    rw [mul_assoc, hcomm.eq, ← mul_assoc, hpp] at he
    have ht : P.trace ≠ 0 := trace_syndromeProjector_ne_zero g b hc hn
    have hz : (P * toOperator p).trace = 0 :=
      trace_syndromeProjector_mul_of_notMem g b p hout
    rw [he, Operator.trace, map_smul, smul_eq_mul] at hz
    rw [(mul_eq_zero.mp hz).resolve_right ht, zero_smul] at he
    have hP : P = 0 := by
      simpa only [mul_assoc, toOperator_mul_self, mul_one, zero_mul] using
        congrArg (· * toOperator p) he
    exact ht (by rw [hP, Operator.trace, map_zero])
  · intro h
    by_cases hs : syndrome g p = 0
    · obtain ⟨c, _, he⟩ := mul_projector_of_mem_span g b hc p (h hs)
      refine ⟨c, ?_⟩
      rw [mul_assoc, he, mul_smul_comm, (projection g b hc).isIdempotentElem.eq]
    · exact ⟨0, by rw [sandwich_eq_zero_of_syndrome_ne_zero g b hc p hs, zero_smul]⟩

omit hc in
private lemma syndrome_product_zero_iff (p q : Fin n → Fin 4) :
    syndrome g (mulIndex p q) = 0 ↔ syndrome g p = syndrome g q := by
  have he : -(syndrome g q) = syndrome g q := by
    funext i
    exact (show ∀ x : ZMod 2, -x = x by decide) _
  rw [syndrome_mulIndex, ← eq_neg_iff_add_eq_zero, he]

variable (hn : -1 ∉ Submonoid.closure (Set.range fun i => signedCheck (g i) (b i)))
  (V : L ⟶ RegisterSpace n) [IsIsometry V]
  (hv : V.hom ∘ₗ V.hom.adjoint = syndromeProjector g b)

include hn hv

/-- Nielsen and Chuang, Theorem 10.8, with the converse. Two errors may share a
syndrome exactly when their binary difference belongs to the stabilizer span. -/
theorem knillLaflamme_iff_syndrome (E : ι → Fin n → Fin 4) :
    KnillLaflamme V (fun i => toOperator (E i)) ↔
      ∀ i j, syndrome g (E i) = syndrome g (E j) →
        checkRow (E i) + checkRow (E j) ∈
          Submodule.span (ZMod 2) (Set.range fun k => checkRow (g k)) := by
  unfold KnillLaflamme
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← syndrome_product_zero_iff, ← checkRow_mulIndex, ← sandwich_scalar_iff g b hc hn]
  have h (c : ℂ) :
      (toOperator (E i) ∘ₗ V.hom).adjoint ∘ₗ (toOperator (E j) ∘ₗ V.hom) = c • LinearMap.id ↔
      productPhase (E i) (E j) •
        (syndromeProjector g b * toOperator (mulIndex (E i) (E j)) * syndromeProjector g b) =
        c • syndromeProjector g b := by
    rw [LinearMap.adjoint_comp, adjoint_toOperator, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc V.hom (toOperator (E j)) (toOperator (E i)), compression_eq_iff]
    dsimp only
    rw [hv]
    change syndromeProjector g b * (toOperator (E i) * toOperator (E j) *
      syndromeProjector g b) = _ ↔ _
    rw [toOperator_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    rfl
  constructor
  · rintro ⟨c, he⟩
    exact ⟨_, (eq_inv_smul_iff₀ (productPhase_ne_zero (E i) (E j))).mpr
      ((h c).mp he) |>.trans (smul_smul ..)⟩
  · rintro ⟨c, he⟩
    exact ⟨_, (h _).mpr (by rw [he, smul_smul])⟩

/-- One physical recovery channel works for all trace-preserving Kraus families
in the complex span of the given errors, including coherent superpositions. -/
theorem exists_recovery_of_syndrome (E : ι → Fin n → Fin 4)
    (he : ∀ i j, syndrome g (E i) = syndrome g (E j) →
      checkRow (E i) + checkRow (E j) ∈
        Submodule.span (ZMod 2) (Set.range fun k => checkRow (g k))) :
    ∃ D : QuantumChannel (RegisterSpace n) (RegisterSpace n),
      ∀ {τ : Type*} [Fintype τ] (F : τ → Operator (RegisterSpace n))
        (hf : ∑ j, (F j).adjoint ∘ₗ F j = 1),
        (∀ j, F j ∈ Submodule.span ℂ (Set.range fun i => toOperator (E i))) →
        D.Corrects V (.ofKraus F hf) :=
  ((knillLaflamme_iff_syndrome g b hc hn V hv E).mpr he).exists_correcting_channel_of_mem_span

end QuantumProgram.PauliString
