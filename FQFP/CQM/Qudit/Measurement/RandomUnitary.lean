/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/SignVectorCharacter.lean: sum_sgnBool_mul_sgnBool.
AxQM/Postulates/API/ProjectorPinching.lean: signEvolution and pinchingRandomUnitaryChannel_apply.
AxQM/NC/Ch11/Exercise11_20.lean: Measurement.IsProjective.unreadState_isRandomUnitary.
We average conjugations on all operators, using false for +1 as in syndrome readout.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.MixedUnitary
public import FQFP.CQM.Qudit.Channel.Pinching
public import FQFP.CQM.Qudit.Measurement.Luders

/-! # Unread projective measurements as random unitary channels

Nielsen and Chuang, Exercise 11.20. Averaging the independent signs on the blocks
kills off-diagonal terms and preserves coherences within a block.
-/

public noncomputable section

open CategoryTheory Convexity

namespace Qudit

variable {H : Qudit} {ι : Type*} [Fintype ι]

namespace POVM

private def phase (b : Bool) : ℂ := if b then -1 else 1

private lemma phase_sq (b : Bool) : phase b * phase b = 1 := by cases b <;> simp [phase]

private lemma sum_phase_mul [DecidableEq ι] (i j : ι) :
    ∑ ε : ι → Bool, phase (ε i) * phase (ε j) =
      if i = j then (Fintype.card (ι → Bool) : ℂ) else 0 := by
  by_cases h : i = j
  · subst j
    simp [phase_sq]
  rw [ite_eq_right h]
  apply Finset.sum_ninvolution (fun ε => Function.update ε i (!(ε i)))
  · intro ε
    rw [Function.update_self, Function.update_of_ne (Ne.symm h)]
    cases ε i <;> cases ε j <;> simp [phase]
  · intro ε _ he
    simpa using congrFun he i
  · exact fun _ => Finset.mem_univ _
  · intro ε
    simp

variable (P : OrthogonalResolution H ι)

private def signedSum (ε : ι → Bool) : Operator H :=
  ∑ i, phase (ε i) • (P.proj i).hom

private lemma signedSum_star (ε : ι → Bool) : star (signedSum P ε) = signedSum P ε := by
  rw [signedSum, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : IsSelfAdjoint (P.proj i).hom :=
    ((isStarProjection_iff_hom _).mp (P.isStarProjection i)).isSelfAdjoint
  cases ε i <;> simp [phase, hp.star_eq]

private lemma signedSum_sq (ε : ι → Bool) : signedSum P ε * signedSum P ε = 1 := by
  classical
  have he (i j : ι) : (P.proj j).hom * (P.proj i).hom =
      if i = j then (P.proj i).hom else 0 := by
    have h := congrArg Hom.hom (P.proj_comp_proj i j)
    split_ifs at h ⊢ <;> exact h
  have hsum : ∑ i, (P.proj i).hom = 1 := (ofOrthogonalResolution P).sum_op
  rw [signedSum, Finset.mul_sum, ← hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_mul, smul_mul_assoc, mul_smul_comm, he, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul, phase_sq, one_smul]

/-- Independently change the sign on each measurement block. -/
def signUnitary (ε : ι → Bool) : unitary (Operator H) :=
  ⟨signedSum P ε, by
    rw [Unitary.mem_iff, signedSum_star, signedSum_sq]
    exact ⟨rfl, rfl⟩⟩

/-- The block signs are +1 for false and −1 for true. -/
theorem signUnitary_val (ε : ι → Bool) :
    (signUnitary P ε).val = ∑ i, (if ε i then -1 else 1 : ℂ) • (P.proj i).hom := by
  simp only [signUnitary, signedSum, phase]

private lemma sum_conjugate [DecidableEq ι] (X : Operator H) :
    ∑ ε : ι → Bool, (QuantumChannel.ofUnitary (signUnitary P ε)).toSuperoperator X =
      (Fintype.card (ι → Bool) : ℂ) • ∑ i, (P.proj i).hom * X * (P.proj i).hom := by
  have he (ε : ι → Bool) :
      (QuantumChannel.ofUnitary (signUnitary P ε)).toSuperoperator X =
        ∑ i, ∑ j, (phase (ε i) * phase (ε j)) • ((P.proj j).hom * X * (P.proj i).hom) := by
    change signedSum P ε * X * star (signedSum P ε) = _
    rw [signedSum_star]
    simp only [signedSum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      Finset.smul_sum, smul_smul]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := ι → Bool), ← Finset.sum_smul, sum_phase_mul, ite_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.smul_sum]

/-- The uniform sign mixture realizes the unread Lüders channel on every operator. -/
theorem luders_toChannel_eq_randomUnitary [DecidableEq ι] :
    (ofOrthogonalResolution P).luders.toChannel =
      QuantumChannel.randomUnitaryOfDistribution (.uniform (ι → Bool)) (signUnitary P) := by
  apply QuantumChannel.ext
  rw [QuantumChannel.toSuperoperator_randomUnitaryOfDistribution]
  apply LinearMap.ext
  intro X
  have h : (Fintype.card (ι → Bool) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [luders_toChannel_ofOrthogonalResolution, OrthogonalResolution.diagonalPart, hom_sum,
    LinearMap.sum_apply]
  simp only [StdSimplex.weights_uniform, Complex.ofReal_inv, Complex.ofReal_natCast,
    LinearMap.smul_apply, ← Finset.smul_sum, sum_conjugate, inv_smul_smul₀ h]
  rfl

/-- No ordering or decidable equality on the outcome labels is required. -/
theorem isRandomUnitary_luders_toChannel :
    (ofOrthogonalResolution P).luders.toChannel.IsRandomUnitary := by
  classical
  rw [luders_toChannel_eq_randomUnitary]
  exact QuantumChannel.isRandomUnitary_randomUnitaryOfDistribution _ _

/-- Forgetting the sign choices leaves an output majorized by the input. -/
theorem majorize_luders_toChannel_map (ρ : Density H) :
    ((ofOrthogonalResolution P).luders.toChannel.map ρ).Majorize ρ :=
  (isRandomUnitary_luders_toChannel P).majorize_map ρ

end POVM

/-- Spectral pinching is a mixture of conjugations by block sign changes. -/
theorem Density.isRandomUnitary_pinching (σ : Density H) : σ.pinching.IsRandomUnitary := by
  rw [σ.pinching_eq_luders_toChannel]
  exact POVM.isRandomUnitary_luders_toChannel _

/-- Pinching in the eigenspaces of any reference state mixes the spectrum. -/
theorem Density.majorize_pinching_map (ρ σ : Density H) : (σ.pinching.map ρ).Majorize ρ :=
  σ.isRandomUnitary_pinching.majorize_map ρ

end Qudit
