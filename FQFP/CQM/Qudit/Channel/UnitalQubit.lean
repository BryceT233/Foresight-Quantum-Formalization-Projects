/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch8/Problem8_3.lean: isRandomUnitary_of_isChannel_isUnital motivates
IsUnital.isRandomUnitary_of_finrank_eq_two. We generalize the statement to any
two-dimensional system and give a different proof using the adjugate on Kraus
operators in place of the Bloch singular value decomposition and unitary rotations.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.MixedUnitary
import FQFP.CQM.Qudit.Channel.KrausComposition
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo

/-!
# Unital channels in dimension two

Nielsen and Chuang, Problem 8.3, p. 396. The reduction map `R(X) = tr(X) I - X`
commutes with a unital trace-preserving map. In dimension two it is the adjugate,
so replacing each Kraus operator `A` by `R(A)†` preserves the channel. The half-sum
and half-difference of the paired operators are scalar multiples of unitaries.
-/

public section

open Convexity

namespace Qudit.QuantumChannel

open Superoperator

variable {H : Qudit} {Φ : QuantumChannel H H}

private lemma normalize_branch (v : UnitState H) (A : Operator H)
    (h : ∃ c : ℂ, star A * A = c • (1 : Operator H)) :
    ∃ U : unitary (Operator H), A = (‖A v.val‖ : ℂ) • U.val := by
  obtain ⟨c, hc⟩ := h
  have he := congrArg (fun B : Operator H => inner ℂ v.val (B v.val)) hc
  change inner ℂ v.val (A.adjoint (A v.val)) = inner ℂ v.val (c • v.val) at he
  rw [LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, inner_smul_right,
    v.inner_self, mul_one] at he
  subst c
  change star A * A = (‖A v.val‖ : ℂ) ^ 2 • (1 : Operator H) at hc
  by_cases hz : (‖A v.val‖ : ℂ) = 0
  · rw [hz, zero_pow (by decide : 2 ≠ 0), zero_smul, star_mul_self_eq_zero] at hc
    exact ⟨1, by rw [hz, zero_smul, hc]⟩
  let B := (‖A v.val‖ : ℂ)⁻¹ • A
  have hb : star B * B = 1 := by
    unfold B
    rw [star_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
      mul_smul_comm, hc, smul_smul, smul_smul, ← mul_inv, ← sq,
      inv_mul_cancel₀ (pow_ne_zero _ hz), one_smul]
  exact ⟨⟨B, hb, mul_eq_one_comm.mp hb⟩, (smul_inv_smul₀ hz A).symm⟩

/-- A Kraus representation whose effects are scalar on the input space gives
a random unitary channel. A zero effect is allowed and contributes zero weight. -/
theorem isRandomUnitary_of_kraus_scalar {ι : Type*} [Fintype ι]
    (hd : Module.finrank ℂ H.state ≠ 0) (E : ι → Operator H)
    (hE : Φ.toSuperoperator = kraus E)
    (h : ∀ i, ∃ c : ℂ, star (E i) * E i = c • (1 : Operator H)) :
    Φ.IsRandomUnitary := by
  let v := UnitState.ofBasis (stdOrthonormalBasis ℂ H.state) ⟨0, Nat.pos_of_ne_zero hd⟩
  choose U hU using fun i => normalize_branch v (E i) (h i)
  let p (i : ι) := ‖E i v.val‖ ^ 2
  have he : Φ.toSuperoperator = ∑ i, (p i : ℂ) • (ofUnitary (U i)).toSuperoperator := by
    rw [hE, kraus]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [hU i, conjugate_smul, Complex.conj_ofReal]
    rw [show (p i : ℂ) = _ from Complex.ofReal_pow _ 2, sq]
    rfl
  have ht := Φ.tracePreserving (Density.pure v).op
  rw [he, LinearMap.sum_apply, Operator.trace, map_sum] at ht
  simp only [LinearMap.smul_apply, map_smul] at ht
  change ∑ i, (p i : ℂ) • ((ofUnitary (U i)).toSuperoperator (Density.pure v).op).trace =
    (Density.pure v).op.trace at ht
  simp only [fun i => (ofUnitary (U i)).tracePreserving (Density.pure v).op,
    (Density.pure v).trace_one,
    smul_eq_mul, mul_one, ← Complex.ofReal_sum] at ht
  let w := StdSimplex.ofWeights p (fun i => sq_nonneg _) (by exact_mod_cast ht)
  have heq : Φ = randomUnitaryOfDistribution w U :=
    QuantumChannel.ext (he.trans (toSuperoperator_randomUnitaryOfDistribution w U).symm)
  rw [heq]
  exact isRandomUnitary_randomUnitaryOfDistribution w U

private noncomputable def reduction : Superoperator H H :=
  (LinearMap.trace ℂ H.state).smulRight (1 : Operator H) - LinearMap.id

private lemma reduction_apply (A : Operator H) :
    reduction A = A.trace • (1 : Operator H) - A := rfl

private lemma reduction_map (h : Φ.IsUnital) (X : Operator H) :
    reduction (Φ.toSuperoperator X) = Φ.toSuperoperator (reduction X) := by
  rw [reduction_apply, reduction_apply, Φ.tracePreserving, map_sub, map_smul, h]

variable (b : OrthonormalBasis (Fin 2) ℂ H.state)

private lemma toMatrix_reduction (A : Operator H) :
    LinearMap.toMatrixOrthonormal b (reduction A) =
      (LinearMap.toMatrixOrthonormal b A).adjugate := by
  rw [Matrix.adjugate_fin_two_eq_trace_smul_one_sub, Operator.trace_toMatrix,
    reduction_apply, map_sub, map_smul, map_one]

include b

private lemma reduction_reduction (A : Operator H) : reduction (reduction A) = A := by
  apply (LinearMap.toMatrixOrthonormal b).injective
  change LinearMap.toMatrixOrthonormal b (reduction (reduction A)) =
    LinearMap.toMatrixOrthonormal b A
  rw [toMatrix_reduction, toMatrix_reduction, Matrix.adjugate_adjugate']
  simp

private lemma reduction_star (A : Operator H) : reduction (star A) = star (reduction A) := by
  apply (LinearMap.toMatrixOrthonormal b).injective
  change LinearMap.toMatrixOrthonormal b (reduction (star A)) =
    LinearMap.toMatrixOrthonormal b (star (reduction A))
  rw [toMatrix_reduction, map_star, map_star, toMatrix_reduction,
    Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.adjugate_conjTranspose]

private lemma reduction_mul (A B : Operator H) :
    reduction (A * B) = reduction B * reduction A := by
  apply (LinearMap.toMatrixOrthonormal b).injective
  change LinearMap.toMatrixOrthonormal b (reduction (A * B)) =
    LinearMap.toMatrixOrthonormal b (reduction B * reduction A)
  rw [toMatrix_reduction, map_mul, map_mul, Matrix.adjugate_mul_distrib,
    toMatrix_reduction, toMatrix_reduction]

private lemma reduction_conjugate (A X : Operator H) :
    reduction (conjugate A (reduction X)) = conjugate (star (reduction A)) X := by
  change reduction (A * reduction X * star A) = star (reduction A) * X * star (star (reduction A))
  rw [reduction_mul b, reduction_mul b, reduction_star b, reduction_reduction b,
    star_star, mul_assoc]

private lemma scalar_of_reduction (B : Operator H)
    (h : reduction B = star B ∨ reduction B = -star B) :
    ∃ c : ℂ, star B * B = c • (1 : Operator H) := by
  let c := (LinearMap.toMatrixOrthonormal b B).det
  have he : reduction B * B = c • (1 : Operator H) := by
    apply (LinearMap.toMatrixOrthonormal b).injective
    change LinearMap.toMatrixOrthonormal b (reduction B * B) =
      LinearMap.toMatrixOrthonormal b (c • (1 : Operator H))
    rw [map_mul, toMatrix_reduction, Matrix.adjugate_mul, map_smul, map_one]
  rcases h with h | h
  · exact ⟨c, h ▸ he⟩
  · rw [h, neg_mul] at he
    exact ⟨-c, by rw [neg_smul, ← he, neg_neg]⟩

omit b in
private lemma conjugate_pair (A B : Operator H) :
    conjugate ((2 : ℂ)⁻¹ • (A + B)) + conjugate ((2 : ℂ)⁻¹ • (A - B)) =
      (2 : ℂ)⁻¹ • (conjugate A + conjugate B) := by
  rw [conjugate_smul, conjugate_smul]
  apply LinearMap.ext
  intro X
  simp only [map_inv₀, map_ofNat, LinearMap.add_apply, LinearMap.smul_apply, conjugate_apply,
    map_add, map_sub, LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add,
    LinearMap.comp_sub]
  module

private lemma kraus_reduction {ι : Type*} [Fintype ι] (h : Φ.IsUnital) (E : ι → Operator H)
    (he : Φ.toSuperoperator = kraus E) :
    kraus (fun i => star (reduction (E i))) = Φ.toSuperoperator := by
  apply LinearMap.ext
  intro X
  calc
    _ = reduction (Φ.toSuperoperator (reduction X)) := by
      rw [he, kraus, kraus, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => (reduction_conjugate b (E i) X).symm
    _ = _ := by rw [reduction_map h, reduction_reduction b]

omit b in
/-- In dimension two every unital channel is a finite mixture of unitary conjugations. -/
theorem IsUnital.isRandomUnitary_of_finrank_eq_two (h : Φ.IsUnital)
    (hd : Module.finrank ℂ H.state = 2) : Φ.IsRandomUnitary := by
  let b := (stdOrthonormalBasis ℂ H.state).reindex (finCongr hd)
  obtain ⟨n, E, he, _⟩ := Φ.exists_kraus
  let F (i : Fin n) := star (reduction (E i))
  let G : Fin n ⊕ Fin n → Operator H := Sum.elim
    (fun i => (2 : ℂ)⁻¹ • (E i + F i)) (fun i => (2 : ℂ)⁻¹ • (E i - F i))
  apply isRandomUnitary_of_kraus_scalar (by lia) G
  · have hf : kraus F = Φ.toSuperoperator := kraus_reduction b h E he
    rw [kraus, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    simp only [G, Sum.elim_inl, Sum.elim_inr, conjugate_pair, ← Finset.smul_sum,
      Finset.sum_add_distrib]
    change Φ.toSuperoperator = (2 : ℂ)⁻¹ • (kraus E + kraus F)
    rw [hf, ← he, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  · rintro (i | i) <;> apply scalar_of_reduction b
    · left
      simp only [G, Sum.elim_inl, F, map_smul, map_add, reduction_star b, reduction_reduction b,
        star_smul, star_add, star_star, star_inv₀, star_ofNat]
      rw [add_comm]
    · right
      simp only [G, Sum.elim_inr, F, map_smul, map_sub, reduction_star b, reduction_reduction b,
        star_smul, star_sub, star_star, star_inv₀, star_ofNat, ← smul_neg, neg_sub]

omit b in
/-- For any two-dimensional system unitality characterizes random unitary channels. -/
theorem isRandomUnitary_iff_isUnital_of_finrank_eq_two (hd : Module.finrank ℂ H.state = 2) :
    Φ.IsRandomUnitary ↔ Φ.IsUnital :=
  ⟨IsRandomUnitary.isUnital, fun h => h.isRandomUnitary_of_finrank_eq_two hd⟩

end Qudit.QuantumChannel
