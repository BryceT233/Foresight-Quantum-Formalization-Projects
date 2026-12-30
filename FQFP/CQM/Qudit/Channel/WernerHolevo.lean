/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/WernerHolevo.lean: wernerHolevoGen and wernerHolevoGen_sum_conj
become skewUnit and sum_skewUnit. We sum over ordered pairs in any dimension.
AxQM/Postulates/API/WernerHolevoChannel.lean: wernerHolevoKraus, wernerHolevoChannel,
wernerHolevoChannel_op and wernerHolevoChannel_isUnital become wernerHolevoKraus,
wernerHolevo, toMatrix_wernerHolevo and isUnital_wernerHolevo in an arbitrary basis.
AxQM/Concrete/AntisymmetricDet.lean: det_eq_zero_of_transpose_eq_neg supplies the
determinant argument in not_isRandomUnitary_wernerHolevo. We use the Kraus span
instead of the pure-state test in AxQM/Postulates/API/WernerHolevoRandomUnitary.lean
to extend wernerHolevoChannel_not_isRandomUnitary (AxQM/NC/Ch8/Problem8_3.lean)
from dimension three to every odd dimension greater than one. The local block
extension in exists_isUnital_not_isRandomUnitary covers every larger system.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.MixedUnitary
public import FQFP.CQM.Qudit.Channel.KrausRank
import FQFP.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Data.Matrix.Basis

/-!
# The Werner–Holevo channel

Nielsen and Chuang, Problem 8.3, p. 396. The transpose in the channel formula
is relative to the given basis. In odd dimension every matrix in the Kraus
span is singular, excluding any mixture of unitary conjugations.
-/

public noncomputable section

open scoped Matrix

namespace Qudit

variable {H K : Qudit} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Two finite Kraus families of the same process have the same complex span,
even when the numbers of branches differ. -/
theorem Superoperator.span_eq_of_kraus_eq {E : ι → H.state →ₗ[ℂ] K.state}
    {F : κ → H.state →ₗ[ℂ] K.state} (h : kraus E = kraus F) :
    Submodule.span ℂ (Set.range E) = Submodule.span ℂ (Set.range F) := by
  let b := stdOrthonormalBasis ℂ H.state
  apply Submodule.map_injective_of_injective (vectorize_injective (K := K) b)
  rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp,
    ← range_choi_kraus, ← range_choi_kraus, h]

namespace QuantumChannel

open Superoperator

/-- Every Kraus span of a random unitary channel contains at least one unitary. -/
theorem IsRandomUnitary.exists_unitary_mem_span {Φ : QuantumChannel H H}
    (h : Φ.IsRandomUnitary) {E : ι → Operator H} (he : Φ.toSuperoperator = kraus E) :
    ∃ U : unitary (Operator H), U.val ∈ Submodule.span ℂ (Set.range E) := by
  obtain ⟨κ, _, p, U, rfl⟩ := h
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (p.total_of_fintype.trans_ne one_ne_zero)
  let F (j : κ) := (Real.sqrt (p.weights j) : ℂ) • (U j).val
  change kraus F = kraus E at he
  rw [← span_eq_of_kraus_eq he]
  have hs : (Real.sqrt (p.weights i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ((p.weights_nonneg i).lt_of_ne hi.symm)).ne'
  exact ⟨U i, (Submodule.smul_mem_iff _ hs).mp (Submodule.subset_span ⟨i, rfl⟩)⟩

variable {n : ℕ}

private def skewUnit (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.single i j 1 - Matrix.single j i 1

private lemma sum_skewUnit (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ j, skewUnit i j * M * star (skewUnit i j) =
      (2 : ℂ) • (M.trace • (1 : Matrix (Fin n) (Fin n) ℂ) - Mᵀ) := by
  have hd : ∑ i, ∑ j, Matrix.single i i (M j j) = M.trace • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← Matrix.sum_single_one, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace, Finset.sum_smul]
    simp only [Matrix.smul_single, Matrix.diag_apply, smul_eq_mul, mul_one]
  have ht : ∑ i, ∑ j, Matrix.single i j (M j i) = Mᵀ := (Matrix.matrix_eq_sum_single Mᵀ).symm
  simp only [skewUnit, star_sub, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single,
    star_one, sub_mul, mul_sub, Matrix.single_mul_mul_single, one_mul, mul_one,
    Finset.sum_sub_distrib]
  rw [hd, ht, Finset.sum_comm (f := fun i j => Matrix.single j i (M i j)), ht,
    Finset.sum_comm (f := fun i j => Matrix.single j j (M i i)), hd]
  module

variable (b : OrthonormalBasis (Fin n) ℂ H.state)

private def wernerHolevoKraus (ij : Fin n × Fin n) : Operator H :=
  ((Real.sqrt (2 * ((n : ℝ) - 1)) : ℂ)⁻¹) •
    (LinearMap.toMatrixOrthonormal b).symm (skewUnit ij.1 ij.2)

private lemma wernerHolevo_matrix (hn : 1 < n) (X : Operator H) :
    LinearMap.toMatrixOrthonormal b (kraus (wernerHolevoKraus b) X) =
      ((n : ℂ) - 1)⁻¹ • (X.trace • (1 : Matrix (Fin n) (Fin n) ℂ) -
        (LinearMap.toMatrixOrthonormal b X)ᵀ) := by
  let t := Real.sqrt (2 * ((n : ℝ) - 1))
  have ht : (t : ℂ)⁻¹ * (t : ℂ)⁻¹ = (2 * ((n : ℂ) - 1))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by
      have : (1 : ℝ) < n := by exact_mod_cast hn
      positivity)]
    push_cast
    rfl
  have hc (A : Matrix (Fin n) (Fin n) ℂ) :
      LinearMap.toMatrixOrthonormal b
        (conjugate ((LinearMap.toMatrixOrthonormal b).symm A) X) =
      A * LinearMap.toMatrixOrthonormal b X * star A := by
    let B := (LinearMap.toMatrixOrthonormal b).symm A
    change LinearMap.toMatrixOrthonormal b (B * X * star B) = _
    simp only [B, map_mul, map_star, StarAlgEquiv.apply_symm_apply]
  rw [kraus, LinearMap.sum_apply, map_sum, Fintype.sum_prod_type]
  simp only [wernerHolevoKraus, conjugate_smul, map_inv₀, Complex.conj_ofReal,
    LinearMap.smul_apply, map_smul, hc, ← Finset.smul_sum]
  rw [sum_skewUnit, Operator.trace_toMatrix, smul_smul, ht, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), mul_one]

variable (hn : 1 < n)

private lemma dim_sub_one_ne_zero (h : 1 < n) : (n : ℂ) - 1 ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast h.ne')

/-- The Werner–Holevo channel in the given basis. Both orientations of each
pair occur in the Kraus sum, contributing a factor of two to the normalization. -/
def wernerHolevo : QuantumChannel H H where
  toSuperoperator := kraus (wernerHolevoKraus b)
  completelyPositive := isCompletelyPositive_kraus _
  tracePreserving := by
    intro X
    rw [← Operator.trace_toMatrix b, wernerHolevo_matrix b hn, Matrix.trace_smul,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_transpose, Operator.trace_toMatrix, smul_eq_mul, smul_eq_mul,
      mul_comm X.trace, ← sub_one_mul, inv_mul_cancel_left₀ (dim_sub_one_ne_zero hn)]

/-- The transpose formula holds on all operators, without a trace-one restriction. -/
theorem toMatrix_wernerHolevo (X : Operator H) :
    LinearMap.toMatrixOrthonormal b ((wernerHolevo b hn).toSuperoperator X) =
      ((n : ℂ) - 1)⁻¹ • (X.trace • (1 : Matrix (Fin n) (Fin n) ℂ) -
        (LinearMap.toMatrixOrthonormal b X)ᵀ) :=
  wernerHolevo_matrix b hn X

/-- Werner–Holevo noise preserves the identity in every dimension above one. -/
theorem isUnital_wernerHolevo : (wernerHolevo b hn).IsUnital := by
  apply (LinearMap.toMatrixOrthonormal b).injective
  change LinearMap.toMatrixOrthonormal b ((wernerHolevo b hn).toSuperoperator 1) =
    LinearMap.toMatrixOrthonormal b (1 : Operator H)
  rw [toMatrix_wernerHolevo, ← Operator.trace_toMatrix b, map_one, Matrix.trace_one,
    Fintype.card_fin, Matrix.transpose_one]
  have he (A : Matrix (Fin n) (Fin n) ℂ) : (n : ℂ) • A - A = ((n : ℂ) - 1) • A := by
    rw [sub_smul, one_smul]
  rw [he, inv_smul_smul₀ (dim_sub_one_ne_zero hn)]

private lemma transpose_eq_neg_of_mem_span {A : Operator H}
    (h : A ∈ Submodule.span ℂ (Set.range (wernerHolevoKraus b))) :
    (LinearMap.toMatrixOrthonormal b A)ᵀ = -LinearMap.toMatrixOrthonormal b A := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    rw [wernerHolevoKraus, map_smul, StarAlgEquiv.apply_symm_apply, Matrix.transpose_smul,
      skewUnit, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single,
      ← smul_neg, neg_sub]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, Matrix.transpose_add, hx, hy, neg_add]
  | smul a x _ hx => rw [map_smul, Matrix.transpose_smul, hx, smul_neg]

private lemma unitary_not_mem_span (ho : Odd n) (U : unitary (Operator H))
    (hU : U.val ∈ Submodule.span ℂ (Set.range (wernerHolevoKraus b))) : False := by
  let M := LinearMap.toMatrixOrthonormal b U.val
  have hs : Mᵀ = -M := transpose_eq_neg_of_mem_span b hU
  have hz : M.det = 0 := by
    have e := Matrix.det_transpose M
    rw [hs, Matrix.det_neg, Fintype.card_fin, ho.neg_one_pow, neg_one_mul] at e
    exact CharZero.neg_eq_self_iff.mp e
  have hu : star M * M = 1 := by
    unfold M
    rw [← map_star, ← map_mul, U.property.1, map_one]
  have e := congrArg Matrix.det hu
  rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at e
  exact zero_ne_one e

/-- In odd dimension no random unitary channel can have this Kraus span. -/
theorem not_isRandomUnitary_wernerHolevo (ho : Odd n) :
    ¬ (wernerHolevo b hn).IsRandomUnitary := by
  intro h
  obtain ⟨U, hU⟩ := h.exists_unitary_mem_span (E := wernerHolevoKraus b) rfl
  exact unitary_not_mem_span b ho U hU

section Extension

variable (V : H.state →ₗ[ℂ] K.state) (hv : V.adjoint ∘ₗ V = LinearMap.id)
  (E : ι → Operator H)

/-- Use the channel in the embedded block and keep the orthogonal complement
as one separate branch. Coherence between the two blocks is discarded. -/
private def blockKraus : Option ι → Operator K
  | none => 1 - V ∘ₗ V.adjoint
  | some i => conjugate V (E i)

include hv

private lemma blockKraus_sum (F : ι → Operator H) (h : ∑ i, E i * F i = 1) :
    ∑ i, blockKraus V E i * blockKraus V F i = 1 := by
  let P : Operator K := V ∘ₗ V.adjoint
  have hp : P * P = P := by
    change (V ∘ₗ V.adjoint) ∘ₗ (V ∘ₗ V.adjoint) = _
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc V.adjoint, hv, LinearMap.id_comp]
  have hm (i : ι) : conjugate V (E i) * conjugate V (F i) = conjugate V (E i * F i) := by
    change (V ∘ₗ E i ∘ₗ V.adjoint) ∘ₗ (V ∘ₗ F i ∘ₗ V.adjoint) = _
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ V V.adjoint,
      hv, LinearMap.id_comp]
    rfl
  rw [Fintype.sum_option]
  simp only [blockKraus, hm, ← map_sum, h]
  change (1 - P) * (1 - P) + P = 1
  rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero, sub_add_cancel]

omit [Fintype ι] in
private lemma blockKraus_restrict {U : Operator K}
    (hu : U ∈ Submodule.span ℂ (Set.range (blockKraus V E))) :
    ∃ B ∈ Submodule.span ℂ (Set.range E), U ∘ₗ V = V ∘ₗ B := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_ | i, rfl⟩ := hx
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [blockKraus, LinearMap.sub_comp, LinearMap.comp_assoc, hv, LinearMap.comp_id,
        Module.End.one_eq_id, LinearMap.id_comp, sub_self, LinearMap.comp_zero]
    · refine ⟨E i, Submodule.subset_span ⟨i, rfl⟩, ?_⟩
      rw [blockKraus, conjugate_apply, LinearMap.comp_assoc, LinearMap.comp_assoc,
        hv, LinearMap.comp_id]
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨A, ha, he⟩ := hx
    obtain ⟨B, hb, hf⟩ := hy
    exact ⟨A + B, Submodule.add_mem _ ha hb, by
      rw [LinearMap.add_comp, he, hf, LinearMap.comp_add]⟩
  | smul a x _ hx =>
    obtain ⟨A, ha, he⟩ := hx
    exact ⟨a • A, Submodule.smul_mem _ _ ha, by
      rw [LinearMap.smul_comp, he, LinearMap.comp_smul]⟩

private lemma blockKraus_counterexample {Φ : QuantumChannel H H}
    (he : Φ.toSuperoperator = kraus E) (hu : Φ.IsUnital)
    (hs : ∀ U : unitary (Operator H), U.val ∉ Submodule.span ℂ (Set.range E)) :
    ∃ Ψ : QuantumChannel K K, Ψ.IsUnital ∧ ¬ Ψ.IsRandomUnitary := by
  have ha (i : Option ι) :
      star (blockKraus V E i) = blockKraus V (fun j => star (E j)) i := by
    cases i <;> simp only [blockKraus, conjugate_apply, LinearMap.star_eq_adjoint,
      map_sub, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, LinearMap.comp_assoc,
      Module.End.one_eq_id, LinearMap.adjoint_id]
  have ht := Φ.tracePreserving
  rw [he, isTracePreserving_kraus_iff] at ht
  have hnorm : ∑ i, star (blockKraus V E i) * blockKraus V E i = 1 := by
    simp only [ha]
    exact blockKraus_sum V hv (fun i => star (E i)) E ht
  refine ⟨ofKraus (blockKraus V E) hnorm, ?_, ?_⟩
  · rw [IsUnital, he, kraus_apply] at hu
    change kraus (blockKraus V E) 1 = 1
    rw [kraus_apply]
    change ∑ i, blockKraus V E i * star (blockKraus V E i) = 1
    simp only [ha]
    exact blockKraus_sum V hv E (fun i => star (E i)) hu
  · intro h
    obtain ⟨U, hU⟩ := h.exists_unitary_mem_span (E := blockKraus V E) rfl
    obtain ⟨B, hb, heq⟩ := blockKraus_restrict V hv E hU
    have hg := congrArg (fun A => LinearMap.adjoint A ∘ₗ A) heq
    have hunit : U.val.adjoint ∘ₗ U.val = LinearMap.id := U.property.1
    simp only [LinearMap.adjoint_comp, LinearMap.comp_assoc] at hg
    rw [← LinearMap.comp_assoc V U.val U.val.adjoint, hunit, LinearMap.id_comp, hv,
      ← LinearMap.comp_assoc B V V.adjoint, hv, LinearMap.id_comp] at hg
    have hB : star B * B = 1 := hg.symm
    exact hs ⟨B, hB, mul_eq_one_comm.mp hB⟩ hb

end Extension

/-- In every dimension at least three, a unital channel can fail to be random
unitary. Embed the three-dimensional example and dephase across the two blocks. -/
theorem exists_isUnital_not_isRandomUnitary (h : 3 ≤ Module.finrank ℂ H.state) :
    ∃ Φ : QuantumChannel H H, Φ.IsUnital ∧ ¬ Φ.IsRandomUnitary := by
  let V : (std 3).state →ₗᵢ[ℂ] H.state :=
    LinearIsometry.ofFinrankLE (by rwa [finrank_std])
  exact blockKraus_counterexample V.toLinearMap V.adjoint_comp_self'
    (wernerHolevoKraus (ZBasis 3)) rfl (isUnital_wernerHolevo (ZBasis 3) (by decide))
    (unitary_not_mem_span (ZBasis 3) (by decide))

end QuantumChannel

end Qudit
