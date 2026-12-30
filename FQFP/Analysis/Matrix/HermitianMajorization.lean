/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/Matrix/HermitianMajorization.lean
Retain Matrix.IsHermitian.Majorize and both directions of
majorize_iff_exists_sum_smul_unitary_conj. Use FQFP's vector majorization
and TauCeti's Schur–Horn and permutation matrix identities.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import FQFP.Analysis.Convex.Majorization
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Majorization of Hermitian matrices

Nielsen and Chuang, Theorem 12.13. No positivity or normalization is imposed.
In the two eigenbases a mixture gives a doubly stochastic matrix of averaged
squared moduli. Conversely each spectral permutation lifts to a unitary.
-/

public section

open Finset Matrix

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- The squared norms of the entries in a single row of a unitary matrix sum to `1`
(the rows of a unitary matrix are unit vectors). -/
lemma sum_sq_norm_row_of_mem_unitaryGroup {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) (k : n) :
    ∑ l, ‖U k l‖ ^ 2 = 1 := by
  exact (mem_doublyStochastic_iff_sum.mp (of_norm_sq_mem_doublyStochastic hU)).2.1 k

/-- The squared norms of the entries in a single column of a unitary matrix sum to `1`
(the columns of a unitary matrix are unit vectors). -/
lemma sum_sq_norm_col_of_mem_unitaryGroup {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) (l : n) :
    ∑ k, ‖U k l‖ ^ 2 = 1 := by
  exact (mem_doublyStochastic_iff_sum.mp (of_norm_sq_mem_doublyStochastic hU)).2.2 l

/-- The `(k, k)` diagonal entry of a diagonal matrix conjugated by `A`.  For a real vector `d`,
`(A * diagonal (↑ ∘ d) * Aᴴ) k k = ∑ l, d l * ‖A k l‖²` (cast into `𝕜`): the diagonal of a
unitary-style conjugation of a real diagonal matrix is a real combination of the diagonal entries
weighted by the squared entry norms. -/
lemma diag_mul_diagonal_mul_conjTranspose (A : Matrix n n 𝕜) (d : n → ℝ) (k : n) :
    (A * diagonal ((RCLike.ofReal : ℝ → 𝕜) ∘ d) * star A) k k
      = ((∑ l, d l * ‖A k l‖ ^ 2 : ℝ) : 𝕜) := by
  exact (mul_diagonal_mul_star_apply_self A d k).trans
    (congrArg RCLike.ofReal (sum_congr rfl fun _ _ => mul_comm _ _))

private lemma permMatrix_mul_diagonal_mul_conjTranspose (σ : Equiv.Perm n) (x : n → 𝕜) :
    σ.permMatrix 𝕜 * diagonal x * (σ.permMatrix 𝕜)ᴴ = diagonal (x ∘ σ) := by
  have he := diagonal_mul_permMatrix σ (x ∘ σ)
  rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at he
  rw [← he, mul_assoc, ← star_eq_conjTranspose,
    (Unitary.mem_iff.mp (permMatrix_mem_unitary σ)).2, mul_one]

namespace IsHermitian

variable {H K : Matrix n n 𝕜}

/-- Majorization of Hermitian matrices (Nielsen–Chuang §12.5): `hH.Majorize hK` means the vector of
eigenvalues of `H` is majorized by that of `K`.  Written `H ≺ K` in Nielsen and Chuang. -/
def Majorize (hH : H.IsHermitian) (hK : K.IsHermitian) : Prop :=
  _root_.Majorize hH.eigenvalues hK.eigenvalues

/-- The "mixture implies majorization" direction of Nielsen–Chuang Theorem 12.13: if a Hermitian
matrix `H` is a probabilistic mixture `H = ∑ⱼ pⱼ Uⱼ K Uⱼ†` of unitary conjugates of a Hermitian
matrix `K`, then `H ≺ K`, i.e. the eigenvalues of `H` are majorized by those of `K`. -/
theorem majorize_of_eq_sum_smul_unitary_conj (hH : H.IsHermitian) (hK : K.IsHermitian)
    {ι : Type*} [Fintype ι] {p : ι → ℝ} {U : ι → Matrix n n 𝕜}
    (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (hU : ∀ j, U j ∈ unitaryGroup n 𝕜)
    (hHK : H = ∑ j, p j • (U j * K * (U j)ᴴ)) :
    hH.Majorize hK := by
  set P : Matrix n n 𝕜 := (hH.eigenvectorUnitary : Matrix n n 𝕜) with hP
  let v (j : ι) := fun i => RCLike.re ((star P * (U j * K * (U j)ᴴ) * P) i i)
  have he : hH.eigenvalues = ∑ j, p j • v j := by
    have hd : star P * H * P = diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      simpa only [Unitary.conjStarAlgAut_star_apply, ← hP] using
        hH.conjStarAlgAut_star_eigenvectorUnitary
    conv_lhs at hd => rw [hHK, Finset.mul_sum, Finset.sum_mul]
    funext i
    simpa only [v, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, mul_smul_comm,
      smul_mul_assoc, Matrix.smul_apply, map_sum, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul, diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_re, smul_eq_mul]
      using congrArg RCLike.re (congr_fun₂ hd.symm i i)
  unfold Majorize
  rw [he]
  refine (convex_setOf_majorize _).sum_mem (fun j _ => hp j) hp1 fun j _ => ?_
  have hu : star (U j) * P ∈ unitaryGroup n 𝕜 :=
    mul_mem (Unitary.star_mem (hU j)) (SetLike.coe_mem _)
  obtain ⟨D, hD, hv⟩ := hK.exists_mem_doublyStochastic_re_diag_eq_mulVec hu
  have hj := _root_.Majorize.of_mem_doublyStochastic hD hK.eigenvalues
  rw [← hv] at hj
  simpa only [Set.mem_ofPred_eq, v, ← star_eq_conjTranspose, star_mul, star_star, mul_assoc]
    using hj

/-- The "majorization implies mixture" direction of Nielsen–Chuang Theorem 12.13: if a Hermitian
matrix `H` is majorized by a Hermitian matrix `K` (`H ≺ K`), then `H` is a probabilistic mixture of
unitary conjugates of `K`, `H = ∑_σ pσ Uσ K Uσ†`.  The mixture is indexed by the permutations `σ`
of `n`: with `w` the convex weights of Proposition 12.11 (`majorize_iff_exists_sum_perm`) for the
eigenvalue majorization `λ(H) ≺ λ(K)`, the conjugating unitaries are `Uσ = P · Pσ · Q†`, where
`P`, `Q` diagonalise `H`, `K` and `Pσ` is the permutation matrix of `σ`. -/
theorem exists_eq_sum_smul_unitary_conj_of_majorize (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hHK : hH.Majorize hK) :
    ∃ (p : Equiv.Perm n → ℝ) (U : Equiv.Perm n → Matrix n n 𝕜),
      (∀ σ, 0 ≤ p σ) ∧ (∑ σ, p σ = 1) ∧ (∀ σ, U σ ∈ unitaryGroup n 𝕜) ∧
        H = ∑ σ, p σ • (U σ * K * (U σ)ᴴ) := by
  obtain ⟨w, hwpos, hwsum, hweq⟩ := majorize_iff_exists_sum_perm.mp hHK
  set P : Matrix n n 𝕜 := (hH.eigenvectorUnitary : Matrix n n 𝕜) with hP
  set Q : Matrix n n 𝕜 := (hK.eigenvectorUnitary : Matrix n n 𝕜) with hQ
  have hPmem : P ∈ unitaryGroup n 𝕜 := SetLike.coe_mem _
  have hQmem : Q ∈ unitaryGroup n 𝕜 := SetLike.coe_mem _
  have hQQ : star Q * Q = 1 := mem_unitaryGroup_iff'.mp hQmem
  have hc : ∀ X : Matrix n n 𝕜, star Q * (Q * X) = X := fun X => by rw [← mul_assoc, hQQ, one_mul]
  -- Spectral decompositions `H = P · Λ(H) · P†`, `K = Q · Λ(K) · Q†`.
  have hHspec : H = P * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star P := by
    simpa only [Unitary.conjStarAlgAut_apply, ← hP] using hH.spectral_theorem
  have hKspec : K = Q * diagonal (RCLike.ofReal ∘ hK.eigenvalues) * star Q := by
    simpa only [Unitary.conjStarAlgAut_apply, ← hQ] using hK.spectral_theorem
  -- Lift `λ(H) = ∑_σ wσ (λ(K) ∘ σ)` to the diagonal matrices.
  have hdiag : diagonal ((RCLike.ofReal : ℝ → 𝕜) ∘ hH.eigenvalues)
      = ∑ σ, w σ • diagonal (((RCLike.ofReal : ℝ → 𝕜) ∘ hK.eigenvalues) ∘ (σ : n → n)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply_eq, Function.comp_apply]
      have hi := congrFun hweq i
      rw [Finset.sum_apply] at hi
      simp only [Pi.smul_apply, permMatrix_mulVec, Function.comp_apply, smul_eq_mul] at hi
      rw [hi, RCLike.ofReal_sum]
      exact Finset.sum_congr rfl fun σ _ => by
        rw [RCLike.ofReal_mul, RCLike.real_smul_eq_coe_mul]
    · simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply_ne _ h, smul_zero,
        Finset.sum_const_zero]
  refine ⟨w, fun σ => P * σ.permMatrix 𝕜 * star Q, hwpos, hwsum, fun σ =>
    mul_mem (mul_mem hPmem (permMatrix_mem_unitary σ)) (Unitary.star_mem hQmem), ?_⟩
  -- Each mixture term collapses to `P · diagonal(λ(K) ∘ σ) · P†`.
  have hterm : ∀ σ : Equiv.Perm n,
      (P * σ.permMatrix 𝕜 * star Q) * K * (P * σ.permMatrix 𝕜 * star Q)ᴴ
        = P * diagonal ((RCLike.ofReal ∘ hK.eigenvalues) ∘ (σ : n → n)) * star P := by
    intro σ
    -- Substitute only the standalone `K` (not the `K` implicit in `hK.eigenvalues` on the right).
    conv_lhs => rw [hKspec]
    rw [← permMatrix_mul_diagonal_mul_conjTranspose σ ((RCLike.ofReal : ℝ → 𝕜) ∘ hK.eigenvalues)]
    simp only [← star_eq_conjTranspose, star_mul, star_star, mul_assoc]
    rw [hc, hc]
  calc H = P * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star P := hHspec
    _ = P * (∑ σ, w σ • diagonal ((RCLike.ofReal ∘ hK.eigenvalues) ∘ (σ : n → n))) * star P := by
        rw [hdiag]
    _ = ∑ σ, w σ • (P * diagonal ((RCLike.ofReal ∘ hK.eigenvalues) ∘ (σ : n → n)) * star P) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun σ _ => by rw [mul_smul_comm, smul_mul_assoc]
    _ = ∑ σ, w σ • ((P * σ.permMatrix 𝕜 * star Q) * K * (P * σ.permMatrix 𝕜 * star Q)ᴴ) :=
        Finset.sum_congr rfl fun σ _ => by rw [hterm]

/-- **Nielsen–Chuang Theorem 12.13** (Uhlmann's operator majorization theorem): for Hermitian
matrices `H`, `K`, the eigenvalues of `H` are majorized by those of `K` (`H ≺ K`) if and only if
`H` is a probabilistic mixture of unitary conjugates of `K`, `H = ∑ⱼ pⱼ Uⱼ K Uⱼ†` for some
probability distribution `pⱼ` and unitaries `Uⱼ`. -/
theorem majorize_iff_exists_sum_smul_unitary_conj (hH : H.IsHermitian) (hK : K.IsHermitian) :
    hH.Majorize hK ↔
      ∃ (m : ℕ) (p : Fin m → ℝ) (U : Fin m → Matrix n n 𝕜),
        (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, U j ∈ unitaryGroup n 𝕜) ∧
          H = ∑ j, p j • (U j * K * (U j)ᴴ) := by
  refine ⟨fun hHK => ?_, ?_⟩
  · obtain ⟨p, U, hp, hp1, hU, hHK'⟩ := hH.exists_eq_sum_smul_unitary_conj_of_majorize hK hHK
    refine ⟨Fintype.card (Equiv.Perm n), p ∘ (Fintype.equivFin (Equiv.Perm n)).symm,
      U ∘ (Fintype.equivFin (Equiv.Perm n)).symm, fun j => hp _, ?_, fun j => hU _, ?_⟩
    · exact (Equiv.sum_comp (Fintype.equivFin (Equiv.Perm n)).symm p).trans hp1
    · rw [hHK']
      exact (Equiv.sum_comp (Fintype.equivFin (Equiv.Perm n)).symm
        (fun σ => p σ • (U σ * K * (U σ)ᴴ))).symm
  · rintro ⟨m, p, U, hp, hp1, hU, hHK⟩
    exact hH.majorize_of_eq_sum_smul_unitary_conj hK hp hp1 hU hHK

end IsHermitian

end Matrix
