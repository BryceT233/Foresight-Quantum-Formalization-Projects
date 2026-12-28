/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/InnerProductSpace/RankOneSum.lean
  sum_rankOne_self_eq_synthesisMap_comp_adjoint and
  sum_rankOne_self_eq_iff_exists_mem_unitaryGroup inform choi_kraus_gram and
  exists_isometry_of_gram, using TauCeti's analysis map and FQFP's Gram extension.
ToMathlib/Analysis/InnerProductSpace/OperatorSum.lean
  krausSumₗ_eq_iff_exists_mem_unitaryGroup becomes kraus_eq_iff_exists_unitary
  via kraus_eq_iff_exists_isometry for unequal family sizes.
ToMathlib/Analysis/InnerProductSpace/MinimalOperatorSum.lean
  exists_krausSumₗ_eq_fin_finrank motivates IsCompletelyPositive.exists_kraus_iff.
  We sharpen the dimension bound by compressing to the range of the analysis map
  and derive the exact environment dimension for FQFP dilations.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Dilation.Complementary
public import FQFP.CQM.Qudit.Channel.KrausComposition
public import FQFP.CQM.Qudit.Channel.KrausMixing
public import Mathlib.LinearAlgebra.UnitaryGroup
import FQFP.Analysis.InnerProductSpace.Gram
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.Analysis.InnerProductSpace.Frame.Basic

/-!
# Kraus freedom and Choi rank

Nielsen and Chuang, Theorems 8.2 and 8.3. We allow distinct input and output systems.
The Choi operator factors through the label space of any Kraus family. Its rank
counts independent operators, hence the smallest possible number of branches.
For a channel this also gives the least dimension of a Stinespring environment.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped Matrix ComplexConjugate

namespace Qudit

variable {H K : Qudit} {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

namespace Superoperator

open TauCeti

private lemma choi_kraus_gram (b : OrthonormalBasis δ ℂ H.state)
    (E : ι → H.state →ₗ[ℂ] K.state) :
    choi b (kraus E) =
      (analysisMap ℂ (vectorize b ∘ E)).adjoint ∘ₗ analysisMap ℂ (vectorize b ∘ E) := by
  rw [← frameOperator_eq_adjoint_comp_self, kraus, map_sum]
  ext x
  simp only [LinearMap.sum_apply, choi_conjugate, Operator.outer_apply,
    frameOperator_apply, Function.comp_apply]

/-- The Choi range is spanned by the vectorized Kraus operators. -/
theorem range_choi_kraus (b : OrthonormalBasis δ ℂ H.state)
    (E : ι → H.state →ₗ[ℂ] K.state) :
    LinearMap.range (choi b (kraus E)) = Submodule.span ℂ (Set.range (vectorize b ∘ E)) := by
  rw [choi_kraus_gram, LinearMap.range_adjoint_comp_self, adjoint_analysisMap, range_synthesisMap]

/-- Vectorization preserves the dimension of the Kraus span. -/
theorem finrank_range_choi_kraus (b : OrthonormalBasis δ ℂ H.state)
    (E : ι → H.state →ₗ[ℂ] K.state) :
    Module.finrank ℂ (LinearMap.range (choi b (kraus E))) = Set.finrank ℂ (Set.range E) := by
  let e := LinearEquiv.ofBijective (vectorize (K := K) b)
    ⟨vectorize_injective b, fun v => ⟨unvectorize b v, vectorize_unvectorize b v⟩⟩
  rw [range_choi_kraus, Set.range_comp, ← Submodule.map_span]
  exact e.finrank_map_eq _

/-- Rank of the Choi operator in the standard input basis. -/
def choiRank (Φ : Superoperator H K) : ℕ :=
  Module.finrank ℂ (LinearMap.range (choi (stdOrthonormalBasis ℂ H.state) Φ))

/-- The Choi rank of a Kraus sum counts the independent branches. -/
theorem choiRank_kraus (E : ι → H.state →ₗ[ℂ] K.state) :
    (kraus E).choiRank = Set.finrank ℂ (Set.range E) :=
  finrank_range_choi_kraus (stdOrthonormalBasis ℂ H.state) E

/-- The Choi rank of a completely positive map is independent of the input basis. -/
theorem IsCompletelyPositive.finrank_range_choi {Φ : Superoperator H K}
    (hΦ : Φ.IsCompletelyPositive) (b : OrthonormalBasis δ ℂ H.state) :
    Module.finrank ℂ (LinearMap.range (choi b Φ)) = Φ.choiRank := by
  obtain ⟨_, E, rfl⟩ := hΦ.exists_kraus
  rw [finrank_range_choi_kraus, choiRank_kraus]

/-- Every Kraus representation has at least as many branches as the Choi rank. -/
theorem choiRank_kraus_le_card (E : ι → H.state →ₗ[ℂ] K.state) :
    (kraus E).choiRank ≤ Fintype.card ι := by
  rw [choiRank_kraus]
  exact finrank_range_le_card E

/-- A Kraus family attains the rank bound exactly when it is linearly independent. -/
theorem linearIndependent_iff_card_eq_choiRank (E : ι → H.state →ₗ[ℂ] K.state) :
    LinearIndependent ℂ E ↔ Fintype.card ι = (kraus E).choiRank := by
  rw [choiRank_kraus, linearIndependent_iff_card_eq_finrank_span]

/-- A finite label space supports a Kraus representation exactly when its dimension
is at least the Choi rank. In particular the zero map admits the empty family. -/
theorem IsCompletelyPositive.exists_kraus_iff {Φ : Superoperator H K}
    (hΦ : Φ.IsCompletelyPositive) (ι : Type*) [Fintype ι] :
    (∃ E : ι → H.state →ₗ[ℂ] K.state, Φ = kraus E) ↔ Φ.choiRank ≤ Fintype.card ι := by
  constructor
  · rintro ⟨E, rfl⟩
    exact choiRank_kraus_le_card E
  intro h
  obtain ⟨_, F, rfl⟩ := hΦ.exists_kraus
  let b := stdOrthonormalBasis ℂ H.state
  let T := analysisMap ℂ (vectorize b ∘ F)
  have hT : choi b (kraus F) = T.adjoint ∘ₗ T := choi_kraus_gram b F
  have hd : Module.finrank ℂ (LinearMap.range T) ≤ Module.finrank ℂ (EuclideanSpace ℂ ι) := by
    rw [finrank_euclideanSpace, ← LinearMap.finrank_range_adjoint T,
      ← LinearMap.range_adjoint_comp_self, ← hT]
    exact h
  let V := LinearIsometry.ofFinrankLE (𝕜 := ℂ) (E := LinearMap.range T)
    (F := EuclideanSpace ℂ ι) hd
  let S := V.toLinearMap ∘ₗ T.rangeRestrict
  have hS : T.adjoint ∘ₗ T = S.adjoint ∘ₗ S := by
    ext x
    apply ext_inner_left ℂ
    intro y
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    exact (V.inner_map_map (T.rangeRestrict y) (T.rangeRestrict x)).symm
  let E := fun i => unvectorize b (S.adjoint (EuclideanSpace.basisFun ι ℂ i))
  have hE : analysisMap ℂ (vectorize b ∘ E) = S := by
    ext x i
    simp only [analysisMap_apply, Function.comp_apply, E, vectorize_unvectorize,
      LinearMap.adjoint_inner_left, EuclideanSpace.basisFun_inner]
  refine ⟨E, choi_injective b ?_⟩
  rw [hT, hS, choi_kraus_gram, hE]

/-- A minimal Kraus family can always be chosen linearly independent. -/
theorem IsCompletelyPositive.exists_minimal_kraus {Φ : Superoperator H K}
    (hΦ : Φ.IsCompletelyPositive) :
    ∃ E : Fin Φ.choiRank → H.state →ₗ[ℂ] K.state, Φ = kraus E ∧ LinearIndependent ℂ E := by
  obtain ⟨E, hE⟩ := (hΦ.exists_kraus_iff (Fin Φ.choiRank)).mpr (by rw [Fintype.card_fin])
  refine ⟨E, hE, ?_⟩
  rw [linearIndependent_iff_card_eq_choiRank, Fintype.card_fin, ← hE]

private lemma exists_isometry_of_gram [DecidableEq ι] (x : ι → H.state) (y : κ → H.state)
    (hd : Fintype.card ι ≤ Fintype.card κ)
    (h : (analysisMap ℂ x).adjoint ∘ₗ analysisMap ℂ x =
      (analysisMap ℂ y).adjoint ∘ₗ analysisMap ℂ y) :
    ∃ U : Matrix κ ι ℂ, Uᴴ * U = 1 ∧ ∀ i, y i = ∑ j, U i j • x j := by
  obtain ⟨V, hV⟩ := LinearMap.exists_linearIsometry_comp_eq_of_adjoint_comp_eq _ _ h
    (by rw [finrank_euclideanSpace, finrank_euclideanSpace]; exact hd)
  let c := EuclideanSpace.basisFun ι ℂ
  -- Analysis takes inner products in the conjugate-linear slot.
  let U : Matrix κ ι ℂ := Matrix.of fun i j => conj (V (c j) i)
  refine ⟨U, ?_, ?_⟩
  · ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hh := (V.inner_map_map (c k) (c j)).trans (c.inner_eq_ite k j)
    simp only [PiLp.inner_apply, eq_comm (a := k) (b := j)] at hh
    simpa only [Matrix.conjTranspose_apply, U, Matrix.of_apply, Complex.star_def,
      starRingEnd_self_apply, RCLike.inner_apply] using hh
  intro i
  apply ext_inner_right ℂ
  intro z
  have he : V (analysisMap ℂ x z) = analysisMap ℂ y z := LinearMap.congr_fun hV z
  have hs := congrArg (fun a : EuclideanSpace ℂ ι => V a i) (c.sum_repr (analysisMap ℂ x z))
  simpa only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, c,
    EuclideanSpace.basisFun_repr, he, analysisMap_apply, sum_inner, inner_smul_left,
    U, Matrix.of_apply, starRingEnd_self_apply, mul_comm] using hs.symm

/-- Two families, ordered by size, represent the same operation exactly when the
larger is obtained from the smaller by isometrically mixing the labels. -/
theorem kraus_eq_iff_exists_isometry [DecidableEq ι] (E : ι → H.state →ₗ[ℂ] K.state)
    (F : κ → H.state →ₗ[ℂ] K.state) (hd : Fintype.card ι ≤ Fintype.card κ) :
    kraus F = kraus E ↔ ∃ U : Matrix κ ι ℂ, Uᴴ * U = 1 ∧ ∀ i, F i = ∑ j, U i j • E j := by
  constructor
  · intro h
    let b := stdOrthonormalBasis ℂ H.state
    obtain ⟨U, hU, hF⟩ := exists_isometry_of_gram (vectorize b ∘ E) (vectorize b ∘ F) hd
      (by rw [← choi_kraus_gram, ← choi_kraus_gram, h])
    refine ⟨U, hU, fun i => vectorize_injective b ?_⟩
    rw [map_sum]
    simp only [map_smul]
    exact hF i
  rintro ⟨U, hU, hF⟩
  exact kraus_eq_of_isometry U hU hF

/-- With common labels, equality of Kraus sums is equivalent to unitary mixing. -/
theorem kraus_eq_iff_exists_unitary [DecidableEq ι] (E F : ι → H.state →ₗ[ℂ] K.state) :
    kraus F = kraus E ↔
      ∃ U ∈ Matrix.unitaryGroup ι ℂ, ∀ i, F i = ∑ j, U i j • E j := by
  simp only [Matrix.mem_unitaryGroup_iff']
  exact kraus_eq_iff_exists_isometry E F le_rfl

end Superoperator

namespace QuantumChannel

/-- A channel admits a dilation into a given environment exactly when that
environment has dimension at least the Choi rank. -/
theorem nonempty_dilation_iff (Φ : QuantumChannel H K) (R : Qudit) :
    Nonempty (Φ.Dilation R) ↔ Φ.toSuperoperator.choiRank ≤ Module.finrank ℂ R.state := by
  let b := stdOrthonormalBasis ℂ R.state
  rw [← Fintype.card_fin (Module.finrank ℂ R.state), ← Φ.completelyPositive.exists_kraus_iff]
  constructor
  · rintro ⟨d⟩
    rw [d.channel_eq, Superoperator.partialTraceRight_eq_kraus b,
      Superoperator.kraus_comp_conjugate]
    exact ⟨_, rfl⟩
  rintro ⟨E, hE⟩
  have ht := Φ.tracePreserving
  rw [hE, Superoperator.isTracePreserving_kraus_iff] at ht
  exact ⟨⟨ofHom (Superoperator.krausDilation b E),
    Superoperator.isIsometry_krausDilation b E ht,
    hE.trans (Superoperator.partialTraceRight_conjugate_krausDilation b E).symm⟩⟩

/-- A Stinespring dilation with the smallest possible environment dimension. -/
def minimalDilation (Φ : QuantumChannel H K) : Φ.Dilation (std Φ.toSuperoperator.choiRank) :=
  Classical.choice ((nonempty_dilation_iff Φ _).mpr (by rw [finrank_std]))

end QuantumChannel

end Qudit
