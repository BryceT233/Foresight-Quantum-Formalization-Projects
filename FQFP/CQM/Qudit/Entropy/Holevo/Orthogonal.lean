/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/EntropyMixtureReverse.lean:
Ensemble.vonNeumannEntropy_toState_eq_reducedRight and
Ensemble.inner_states_eq_zero_of_vonNeumannEntropy_toState_eq are adapted in
Ensemble.inner_eq_zero_of_vonNeumannEntropy_mix_ofPure_eq using coherent labels
and equality for Lüders channels. State.op_mul_eq_zero_of_vonNeumannEntropy_mix_eq
becomes Ensemble.op_mul_eq_zero_of_holevoChi_eq_shannonEntropy by spectral refinement.
State.vonNeumannEntropy_mix_eq_iff_orthogonal becomes
Ensemble.vonNeumannEntropy_mix_eq_iff_orthogonal using the square-root decoder.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Entropy.Holevo.Mixing
public import FQFP.CQM.Qudit.Measurement.PerfectDecoder
public import FQFP.CQM.Qudit.Measurement.Steering
import FQFP.Analysis.SpecialFunctions.Fano
import FQFP.CQM.Qudit.Channel.Holevo
import FQFP.CQM.Qudit.Channel.Process.Classical
import FQFP.CQM.Qudit.Entropy.VonNeumann.Composite
import FQFP.CQM.Qudit.Entropy.VonNeumann.UnitalEquality

/-! # Equality in the entropy upper bound for mixtures

Nielsen and Chuang, Theorem 11.10. Coherently recording the label of a pure ensemble
turns the upper bound into entropy growth under dephasing. For mixed states, recording
a spectral index as well lets us apply the pure case without a full-rank assumption.
-/

public section

open CategoryTheory MonoidalCategory Convexity

namespace Qudit

variable {H K : Qudit} {ι : Type*} [Fintype ι]

/-- The right marginal is the Gram operator of the contractions on the right leg. -/
lemma UnitState.inner_contractRight_contractRight (ψ : UnitState (H ⊗ K)) (x y : K.state) :
    inner ℂ (ψ.contractRight x) (ψ.contractRight y) =
      inner ℂ y ((Density.pure ψ).partialTraceLeft.op x) := by
  let b := stdOrthonormalBasis ℂ H.state
  rw [Density.op_partialTraceLeft, Density.op_pure, Operator.inner_partialTraceLeft b,
    ← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Operator.outer_apply, inner_smul_right, UnitState.inner_contractRight,
    ← inner_conj_symm (ψ.contractRight x) (b i), UnitState.inner_contractRight,
    inner_conj_symm ψ.val _]

namespace Ensemble

/-- At the entropy upper bound, distinct pure states with positive weights are orthogonal. -/
theorem inner_eq_zero_of_vonNeumannEntropy_mix_ofPure_eq (w : StdSimplex ℝ ι)
    (v : ι → UnitState H) (h : (ofPure w v).mix.vonNeumannEntropy = w.shannonEntropy)
    {i j : ι} (hij : i ≠ j) (hi : w.weights i ≠ 0) (hj : w.weights j ≠ 0) :
    inner ℂ (v i).val (v j).val = 0 := by
  classical
  let b := (ZBasis (Fintype.card ι)).reindex (Fintype.equivFin ι).symm
  let σ := (Density.pure (purifyOfPureWith w v b)).partialTraceLeft
  have hgram (a c : ι) : inner ℂ (b c) (σ.op (b a)) =
      (Real.sqrt (w.weights a) : ℂ) * ((Real.sqrt (w.weights c) : ℂ) *
        inner ℂ (v a).val (v c).val) := by
    unfold σ
    rw [← UnitState.inner_contractRight_contractRight, contractRight_purifyOfPureWith,
      contractRight_purifyOfPureWith, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have he (a : ι) : ((QuantumChannel.dephase b).map σ).op (b a) =
      (w.weights a : ℂ) • b a := by
    rw [QuantumChannel.map_dephase_apply_basis, POVM.probability_ofBasis, hgram,
      (v a).inner_self, mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (w.weights_nonneg _),
      Complex.ofReal_re]
  have hS : σ.vonNeumannEntropy = w.shannonEntropy := by
    unfold σ
    rw [← Density.vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft,
      partialTraceRight_pure_purifyOfPureWith, h]
  have hD : ((QuantumChannel.dephase b).map σ).vonNeumannEntropy = w.shannonEntropy :=
    Density.vonNeumannEntropy_eq_sum_of_eigenbasis _ b w.weights he
  have hf := POVM.vonNeumannEntropy_luders_eq_iff (POVM.basisResolution b) σ
  dsimp only at hf
  rw [POVM.ofOrthogonalResolution_basisResolution, ← QuantumChannel.dephase_eq_luders] at hf
  have hz := he i
  rw [hf.mp (hD.trans hS.symm)] at hz
  have hg := hgram i j
  rw [hz, inner_smul_right, b.inner_eq_ite, ite_eq_right hij.symm, mul_zero] at hg
  have hs (a : ι) (ha : w.weights a ≠ 0) : (Real.sqrt (w.weights a) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ((w.weights_nonneg a).lt_of_ne ha.symm)).ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hg.symm).resolve_left (hs i hi))).resolve_left (hs j hj)

/-- Spectral refinement forces products of distinct active density operators to vanish. -/
theorem op_mul_eq_zero_of_holevoChi_eq_shannonEntropy (e : Ensemble H ι)
    (h : e.holevoChi = e.distribution.shannonEntropy) {i j : ι} (hij : i ≠ j)
    (hi : e.weight i ≠ 0) (hj : e.weight j ≠ 0) : (e.state i).op * (e.state j).op = 0 := by
  let w := e.distribution.joint (fun i => (e.state i).spectrum)
  let v (x : ι × Fin (Module.finrank ℂ H.state)) :=
    UnitState.ofBasis (e.state x.1).eigenbasis x.2
  have hm : (ofPure w v).mix = e.mix := by
    change (flatten e.distribution (fun i => (e.state i).spectralEnsemble)).mix = _
    simp only [mix_flatten, Density.mix_spectralEnsemble]
  have hs : (ofPure w v).mix.vonNeumannEntropy = w.shannonEntropy := by
    unfold w
    rw [hm, StdSimplex.shannonEntropy_joint]
    exact sub_eq_iff_eq_add.mp h
  rw [(e.state i).op_eq_sum_eigenvalue_smul_outer, (e.state j).op_eq_sum_eigenvalue_smul_outer,
    Finset.sum_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (e.state i).eigenvalue k = 0
  · simp [hk]
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : (e.state j).eigenvalue l = 0
  · simp [hl]
  have hz := inner_eq_zero_of_vonNeumannEntropy_mix_ofPure_eq w v hs
    (i := (i, k)) (j := (j, l)) (fun he => hij (congrArg Prod.fst he))
    (mul_ne_zero hi hk) (mul_ne_zero hj hl)
  change inner ℂ ((e.state i).eigenbasis k) ((e.state j).eigenbasis l) = 0 at hz
  rw [smul_mul_assoc, mul_smul_comm, Operator.mul_outer, Operator.outer_apply, hz, zero_smul]
  ext x
  simp [Operator.outer_apply]

/-- Nielsen and Chuang, Theorem 11.10. Zero-weight states impose no support constraints. -/
theorem vonNeumannEntropy_mix_eq_iff_orthogonal (e : Ensemble H ι) :
    e.mix.vonNeumannEntropy =
      (∑ i, e.weight i * (e.state i).vonNeumannEntropy) + e.distribution.shannonEntropy ↔
      ∀ i j, i ≠ j → e.weight i ≠ 0 → e.weight j ≠ 0 →
        (e.state i).support ⟂ (e.state j).support := by
  rw [add_comm, ← sub_eq_iff_eq_add, ← holevoChi]
  constructor
  · intro h i j hij hi hj
    rw [Submodule.isOrtho_iff_le, Density.support, Density.support,
      (e.state j).positive.isSymmetric.orthogonal_range, LinearMap.range_le_ker_iff]
    exact e.op_mul_eq_zero_of_holevoChi_eq_shannonEntropy h hij.symm hj hi
  · intro h
    obtain ⟨M, hM⟩ := e.exists_perfect_of_prettyGood
      (e.probability_prettyGood_eq_one_of_orthogonal h)
    exact e.holevoChi_eq_shannonEntropy_of_perfect M hM

/-- The label entropy is reached exactly when the square-root decoder never errs. -/
theorem holevoChi_eq_shannonEntropy_iff_prettyGood (e : Ensemble H ι) :
    e.holevoChi = e.distribution.shannonEntropy ↔
      ∀ i, e.weight i ≠ 0 → e.prettyGood.probability (e.state i) (some i) = 1 := by
  constructor
  · rw [holevoChi, sub_eq_iff_eq_add, add_comm, vonNeumannEntropy_mix_eq_iff_orthogonal]
    exact e.probability_prettyGood_eq_one_of_orthogonal
  · intro h
    obtain ⟨M, hM⟩ := e.exists_perfect_of_prettyGood h
    exact e.holevoChi_eq_shannonEntropy_of_perfect M hM

/-- Saturation is equivalent to perfect recovery by some measurement on the system. -/
theorem holevoChi_eq_shannonEntropy_iff_perfect (e : Ensemble H ι) :
    e.holevoChi = e.distribution.shannonEntropy ↔
      ∃ M : POVM H ι, ∀ i, e.weight i ≠ 0 → M.probability (e.state i) i = 1 :=
  ⟨fun h => e.exists_perfect_of_prettyGood (e.holevoChi_eq_shannonEntropy_iff_prettyGood.mp h),
    fun ⟨M, hM⟩ => e.holevoChi_eq_shannonEntropy_of_perfect M hM⟩

end Ensemble

end Qudit
