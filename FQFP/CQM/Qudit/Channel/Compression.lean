/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/InnerProductSpace/QuantumDataCompression.lean, ReliablyCompressible.
ToMathlib/Analysis/InnerProductSpace/SchumacherCompression.lean, projectionReset.
ToMathlib/Analysis/InnerProductSpace/SchumacherConverse.lean, fidelity_le_of_output_projectors.
AxQM/Postulates/API/SchumacherDirect.lean, reliablyCompressible_of_vonNeumannEntropy_lt.
AxQM/Postulates/API/SchumacherConverse.lean, not_reliablyCompressible_of_lt_vonNeumannEntropy.
AxQM/NC/Ch12/Theorem12_6.lean, reliablyCompressible_iff_vonNeumannEntropy_lt.
Here the compressed memory is an actual qudit between two channels. The converse
uses the range of each composite Kraus operator and FQFP's spectral typical set.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Capacity.TypicalTests
public import FQFP.CQM.Qudit.Channel.KrausComposition
public import FQFP.CQM.Qudit.Channel.Choi
public import FQFP.CQM.Qudit.Error.Fidelity
public import FQFP.CQM.Qudit.Channel.Composite
public import FQFP.CQM.Qudit.Channel.MeasurePrepare
import FQFP.CQM.Qudit.Measurement.Dimension
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Schumacher compression of a memoryless quantum source

Nielsen and Chuang, Theorem 12.6 and equations (12.50)–(12.58).
The qubit budget is rounded down before exponentiation. Entropy is in nats.
Reliability uses squared fidelity with a purification, retaining the reference.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory DaggerCategory Filter
open scoped ComplexOrder Topology

namespace Qudit

variable {H K : Qudit} {ι : Type*} [Fintype ι]

namespace Density

/-- Entanglement fidelity of a round trip, in the squared convention. -/
def entanglementFidelity (ρ : Density H) (Φ : QuantumChannel H H) : ℝ :=
  let τ := pure ρ.purify
  (((Φ.tensor (.id H)).map τ).fidelity τ) ^ 2

private lemma expectation_purify (ρ : Density H) (A : Operator H) :
    ρ.expectationComplex A =
      inner ℂ ρ.purify.val (Operator.tensorOneHom H H A ρ.purify.val) := by
  have h := (pure ρ.purify).expectationComplex_partialTraceRight A
  rw [partialTraceRight_pure_purify, expectationComplex_pure] at h
  exact h

private lemma fidelity_sq_map_purification_eq_sum (ρ : Density H) (Φ : QuantumChannel H H)
    (ψ : UnitState (H ⊗ K)) (hψ : (pure ψ).partialTraceRight = ρ)
    (f : ι → Operator H) (hf : Φ.toSuperoperator = Superoperator.kraus f) :
    (((Φ.tensor (.id K)).map (pure ψ)).fidelity (pure ψ)) ^ 2 =
      ∑ i, ‖ρ.expectationComplex (f i)‖ ^ 2 := by
  rw [fidelity_pure_sq]
  change ((Operator.outer ψ.val ψ.val *
    Superoperator.tensor Φ.toSuperoperator (LinearMap.id : Superoperator K K)
      (Operator.outer ψ.val ψ.val)).trace).re = _
  rw [hf, Superoperator.kraus, Superoperator.tensor_sum_left, LinearMap.sum_apply,
    Finset.mul_sum, Operator.trace, map_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Superoperator.conjugate_id, ← Superoperator.conjugate_tensor,
    Superoperator.conjugate_apply]
  let T := Operator.tensorOneHom H K (f i)
  change (Operator.outer ψ.val ψ.val * (T ∘ₗ Operator.outer ψ.val ψ.val ∘ₗ T.adjoint)).trace.re = _
  rw [Operator.comp_outer_comp_adjoint]
  let w := T ψ.val
  change (Operator.outer ψ.val ψ.val * Operator.outer w w).trace.re = _
  rw [Operator.trace_mul_outer, Operator.outer_apply, inner_smul_right,
    ← inner_conj_symm, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
    ← hψ, expectationComplex_partialTraceRight, expectationComplex_pure, norm_inner_symm]
  rfl

/-- The squared root fidelity on the reference equals the Kraus trace formula.
In particular the sum is independent of the chosen Kraus representation. -/
theorem entanglementFidelity_eq_sum (ρ : Density H) (Φ : QuantumChannel H H)
    (f : ι → Operator H) (hf : Φ.toSuperoperator = Superoperator.kraus f) :
    ρ.entanglementFidelity Φ = ∑ i, ‖ρ.expectationComplex (f i)‖ ^ 2 :=
  fidelity_sq_map_purification_eq_sum ρ Φ ρ.purify ρ.partialTraceRight_pure_purify f hf

/-- Any purification computes entanglement fidelity, even on a smaller reference. -/
theorem entanglementFidelity_eq_of_purification (ρ : Density H) (Φ : QuantumChannel H H)
    (ψ : UnitState (H ⊗ K)) (hψ : (pure ψ).partialTraceRight = ρ) :
    ρ.entanglementFidelity Φ = (((Φ.tensor (.id K)).map (pure ψ)).fidelity (pure ψ)) ^ 2 := by
  obtain ⟨_, f, hf, _⟩ := Φ.exists_kraus
  rw [entanglementFidelity_eq_sum ρ Φ f hf, fidelity_sq_map_purification_eq_sum ρ Φ ψ hψ f hf]

private lemma kraus_overlap_le (ρ : Density H) (A P : Operator H)
    (hp : IsStarProjection P) (ha : P * A = A) :
    ‖ρ.expectationComplex A‖ ^ 2 ≤ ρ.expectation P * ρ.expectation (star A * A) := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (Operator.tensorOneHom H H P ρ.purify.val)
    (Operator.tensorOneHom H H A ρ.purify.val)
  rw [Operator.inner_tensorOneHom, hp.isSelfAdjoint.star_eq, ha, ← expectation_purify] at h
  simpa only [mul_pow, norm_tensorOneHom_sq, partialTraceRight_pure_purify,
    hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] using pow_le_pow_left₀ (norm_nonneg _) h 2

/-- If every subspace fitting in memory has small source weight, every encoder
and decoder using that memory have small entanglement fidelity. -/
theorem entanglementFidelity_le_of_subspaces (ρ : Density H)
    (E : QuantumChannel H K) (D : QuantumChannel K H) {b : ℝ}
    (h : ∀ P : Operator H, IsStarProjection P →
      Module.finrank ℂ (LinearMap.range P) ≤ Module.finrank ℂ K.state → ρ.expectation P ≤ b) :
    ρ.entanglementFidelity (D.comp E) ≤ b := by
  obtain ⟨m, e, he, _⟩ := E.exists_kraus
  obtain ⟨n, d, hd, _⟩ := D.exists_kraus
  let f := fun p : Fin n × Fin m => d p.1 ∘ₗ e p.2
  have hf : (D.comp E).toSuperoperator = Superoperator.kraus f := by
    change D.toSuperoperator ∘ₗ E.toSuperoperator = _
    rw [he, hd, Superoperator.kraus_comp_kraus]
  have hn := (D.comp E).tracePreserving
  rw [hf, Superoperator.isTracePreserving_kraus_iff] at hn
  rw [entanglementFidelity_eq_sum ρ _ f hf]
  calc
    _ ≤ ∑ p, b * ρ.expectation (star (f p) * f p) := by
      apply Finset.sum_le_sum
      intro p _
      let S := LinearMap.range (d p.1)
      let P : Operator H := S.starProjection.toLinearMap
      have hp : IsStarProjection P := LinearMap.isStarProjection_iff_isSymmetricProjection.mpr
        S.isSymmetricProjection_starProjection
      have ha : P * f p = f p := by
        apply LinearMap.ext
        intro x
        exact S.starProjection_eq_self_iff.mpr ⟨e p.2 x, rfl⟩
      have hr : LinearMap.range P = S := S.range_starProjection
      refine (ρ.kraus_overlap_le _ _ hp ha).trans (mul_le_mul_of_nonneg_right
        (h P hp (hr ▸ LinearMap.finrank_range_le _)) ?_)
      exact ρ.expectation_nonneg (f p).isPositive_adjoint_comp_self
    _ = b := by
      rw [← Finset.mul_sum, ← expectation_sum]
      change b * ρ.expectation (∑ p, (f p).adjoint ∘ₗ f p) = b
      rw [hn, expectation_one, mul_one]

/-- Project to the retained subspace and reset failed inputs to a state inside it.
Decoding is the inclusion. The successful Kraus branch alone gives the lower bound. -/
theorem exists_compression_of_projection (ρ : Density H) (P : Operator H)
    (hp : IsStarProjection P) (hpos : 0 < ρ.expectation P) :
    ∃ (K : Qudit) (E : QuantumChannel H K) (D : QuantumChannel K H),
      Module.finrank ℂ K.state = Module.finrank ℂ (LinearMap.range P) ∧
      ρ.expectation P ^ 2 ≤ ρ.entanglementFidelity (D.comp E) := by
  let S := LinearMap.range P
  let K := Qudit.of S
  let J : K ⟶ H := ofLinearIsometry S.subtypeₗᵢ
  have : IsIsometry J := isIsometry_ofLinearIsometry _
  have hn : Module.finrank ℂ K.state ≠ 0 := by
    intro hz
    have htr := (LinearMap.IsIdempotentElem.isProj_range P hp.isIdempotentElem).trace
    change P.trace = (Module.finrank ℂ K.state : ℂ) at htr
    have h := ρ.expectation_le_trace (LinearMap.nonneg_iff_isPositive.mp hp.nonneg)
    rw [htr, hz, Nat.cast_zero, Complex.zero_re] at h
    exact hpos.not_ge h
  obtain ⟨m, g, _, hg⟩ :=
    (QuantumChannel.replacement H (maximallyMixed K hn)).exists_kraus
  let Q := 1 - P
  let e : Option (Fin m) → H.state →ₗ[ℂ] K.state
    | none => P.rangeRestrict
    | some i => g i ∘ₗ Q
  have he : ∑ i, (e i).adjoint ∘ₗ e i = 1 := by
    have hj : (e none).adjoint ∘ₗ e none = P := by
      have ha : J.hom ∘ₗ e none = P := rfl
      have hb : (J.hom ∘ₗ e none).adjoint ∘ₗ (J.hom ∘ₗ e none) = P := by
        rw [ha, show P.adjoint = P from hp.isSelfAdjoint]
        exact hp.isIdempotentElem.eq
      rwa [LinearMap.adjoint_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc (e none) J.hom,
        hom_adjoint_comp_of_isIsometry, LinearMap.id_comp] at hb
    rw [Fintype.sum_option, hj]
    have hq : Q.adjoint = Q := hp.one_sub.isSelfAdjoint
    have hsum : ∑ i, (e (some i)).adjoint ∘ₗ e (some i) = Q := by
      change ∑ i, (g i ∘ₗ Q).adjoint ∘ₗ (g i ∘ₗ Q) = Q
      simp only [LinearMap.adjoint_comp, hq, LinearMap.comp_assoc]
      apply LinearMap.ext
      intro x
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, ← map_sum]
      have h := LinearMap.congr_fun hg (Q x)
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, one_apply_eq_self] at h
      rw [h]
      exact LinearMap.congr_fun hp.one_sub.isIdempotentElem.eq x
    rw [hsum]
    simp [Q]
  let E := QuantumChannel.ofKraus e he
  let D := QuantumChannel.ofIsometry J
  refine ⟨K, E, D, rfl, ?_⟩
  have hf : (D.comp E).toSuperoperator = Superoperator.kraus (fun i => J.hom ∘ₗ e i) := by
    change Superoperator.conjugate J.hom ∘ₗ Superoperator.kraus e = _
    apply LinearMap.ext
    intro A
    simp only [Superoperator.kraus, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
      Superoperator.conjugate_comp]
  rw [entanglementFidelity_eq_sum _ _ _ hf]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ‖ρ.expectationComplex (J.hom ∘ₗ e i)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ none))
  exact pow_le_pow_left₀ hpos.le (Complex.re_le_norm (ρ.expectationComplex P)) 2

/-- Weight of any small projection, splitting the spectral sum at the typical set. -/
theorem expectation_projection_le (ρ : Density H) (w : ℝ) (P : Operator H)
    (hp : IsStarProjection P) :
    ρ.expectation P ≤ 1 - ρ.expectation (ρ.typicalProjection w) +
      Real.exp (-ρ.vonNeumannEntropy + w) * Module.finrank ℂ (LinearMap.range P) := by
  have ht := ρ.expectation_compressed_le w hp.nonneg
  have htr := (LinearMap.IsIdempotentElem.isProj_range P hp.isIdempotentElem).trace
  rw [Operator.trace, htr, Complex.natCast_re] at ht
  refine le_trans ?_ (add_le_add le_rfl ht)
  rw [← ρ.expectation_one, ← expectation_sub, ← expectation_add]
  rw [expectation_eq_sum_eigenvalue_mul_re_inner, expectation_eq_sum_eigenvalue_mul_re_inner]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (ρ.eigenvalue_nonneg i)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp,
    LinearMap.star_eq_adjoint, inner_add_right, LinearMap.adjoint_inner_right,
    typicalProjection_apply_eigenbasis]
  split
  · simp
  · simp only [map_zero, inner_zero_left, add_zero, sub_zero]
    have h := (LinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hp.le_one)).re_inner_nonneg_right
      (ρ.eigenbasis i)
    simpa [inner_sub_right, sub_nonneg] using h

/-- At every accuracy, every sufficiently large positive block fits in the indicated
number of qubits. The memory can have any dimension up to the qubit budget. -/
def ReliablyCompressible (ρ : Density H) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (K : Qudit) (E : QuantumChannel (Qudit.tensorCopies H (n + 1)) K)
      (D : QuantumChannel K (Qudit.tensorCopies H (n + 1))),
      Module.finrank ℂ K.state ≤ 2 ^ ⌊(n + 1 : ℝ) * R⌋₊ ∧
        1 - ε ≤ (ρ.tensorCopies (n + 1)).entanglementFidelity (D.comp E)

private lemma typical_loss (ρ : Density H) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let σ := ρ.tensorCopies (n + 1)
      1 - σ.expectation (σ.typicalProjection ((n + 1 : ℝ) * δ)) < ε := by
  have hm : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun n : ℕ => ρ.entropyVariance / ((n + 1 : ℝ) * δ ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_mul_const_atTop_of_pos (sq_pos_of_pos hd)).mpr hm)
  filter_upwards [hv.eventually (gt_mem_nhds he)] with n hn
  dsimp only
  rw [expectation_typicalProjection]
  exact (ρ.one_sub_typical_weight_tensorPower_le n hd).trans_lt hn

private lemma qubit_dimension (k : ℕ) :
    ((2 ^ k : ℕ) : ℝ) = Real.exp (k * Real.log 2) := by
  rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_cast

/-- Schumacher direct coding above the source entropy (in nats). -/
theorem reliablyCompressible_of_vonNeumannEntropy_lt (ρ : Density H) {R : ℝ}
    (hr : ρ.vonNeumannEntropy < R * Real.log 2) : ρ.ReliablyCompressible R := by
  let δ := (R * Real.log 2 - ρ.vonNeumannEntropy) / 2
  have hd : 0 < δ := by unfold δ; linarith
  have hm : Tendsto (fun n : ℕ => (n + 1 : ℝ) * δ) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos hd).mpr
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  intro ε he
  filter_upwards [ρ.typical_loss hd (show 0 < min (ε / 2) 1 by positivity),
    hm.eventually (eventually_ge_atTop (Real.log 2))] with n hl hn
  let σ := ρ.tensorCopies (n + 1)
  let w := (n + 1 : ℝ) * δ
  let P := σ.typicalProjection w
  change 1 - σ.expectation P < min (ε / 2) 1 at hl
  obtain ⟨hl, hp⟩ := lt_min_iff.mp hl
  obtain ⟨K, E, D, hk, hf⟩ := σ.exists_compression_of_projection P
    (σ.isStarProjection_typicalProjection w) (by linarith)
  refine ⟨K, E, D, ?_, le_trans ?_ hf⟩
  · rw [hk]
    apply (σ.finrank_range_typicalProjection_le w).trans
    apply Nat.cast_le (α := ℝ) |>.mp
    refine (σ.card_typicalIndices_le w).trans ?_
    rw [qubit_dimension, Real.exp_le_exp, vonNeumannEntropy_tensorPower]
    have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((n + 1 : ℝ) * R))
      (show 0 < Real.log 2 by positivity)
    change Real.log 2 ≤ w at hn
    have ha : (n + 1 : ℝ) * ρ.vonNeumannEntropy + 2 * w = (n + 1 : ℝ) * R * Real.log 2 := by
      unfold w δ
      ring
    linarith
  · nlinarith [sq_nonneg (1 - σ.expectation P)]

/-- Below entropy even the best round trip through the permitted memory has
vanishing entanglement fidelity, uniformly over encoders and decoders. -/
theorem eventually_entanglementFidelity_lt (ρ : Density H) {R : ℝ}
    (hR : 0 ≤ R) (hr : R * Real.log 2 < ρ.vonNeumannEntropy) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Qudit) (E : QuantumChannel (Qudit.tensorCopies H (n + 1)) K)
      (D : QuantumChannel K (Qudit.tensorCopies H (n + 1))),
      Module.finrank ℂ K.state ≤ 2 ^ ⌊(n + 1 : ℝ) * R⌋₊ →
        (ρ.tensorCopies (n + 1)).entanglementFidelity (D.comp E) < ε := by
  let δ := (ρ.vonNeumannEntropy - R * Real.log 2) / 2
  have hd : 0 < δ := by unfold δ; linarith
  have hm : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun n : ℕ => Real.exp ((n + 1 : ℝ) * -δ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_neg (neg_neg_of_pos hd)).mpr hm)
  filter_upwards [ρ.typical_loss hd (half_pos he),
    hx.eventually (gt_mem_nhds (half_pos he))] with n hl hx'
  intro K E D hk
  let σ := ρ.tensorCopies (n + 1)
  let w := (n + 1 : ℝ) * δ
  refine lt_of_le_of_lt (σ.entanglementFidelity_le_of_subspaces E D
    (b := 1 - σ.expectation (σ.typicalProjection w) + Real.exp ((n + 1 : ℝ) * -δ)) ?_) ?_
  · intro P hp hdim
    refine (σ.expectation_projection_le w P hp).trans (add_le_add le_rfl ?_)
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hdim.trans hk))
      (Real.exp_pos _).le).trans ?_
    rw [qubit_dimension, ← Real.exp_add, Real.exp_le_exp, vonNeumannEntropy_tensorPower]
    have h := mul_le_mul_of_nonneg_right
      (Nat.floor_le (show 0 ≤ (n + 1 : ℝ) * R by positivity))
      (Real.log_nonneg (by norm_num : 1 ≤ (2 : ℝ)))
    unfold w δ
    linarith
  · exact (add_lt_add hl hx').trans_eq (add_halves ε)

/-- Schumacher converse for nonnegative qubit rates. -/
theorem not_reliablyCompressible_of_lt_vonNeumannEntropy (ρ : Density H) {R : ℝ}
    (hR : 0 ≤ R) (hr : R * Real.log 2 < ρ.vonNeumannEntropy) : ¬ρ.ReliablyCompressible R := by
  intro h
  have he : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨n, ⟨K, E, D, hk, hf⟩, hb⟩ :=
    ((h _ he).and (ρ.eventually_entanglementFidelity_lt hR hr he)).exists
  have := hb K E D hk
  linarith

/-- Nielsen and Chuang, Theorem 12.6. Neither implication settles the boundary. -/
theorem reliablyCompressible_iff_vonNeumannEntropy_lt (ρ : Density H) {R : ℝ}
    (hR : 0 ≤ R) (hne : R * Real.log 2 ≠ ρ.vonNeumannEntropy) :
    ρ.ReliablyCompressible R ↔ ρ.vonNeumannEntropy < R * Real.log 2 :=
  ⟨fun h => (hne.lt_or_gt).resolve_left fun hr =>
    ρ.not_reliablyCompressible_of_lt_vonNeumannEntropy hR hr h,
    ρ.reliablyCompressible_of_vonNeumannEntropy_lt⟩

end Density
end Qudit
