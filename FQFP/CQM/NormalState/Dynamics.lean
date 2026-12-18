/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.NormalState.Compression

/-!
# Strong convergence and simulation on different Hilbert spaces

Applying an approximation to a fixed trace-class input converts uniformly bounded strong
convergence into trace-norm convergence. The comparison for isometries also works between
different spaces and controls the entire distribution of a finite measurement.
-/

public section

open Filter ContinuousLinearMap TauCeti
open scoped ENNReal NNReal Topology InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

namespace ContinuousLinearMap

/-- A two-sided error bound that only tests the defect on the image of the input
operator and its adjoint. -/
theorem nuclearENorm_conjugate_sub_le (A B : H →L[ℂ] K) (X : H →L[ℂ] H) :
    (A ∘L X ∘L A† - B ∘L X ∘L B†).nuclearENorm ≤
      ((A - B) ∘L X).nuclearENorm * ‖A‖ₑ + ‖B‖ₑ * ((A - B) ∘L X†).nuclearENorm := by
  have he : A ∘L X ∘L A† - B ∘L X ∘L B† =
      ((A - B) ∘L X) ∘L A† + B ∘L ((A - B) ∘L X†)† := by
    rw [adjoint_comp, adjoint_adjoint, map_sub, comp_assoc, sub_comp, comp_sub, comp_sub]
    abel
  rw [he]
  refine (nuclearENorm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [schattenGauge_one, ← ofReal_norm, LinearIsometryEquiv.norm_map] using
      schattenGauge_comp_le_right 1 ((A - B) ∘L X) (adjoint A)
  · simpa only [schattenGauge_one, nuclearENorm_adjoint] using
      schattenGauge_comp_le_left 1 B (adjoint ((A - B) ∘L X†))

/-- Strong convergence on vectors suffices for convergence on any trace-class input.
No convergence of adjoints is required. -/
theorem tendsto_nuclearENorm_conjugate_sub {ι : Type*} {l : Filter ι}
    {A : ι → H →L[ℂ] K} {B : H →L[ℂ] K} {C : ℝ≥0} (ha : ∀ i, ‖A i‖₊ ≤ C)
    (h : ∀ x, Tendsto (fun i => A i x) l (𝓝 (B x))) {X : H →L[ℂ] H}
    (hx : X.nuclearENorm ≠ ∞) :
    Tendsto (fun i => (A i ∘L X ∘L (A i)† - B ∘L X ∘L B†).nuclearENorm) l (𝓝 0) := by
  have aux (Y : H →L[ℂ] H) (hy : Y.nuclearENorm ≠ ∞) :
      Tendsto (fun i => ((A i - B) ∘L Y).nuclearENorm) l (𝓝 0) := by
    simp only [← schattenGauge_one]
    refine tendsto_schattenGauge_comp_of_tendsto_apply 1 (X := Y) (A := fun i => A i - B)
      (C := C + ‖B‖₊) ?_ ?_ ?_
    · rwa [schattenGauge_one, lt_top_iff_ne_top]
    · exact fun i => (nnNorm_sub_le _ _).trans (add_le_add (ha i) le_rfl)
    · intro x
      simpa using (h x).sub (tendsto_const_nhds (x := B x))
  have hb := (ENNReal.Tendsto.mul_const (b := (C : ℝ≥0∞)) (aux X hx)
    (Or.inr ENNReal.coe_ne_top)).add
    (ENNReal.Tendsto.const_mul (aux (adjoint X) (by rwa [nuclearENorm_adjoint])) (Or.inr
      (show ‖B‖ₑ ≠ ∞ from eNorm_ne_top)))
  simp only [zero_mul, mul_zero, add_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => bot_le) fun i => (nuclearENorm_conjugate_sub_le _ _ _).trans ?_
  exact add_le_add (mul_le_mul_right (by rw [eNorm_eq_nnNorm]; exact_mod_cast ha i) _) le_rfl

end ContinuousLinearMap

namespace NormalState

/-- Successive isometric embeddings compose on states. -/
theorem map_comp {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (ρ : NormalState H) (V : K →ₗᵢ[ℂ] G) (U : H →ₗᵢ[ℂ] K) :
    ρ.map (V.comp U) = (ρ.map U).map V := by
  apply NormalState.ext
  change (V.toContinuousLinearMap ∘L U.toContinuousLinearMap) ∘L ρ.op ∘L
    (V.toContinuousLinearMap ∘L U.toContinuousLinearMap)† = _
  rw [adjoint_comp]
  rfl

/-- Strong convergence of isometries implies convergence of evolved density operators. -/
theorem tendsto_traceDistance_map {ι : Type*} {l : Filter ι} {U : ι → H →ₗᵢ[ℂ] K}
    {V : H →ₗᵢ[ℂ] K} (ρ : NormalState H) (h : ∀ x, Tendsto (fun i => U i x) l (𝓝 (V x))) :
    Tendsto (fun i => (ρ.map (U i)).traceDistance (ρ.map V)) l (𝓝 0) := by
  have ht := tendsto_nuclearENorm_conjugate_sub (A := fun i => (U i).toContinuousLinearMap)
    (B := V.toContinuousLinearMap) (C := 1)
    (fun i => by exact_mod_cast (U i).norm_toContinuousLinearMap_le) h
    (finite_norm ρ.traceClass_mem)
  simpa only [Function.comp_def, ENNReal.toReal_zero, zero_div, traceDistance, map] using
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).div_const 2

/-- Changing the isometry costs at most the operator norm of the change. -/
theorem traceDistance_map_le (ρ : NormalState H) (U V : H →ₗᵢ[ℂ] K) :
    (ρ.map U).traceDistance (ρ.map V) ≤ ‖U.toContinuousLinearMap - V.toContinuousLinearMap‖ := by
  have hn : ρ.op.nuclearENorm = 1 := by
    rw [← ENNReal.ofReal_toReal (finite_norm ρ.traceClass_mem), ρ.norm_one, ENNReal.ofReal_one]
  have hi (W : H →ₗᵢ[ℂ] K) : ‖W.toContinuousLinearMap‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr W.norm_toContinuousLinearMap_le
  let D := U.toContinuousLinearMap - V.toContinuousLinearMap
  have hd : (D ∘L ρ.op).nuclearENorm ≤ ‖D‖ₑ := by
    simpa only [schattenGauge_one, hn, mul_one] using schattenGauge_comp_le_left 1 D ρ.op
  have h := nuclearENorm_conjugate_sub_le U.toContinuousLinearMap V.toContinuousLinearMap ρ.op
  rw [ρ.positive.isSelfAdjoint.adjoint_eq] at h
  have hh := h.trans (add_le_add ((mul_le_of_le_one_right' (hi U)).trans hd)
    ((mul_le_of_le_one_left' (hi V)).trans hd))
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨eNorm_ne_top, eNorm_ne_top⟩) hh
  rw [ENNReal.toReal_add eNorm_ne_top eNorm_ne_top, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg _)] at hr
  unfold traceDistance
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by rw [mul_two]; exact hr)

omit [CompleteSpace H] [CompleteSpace K] in
/-- Compare an exact and an encoded evolution on a vector. -/
theorem norm_evolve_sub_le (J : K →ₗᵢ[ℂ] H) (U : H →ₗᵢ[ℂ] H) (V : K →ₗᵢ[ℂ] K)
    (x : H) (y : K) :
    ‖U x - J (V y)‖ ≤ ‖x - J y‖ + ‖U (J y) - J (V y)‖ := by
  simpa only [← map_sub, U.norm_map] using norm_sub_le_norm_sub_add_norm_sub (U x) (U (J y))
    (J (V y))

/-- The state preparation error and the intertwining defect add with unit coefficients. -/
theorem traceDistance_evolve_le (ρ : NormalState H) (σ : NormalState K) (J : K →ₗᵢ[ℂ] H)
    (U : H →ₗᵢ[ℂ] H) (V : K →ₗᵢ[ℂ] K) :
    (ρ.map U).traceDistance ((σ.map V).map J) ≤ ρ.traceDistance (σ.map J) +
      ‖(U.comp J).toContinuousLinearMap - (J.comp V).toContinuousLinearMap‖ := by
  refine (traceDistance_triangle _ ((σ.map J).map U) _).trans ?_
  rw [traceDistance_map, ← map_comp, ← map_comp]
  exact add_le_add le_rfl (σ.traceDistance_map_le _ _)

/-- A measurement discrepancy on the encoded space is paid only once. -/
theorem abs_expectation_map_sub_le (σ : NormalState K) (J : K →ₗᵢ[ℂ] H)
    (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    |(σ.map J).expectation A - σ.expectation B| ≤
      ‖adjoint J.toContinuousLinearMap ∘L A ∘L J.toContinuousLinearMap - B‖ := by
  rw [expectation_map, ← expectation_sub]
  exact (Complex.abs_re_le_norm _).trans
    ((norm_trace_comp_le_of_mem _ σ.traceClass_mem).trans_eq (by rw [σ.norm_one, mul_one]))

/-- Compare arbitrary finite measurements after encoding. -/
theorem measurement_error_le {ι : Type*} [Fintype ι] (ρ : NormalState H) (σ : NormalState K)
    (J : K →ₗᵢ[ℂ] H) (M : POVM H ι) (N : POVM K ι) :
    (∑ i, |M.probability ρ i - N.probability σ i|) / 2 ≤ ρ.traceDistance (σ.map J) +
      (∑ i, ‖adjoint J.toContinuousLinearMap ∘L M.effect i ∘L J.toContinuousLinearMap -
        N.effect i‖) / 2 := by
  refine le_trans ?_ (add_le_add (M.sum_abs_probability_sub_div_two_le_traceDistance ρ
    (σ.map J)) le_rfl)
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  exact (abs_sub_le _ (M.probability (σ.map J) i) _).trans
    (add_le_add le_rfl (σ.abs_expectation_map_sub_le J _ _))

/-- End-to-end bound with separate preparation, spatial, time-stepping, circuit and
measurement terms. The isometries V, W and C represent the three discrete evolutions. -/
theorem simulation_error_le {ι : Type*} [Fintype ι] (ρ : NormalState H) (σ : NormalState K)
    (J : K →ₗᵢ[ℂ] H) (U : H →ₗᵢ[ℂ] H) (V W C : K →ₗᵢ[ℂ] K) (M : POVM H ι) (N : POVM K ι) :
    (∑ i, |M.probability (ρ.map U) i - N.probability (σ.map C) i|) / 2 ≤
      ρ.traceDistance (σ.map J) +
      ‖(U.comp J).toContinuousLinearMap - (J.comp V).toContinuousLinearMap‖ +
      ‖V.toContinuousLinearMap - W.toContinuousLinearMap‖ +
      ‖W.toContinuousLinearMap - C.toContinuousLinearMap‖ +
      (∑ i, ‖adjoint J.toContinuousLinearMap ∘L M.effect i ∘L J.toContinuousLinearMap -
        N.effect i‖) / 2 := by
  refine (measurement_error_le _ _ J M N).trans (add_le_add ?_ le_rfl)
  refine (traceDistance_triangle _ ((σ.map W).map J) _).trans (add_le_add ?_ ?_)
  · refine (traceDistance_triangle _ ((σ.map V).map J) _).trans
      (add_le_add (ρ.traceDistance_evolve_le σ J U V) ?_)
    rw [traceDistance_map]
    exact σ.traceDistance_map_le _ _
  · rw [traceDistance_map]
    exact σ.traceDistance_map_le _ _

section Restriction

variable (S : Submodule ℂ H) [S.HasOrthogonalProjection] (U : H →ₗᵢ[ℂ] H)
  (hc : Commute S.starProjection U.toContinuousLinearMap)

/-- Restrict an evolution to a reducing subspace. -/
def restrictEvolution (hc : Commute S.starProjection U.toContinuousLinearMap) :
    S →ₗᵢ[ℂ] S where
  toLinearMap := (U.toLinearMap.comp S.subtype).codRestrict S fun x => by
    apply Submodule.starProjection_eq_self_iff.mp
    change S.starProjection (U.toContinuousLinearMap x) = U.toContinuousLinearMap x
    have h := DFunLike.congr_fun hc.eq (x : H)
    simpa only [mul_apply_eq_comp, comp_apply,
      Submodule.starProjection_eq_self_iff.mpr x.property] using h
  norm_map' x := U.norm_map (x : H)

/-- Evolving the compressed input inside a reducing subspace preserves the initial
compression error exactly, even for a nonstationary input. -/
theorem traceDistance_evolve_compress_eq [CompleteSpace S] (ρ : NormalState H)
    (hp : 0 < ρ.retained S) :
    (ρ.map U).traceDistance
      (((ρ.compress S hp).map (restrictEvolution S U hc)).map S.subtypeₗᵢ) =
        ρ.traceDistance (ρ.truncate S hp) := by
  have he : S.subtypeₗᵢ.comp (restrictEvolution S U hc) = U.comp S.subtypeₗᵢ := rfl
  rw [← map_comp, he, map_comp, map_compress, traceDistance_map]

end Restriction

end NormalState
