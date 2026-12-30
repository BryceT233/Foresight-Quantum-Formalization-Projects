/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Query.Exact
import FQFP.QuantumProgram.Query.Grover
import FQFP.QuantumProgram.Query.LowerBound
import FQFP.QuantumProgram.Query.ZeroError

/-! # Independent search and query statements for Nielsen and Chuang, Chapter 6 -/

open Qudit QuantumProgram.Query Real
open scoped InnerProductSpace

namespace FQFP.Audit

variable {H : Qudit} {ι W : Type} [Fintype ι] [Fintype W]

/-- With initial success probability p, the reflection pair gives the full odd-angle law. -/
theorem amplification (ψ : UnitState H) (S : Submodule ℂ H.state) (k : ℕ) :
    let p := (POVM.ofSubmodule S).probability (Density.pure ψ) true
    (POVM.ofSubmodule S).probability (Density.pure
      (run ψ (fun _ => (ℂ ∙ ψ.val).reflection) Sᗮ.reflection k)) true =
        sin ((2 * k + 1) * arcsin √p) ^ 2 := by
  have hp : (POVM.ofSubmodule S).probability (Density.pure ψ) true =
      ‖S.starProjection ψ.val‖ ^ 2 := by
    simpa [run, sin_angle] using amplification_probability ψ S 0
  dsimp only
  rw [hp, sqrt_sq (norm_nonneg _)]
  exact amplification_probability ψ S k

/-- In bad/good order the matrix acts on every complex column in the search plane. -/
theorem groverRotation (ψ : UnitState H) (S : Submodule ℂ H.state)
    (hb : Sᗮ.starProjection ψ.val ≠ 0) (hg : S.starProjection ψ.val ≠ 0) :
    let e := ![NormedSpace.normalize (Sᗮ.starProjection ψ.val),
      NormedSpace.normalize (S.starProjection ψ.val)]
    let v (z : Fin 2 → ℂ) := z 0 • e 0 + z 1 • e 1
    let a := 2 * arcsin ‖S.starProjection ψ.val‖
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![cos a, -sin a; sin a, cos a]
    Orthonormal ℂ e ∧ ∀ z, (ℂ ∙ ψ.val).reflection (Sᗮ.reflection (v z)) = v (R.mulVec z) :=
  ⟨orthonormal_directions ψ S hb hg, rotation_matrix ψ S⟩

/-- Exercise 6.4. The number of queries is fixed before the marked set is known. -/
theorem groverUpper [Nonempty ι] (b : OrthonormalBasis ι ℂ H.state)
    (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ Fintype.card ι) :
    ∃ k : ℕ, (k : ℝ) ≤ π / 4 * √((Fintype.card ι : ℝ) / m) ∧
      ∀ s : Finset ι, s.card = m →
        1 / 2 ≤ ∑ i ∈ s, (POVM.ofBasis b).probability (Density.pure
          (run (uniform b) (fun _ => diffusion (uniform b)) (marked b s)ᗮ.reflection k)) i :=
  ⟨_, grover_success b hm hmn⟩

/-- Exercise 6.17. Compare the same success criterion against arbitrary fixed schedules. -/
theorem groverLower (b : OrthonormalBasis ι ℂ H.state) (m k : ℕ)
    (hm : 1 ≤ m) (hmn : m ≤ Fintype.card ι) (ψ : UnitState H)
    (U : ℕ → H.state ≃ₗᵢ[ℂ] H.state)
    (h : ∀ s : Finset ι, s.card = m → 1 / 2 ≤ ∑ i ∈ s,
      (POVM.ofBasis b).probability (Density.pure (run ψ U (marked b s)ᗮ.reflection k)) i) :
    (√((Fintype.card ι : ℝ) / (2 * m)) - 1) / 2 ≤ (k : ℝ) := by
  rw [show (Fintype.card ι : ℝ) / (2 * m) = 1 / 2 * Fintype.card ι / m by ring]
  exact search_lower_bound b ψ U hm hmn k (by norm_num) h

/-- Averaging over all marked sets of a given size also gives a query lower bound. -/
theorem groverAverage (b : OrthonormalBasis ι ℂ H.state) (m k : ℕ)
    (hm : 1 ≤ m) (hmn : m ≤ Fintype.card ι) (ψ : UnitState H)
    (U : ℕ → H.state ≃ₗᵢ[ℂ] H.state) (p : ℝ) (hp : 0 ≤ p)
    (h : ((Fintype.card ι).choose m : ℝ) * p ≤
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard m, ∑ i ∈ s,
        (POVM.ofBasis b).probability (Density.pure (run ψ U (marked b s)ᗮ.reflection k)) i) :
    (√(p * Fintype.card ι / m) - 1) / 2 ≤ (k : ℝ) :=
  search_lower_bound_of_average b ψ U hm hmn k hp h

/-- Exercise 6.16 with the original singleton-input success premise. -/
theorem singletonAverage (b : OrthonormalBasis ι ℂ H.state) (k : ℕ)
    (ψ : UnitState H) (U : ℕ → H.state ≃ₗᵢ[ℂ] H.state) (hn : 21 ≤ Fintype.card ι)
    (h : (Fintype.card ι : ℝ) / 2 ≤ ∑ i,
      (POVM.ofBasis b).probability (Density.pure (run ψ U (marked b {i})ᗮ.reflection k)) i) :
    √(Fintype.card ι) / 8 ≤ (k : ℝ) := by
  have hh := search_lower_bound_of_average b ψ U (m := 1) (by decide)
    (by lia) k (p := 1 / 2) (by norm_num) (by
      simpa [Finset.powersetCard_one, div_eq_mul_inv, phaseOracle] using h)
  have hc : (21 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have ht : 4 ≤ √(Fintype.card ι) := by
    rw [le_sqrt (by norm_num) (by positivity)]
    linarith
  have hs : √(Fintype.card ι) / 2 ≤ √(1 / 2 * (Fintype.card ι : ℝ) / 1) := by
    rw [le_sqrt (by positivity) (by positivity), div_pow, sq_sqrt (by positivity)]
    linarith
  linarith

/-- Equal-duration projector evolutions land exactly on the normalized target. -/
theorem matchedSearch (ψ : UnitState H) (S : Submodule ℂ H.state)
    (h : S.starProjection ψ.val ≠ 0) :
    ∃ (k : ℕ) (t : ℝ), 0 < t ∧ t ≤ π ∧ 1 ≤ k ∧
      (k : ℝ) < π / (4 * ‖S.starProjection ψ.val‖) + 1 ∧
      ∃ g : UnitState H, g.val = NormedSpace.normalize (S.starProjection ψ.val) ∧
        (Density.pure ψ).evolve ((projectorPhase (ℂ ∙ ψ.val) t * projectorPhase S t) ^ k) =
          Density.pure g :=
  exact_search ψ S h

/-- Exercise 6.11. The continuous search uses the whole marked projector. -/
theorem continuousSearch [Nonempty ι] (b : OrthonormalBasis ι ℂ H.state)
    (s : Finset ι) (hs : 0 < s.card) :
    let t := π / 2 * √((Fintype.card ι : ℝ) / s.card)
    let K := searchHamiltonian (uniform b) (marked b s)
    ∑ i ∈ s, (POVM.ofBasis b).probability
      ((Density.pure (uniform b)).evolve (hamiltonianRotation K t)) i = 1 := by
  dsimp only [Density.evolve]
  rw [Density.map_pure]
  exact continuous_search b s (Finset.card_pos.mp hs)

/-- Exercise 6.11 with the rank-one projector and a fully specified target ray. -/
theorem continuousTarget [Nonempty ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ H.state)
    (s : Finset ι) (hs : 0 < s.card) :
    ∃ g : UnitState H, (∀ i, inner ℂ (b i) g.val =
        if i ∈ s then (√(s.card) : ℂ)⁻¹ else 0) ∧
      (Density.pure (uniform b)).evolve (hamiltonianRotation
        (searchHamiltonian (uniform b) (ℂ ∙ g.val)) (π / 2 * √((Fintype.card ι : ℝ) / s.card))) =
          Density.pure g := by
  have h := Finset.card_pos.mp hs
  refine ⟨solution b s h, solution_amplitude b s h, ?_⟩
  rw [Density.evolve, Density.map_pure]
  exact (congrArg Density.pure (continuousRun_eq_rankOne b s h _).symm).trans
    (continuous_solution b s h)

/-- The direct coupling exchanges the two directions up to a global phase. -/
theorem directCoupling (ψ g : UnitState H) (a : ℝ) (h : inner ℂ ψ.val g.val = (a : ℂ)) :
    ∃ K : selfAdjoint (Operator H),
      K.val = Operator.outer ψ.val g.val + Operator.outer g.val ψ.val ∧
      (Density.pure ψ).evolve (hamiltonianRotation K (π / 2)) = Density.pure g :=
  ⟨coupling ψ g, rfl, coupling_transfer ψ g h⟩

variable (b : OrthonormalBasis (ι × Bool × W) ℂ H.state) (ψ : UnitState H)
  (U : ℕ → H.state ≃ₗᵢ[ℂ] H.state) (k : ℕ) (A : Finset (ι × Bool × W))

/-- Section 6.7. Complex amplitudes grow in degree by at most one per bit query. -/
theorem queryAmplitude (j : ι × Bool × W) :
    ∃ p : MvPolynomial ι ℂ, p.totalDegree ≤ k ∧ ∀ x : ι → Bool,
      MvPolynomial.eval (fun i => if x i then 1 else 0) p =
        inner ℂ (b j) (run ψ U (bitOracle b x) k).val :=
  complex_amplitude_polynomial b ψ U k j

/-- Section 6.7. A single multilinear polynomial fits every input and has degree at most 2k. -/
theorem queryDegree :
    ∃ p ∈ MvPolynomial.restrictDegree ι ℝ 1, p.totalDegree ≤ 2 * k ∧
      ∀ x : ι → Bool, MvPolynomial.eval (fun i => if x i then 1 else 0) p =
        ∑ j ∈ A, (POVM.ofBasis b).probability (Density.pure (run ψ U (bitOracle b x) k)) j := by
  have he (x : ι → Bool) : (fun i => if x i then (1 : ℝ) else 0) = TauCeti.bit x :=
    funext fun _ => (TauCeti.bit_def _ _).symm
  simp_rw [he]
  exact probability_polynomial b ψ U k A

/-- Exercise 6.20. No false zero answers and success above one half at the origin. -/
theorem zeroErrorOR
    (hn : ∀ x : ι → Bool, (∃ i, x i = true) →
      (∑ j ∈ A, (POVM.ofBasis b).probability (Density.pure (run ψ U (bitOracle b x) k)) j) = 0)
    (hz : 1 / 2 < ∑ j ∈ A, (POVM.ofBasis b).probability
      (Density.pure (run ψ U (bitOracle b (fun _ => false)) k)) j) :
    Fintype.card ι ≤ k :=
  zeroError_or b ψ U k A hn (lt_trans (by norm_num) hz)

end FQFP.Audit
