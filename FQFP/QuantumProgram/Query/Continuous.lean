/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/ContinuousSearchHamiltonian.lean: searchHamiltonian and
searchHamiltonian_propagator_op_apply become searchHamiltonian and continuous_orbit.
Observable.propagator_op_apply_of_two_state_eigen also supplies the argument for
two_state_orbit and rankOne_search_orbit. AxQM/Postulates/API/CouplingHamiltonian.lean:
couplingHamiltonian and couplingHamiltonian_reaches_target become coupling and
coupling_transfer (AxQM/NC/Ch6/Exercise6_12.lean, part 1).
AxQM/NC/Ch6/Exercise6_11.lean: searchHamiltonianMSolution_measure_yields_solution becomes
continuous_search. searchHamiltonianMSolution_reaches_solution corresponds to
continuous_solution and continuousRun_eq_rankOne, with coordinates in solution_amplitude.
The oracle term projects onto the entire marked subspace, agreeing
with the rank-one target projector on the orbit. We use FQFP's hamiltonianRotation.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Query.Amplification
public import FQFP.CQM.Qudit.Error.UnitaryEvolution
import FQFP.CQM.Qudit.State.Spectral.EnergyProjection
import FQFP.CQM.Qudit.State.Pure

/-! # Continuous-time search (Nielsen and Chuang, §6.2, Eqs. 6.23–6.24 and Exercise 6.11)

Both terms have coefficient one and ℏ = 1. The elapsed time is for the exact Hamiltonian,
without a discretization or a gate simulation assumption.
-/

@[expose] public noncomputable section

open Qudit Complex

namespace QuantumProgram.Query

variable {H : Qudit} (ψ : UnitState H) (S : Submodule ℂ H.state)

/-- The marked projector plus the projector onto the preparation. -/
def searchHamiltonian : selfAdjoint (Operator H) :=
  ⟨S.starProjection.toLinearMap + Operator.outer ψ.val ψ.val,
    (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp
      (S.starProjection_isSymmetric.add (Operator.isPositive_outer ψ.val).isSymmetric)⟩

/-- Exact state at time t for an arbitrary target subspace. -/
def continuousRun (t : ℝ) : UnitState H :=
  UnitState.map (unitaryHom (hamiltonianRotation (searchHamiltonian ψ S) t)) ψ

/-- Evolution on an invariant pair with equal diagonal entries. The two directions
need not be orthogonal. Their sum and difference diagonalize the Hamiltonian. -/
theorem two_state_orbit (K : selfAdjoint (Operator H)) (g : H.state) (c a t : ℝ)
    (hp : K.val ψ.val = (c : ℂ) • ψ.val + (a : ℂ) • g)
    (hg : K.val g = (c : ℂ) • g + (a : ℂ) • ψ.val) :
    (hamiltonianRotation K t).val ψ.val = exp (-((c * t : ℝ) : ℂ) * I) •
      ((Real.cos (a * t) : ℂ) • ψ.val - (I * Real.sin (a * t)) • g) := by
  let z := -(t : ℂ) * I
  let phase := -((c * t : ℝ) : ℂ) * I
  have ep := Operator.exp_apply_of_eigenvector (T := z • K.val)
    (v := ψ.val + g) (z := phase + (-(a * t : ℝ) : ℂ) * I) (by
      rw [LinearMap.smul_apply, map_add, hp, hg]
      unfold z phase
      push_cast
      module)
  have em := Operator.exp_apply_of_eigenvector (T := z • K.val)
    (v := ψ.val - g) (z := phase + ((a * t : ℝ) : ℂ) * I) (by
      rw [LinearMap.smul_apply, map_sub, hp, hg]
      unfold z phase
      push_cast
      module)
  rw [exp_add, exp_mul_I (-((a * t : ℝ) : ℂ)), Complex.cos_neg, Complex.sin_neg,
    ← ofReal_cos, ← ofReal_sin] at ep
  rw [exp_add, exp_mul_I ((a * t : ℝ) : ℂ), ← ofReal_cos, ← ofReal_sin] at em
  change (hamiltonianRotation K t).val ψ.val = exp phase •
    ((Real.cos (a * t) : ℂ) • ψ.val - (I * Real.sin (a * t)) • g)
  rw [hamiltonianRotation_val, hamiltonianGenerator, ← Complex.coe_smul, smul_smul,
    mul_neg, ← neg_mul]
  apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
  change (2 : ℂ) • NormedSpace.exp (z • K.val) ψ.val = (2 : ℂ) • exp phase •
    ((Real.cos (a * t) : ℂ) • ψ.val - (I * Real.sin (a * t)) • g)
  rw [← map_smul, two_smul ℂ ψ.val, show ψ.val + ψ.val = (ψ.val + g) + (ψ.val - g) by abel,
    map_add, ep, em]
  module

private theorem pure_eq_of_orbit (g v : UnitState H) (phase a t : ℝ)
    (ht : a * t = Real.pi / 2)
    (hv : v.val = exp (-(phase : ℂ) * I) •
      ((Real.cos (a * t) : ℂ) • ψ.val - (I * Real.sin (a * t)) • g.val)) :
    Density.pure v = Density.pure g := by
  apply (Density.pure_eq_pure_iff _ _).mpr
  refine ⟨exp (-(phase : ℂ) * I) * -I, ?_, ?_⟩
  · rw [norm_mul, norm_neg, norm_I, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]
  · rw [hv, ht, Real.cos_pi_div_two, Real.sin_pi_div_two,
      ofReal_zero, ofReal_one, zero_smul, zero_sub, mul_one, mul_smul, neg_smul]

/-- At a quarter period the global phase disappears from the output density. -/
theorem two_state_transfer (K : selfAdjoint (Operator H)) (g : UnitState H) (c a t : ℝ)
    (hp : K.val ψ.val = (c : ℂ) • ψ.val + (a : ℂ) • g.val)
    (hg : K.val g.val = (c : ℂ) • g.val + (a : ℂ) • ψ.val)
    (ht : a * t = Real.pi / 2) :
    (Density.pure ψ).evolve (hamiltonianRotation K t) = Density.pure g := by
  rw [Density.evolve, Density.map_pure]
  exact pure_eq_of_orbit ψ g _ (c * t) a t ht (two_state_orbit ψ K _ c a t hp hg)

/-- Diagonalize on the sum and difference of the initial and target directions.
The formula also covers an initial state orthogonal to the target. -/
theorem continuous_orbit (t : ℝ) :
    (continuousRun ψ S t).val = exp (-(t : ℂ) * I) •
      ((Real.cos (‖S.starProjection ψ.val‖ * t) : ℂ) • ψ.val -
        (I * Real.sin (‖S.starProjection ψ.val‖ * t)) • direction ψ S) := by
  let a := ‖S.starProjection ψ.val‖
  let g := direction ψ S
  let K := searchHamiltonian ψ S
  have hp : K.val ψ.val = ψ.val + (a : ℂ) • g := by
    change S.starProjection ψ.val + inner ℂ ψ.val ψ.val • ψ.val = _
    rw [ψ.inner_self, one_smul, add_comm, Complex.coe_smul]
    exact congrArg (ψ.val + ·) (NormedSpace.norm_smul_normalize _).symm
  have hg : K.val g = g + (a : ℂ) • ψ.val := by
    change S.starProjection g + inner ℂ ψ.val g • ψ.val = _
    rw [Submodule.starProjection_eq_self_iff.mpr (direction_mem ψ S), inner_direction]
  simpa only [one_mul] using! two_state_orbit ψ K g 1 a t
    (by simpa only [ofReal_one, one_smul] using hp)
    (by simpa only [ofReal_one, one_smul] using hg)

/-- The original rank-one search Hamiltonian for an arbitrary real overlap. -/
theorem rankOne_search_orbit (g : UnitState H) {a : ℝ}
    (h : inner ℂ ψ.val g.val = (a : ℂ)) (t : ℝ) :
    (continuousRun ψ (ℂ ∙ g.val) t).val =
      exp (-(t : ℂ) * I) • ((Real.cos (a * t) : ℂ) • ψ.val -
        (I * Real.sin (a * t)) • g.val) := by
  have h' : inner ℂ g.val ψ.val = (a : ℂ) := by rw [← inner_conj_symm, h, conj_ofReal]
  simpa only [one_mul] using! two_state_orbit ψ (searchHamiltonian ψ (ℂ ∙ g.val)) g.val 1 a t
    (by
      change (ℂ ∙ g.val).starProjection ψ.val + inner ℂ ψ.val ψ.val • ψ.val = _
      rw [Submodule.starProjection_unit_singleton ℂ g.norm_eq_one, h', ψ.inner_self,
        ofReal_one, add_comm])
    (by
      change (ℂ ∙ g.val).starProjection g.val + inner ℂ ψ.val g.val • ψ.val = _
      rw [Submodule.starProjection_unit_singleton ℂ g.norm_eq_one, g.inner_self, h, ofReal_one])

/-- Direct coupling between a target and the preparation, as in Exercise 6.12. -/
def coupling (g : UnitState H) : selfAdjoint (Operator H) :=
  ⟨Operator.outer ψ.val g.val + Operator.outer g.val ψ.val, by
    change (Operator.outer ψ.val g.val + Operator.outer g.val ψ.val).adjoint = _
    rw [map_add, Operator.adjoint_outer, Operator.adjoint_outer, add_comm]⟩

/-- The coupling transfers the state in constant physical time for every real overlap.
This time does not measure the oracle cost of simulating the coupling. -/
theorem coupling_transfer (g : UnitState H) {a : ℝ} (h : inner ℂ ψ.val g.val = (a : ℂ)) :
    (Density.pure ψ).evolve (hamiltonianRotation (coupling ψ g) (Real.pi / 2)) =
      Density.pure g := by
  apply two_state_transfer ψ _ g a 1 _ _ _ (one_mul _)
  · change inner ℂ g.val ψ.val • ψ.val + inner ℂ ψ.val ψ.val • g.val = _
    rw [← inner_conj_symm, h, conj_ofReal, ψ.inner_self, ofReal_one]
  · change inner ℂ g.val g.val • ψ.val + inner ℂ ψ.val g.val • g.val = _
    rw [g.inner_self, h, ofReal_one, add_comm]

variable {ι : Type} [Fintype ι] [Nonempty ι] (b : OrthonormalBasis ι ℂ H.state)
  (s : Finset ι) (hs : s.Nonempty)

include hs in
/-- A nonempty set captures a nonzero component of the uniform preparation. -/
theorem uniform_projection_ne_zero : (marked b s).starProjection (uniform b).val ≠ 0 := by
  intro hz
  have hw := uniform_weight b s
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hw
  have := Finset.card_pos.mpr hs
  exact (ne_of_lt (by positivity)) hw

/-- Uniform superposition over just the marked labels, with positive coefficients. -/
def solution (hs : s.Nonempty) : UnitState H :=
  ⟨direction (uniform b) (marked b s), (state.normalized_iff_norm_eq_one _).mpr
    (NormedSpace.norm_normalize (uniform_projection_ne_zero b s hs))⟩

/-- The selected direction has the same positive amplitude at every solution. -/
theorem solution_amplitude [DecidableEq ι] (i : ι) :
    inner ℂ (b i) (solution b s hs).val =
      if i ∈ s then (Real.sqrt s.card : ℂ)⁻¹ else 0 := by
  change inner ℂ (b i) (NormedSpace.normalize ((marked b s).starProjection (uniform b).val)) = _
  rw [NormedSpace.normalize, ← Complex.coe_smul, inner_smul_right,
    ← Submodule.inner_starProjection_left_eq_right, project_basis]
  split
  · rw [uniform_amplitude, ← Real.sqrt_sq (norm_nonneg _), uniform_weight,
      Real.sqrt_div (by positivity), ofReal_inv, ofReal_div]
    have hn : (Real.sqrt (Fintype.card ι) : ℂ) ≠ 0 := by positivity
    rw [inv_div, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hn, one_mul]
  · rw [inner_zero_left, mul_zero]

/-- On uniform input the full projector and rank-one search agree at every time. -/
theorem continuousRun_eq_rankOne (t : ℝ) :
    continuousRun (uniform b) (marked b s) t =
      continuousRun (uniform b) (ℂ ∙ (solution b s hs).val) t := by
  apply Subtype.ext
  exact (continuous_orbit _ _ t).trans
    (rankOne_search_orbit _ (solution b s hs) (inner_direction _ _) t).symm

/-- At the search time the output is the coherent uniform solution up to global phase. -/
theorem continuous_solution :
    Density.pure (continuousRun (uniform b) (marked b s)
      (Real.pi / 2 * Real.sqrt ((Fintype.card ι : ℝ) / s.card))) =
        Density.pure (solution b s hs) := by
  let t := Real.pi / 2 * Real.sqrt ((Fintype.card ι : ℝ) / s.card)
  let S := marked b s
  have hcard := Finset.card_pos.mpr hs
  have ha : ‖S.starProjection (uniform b).val‖ * t = Real.pi / 2 := by
    have hw := uniform_weight b s
    rw [← Real.sqrt_sq (norm_nonneg _), hw]
    unfold t
    rw [mul_left_comm, ← Real.sqrt_mul (by positivity),
      show (s.card : ℝ) / Fintype.card ι * (Fintype.card ι / (s.card : ℝ)) = 1 by field_simp,
      Real.sqrt_one, mul_one]
  exact pure_eq_of_orbit (uniform b) (solution b s hs) _ t _ t ha (continuous_orbit _ _ _)

/-- Uniform search reaches the marked subspace with certainty at time (π/2)√(N/m). -/
theorem continuous_search {ι : Type} [Fintype ι] [Nonempty ι]
    (b : OrthonormalBasis ι ℂ H.state) (s : Finset ι) (hs : s.Nonempty) :
    ∑ i ∈ s, (POVM.ofBasis b).probability (Density.pure (continuousRun (uniform b)
      (marked b s) (Real.pi / 2 * Real.sqrt ((Fintype.card ι : ℝ) / s.card)))) i = 1 := by
  rw [continuous_solution b s hs, probability_marked,
    Submodule.starProjection_eq_self_iff.mpr (show (solution b s hs).val ∈ marked b s from
      direction_mem _ _), UnitState.norm_eq_one, one_pow]

end QuantumProgram.Query
