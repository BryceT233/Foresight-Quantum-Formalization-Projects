/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.Exponential
public import FQFP.CQM.Qudit.Error.TraceDistance
public import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Unitary evolution in the Hilbert operator algebra

Unitary elements of `Qudit.Operator` give qudit morphisms and act on density states by
conjugation. The norm is the Hilbert-space operator norm throughout.

## Main definitions and results

* `Qudit.Density.evolve`: evolution by a unitary operator.
* `Qudit.Density.traceDistance_evolve_le_opNorm`: operator-norm error bounds the evolved trace
  distance.
* `Qudit.POVM.abs_probability_evolve_sub_le`: a bound on the resulting measurement-probability
  error.
-/

@[expose] public section

open CategoryTheory CategoryTheory.DaggerCategory

open scoped CStarAlgebra in
/-- Unital star-algebra maps between complex C⋆-algebras preserve exponentials. -/
lemma StarAlgHom.map_exp {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (x : A) : φ (NormedSpace.exp x) = NormedSpace.exp (φ x) := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp φ (map_continuous φ) x

namespace Qudit

noncomputable section

variable {H : Qudit}

/-- Multiply a self-adjoint Hamiltonian by `-i` to obtain its Schrödinger generator. -/
def hamiltonianGenerator (h : selfAdjoint (Operator H)) : Operator H :=
  (-Complex.I) • h.val

/-- The Schrödinger generator of a self-adjoint Hamiltonian is skew-adjoint. -/
lemma star_hamiltonianGenerator (h : selfAdjoint (Operator H)) :
    star (hamiltonianGenerator h) = -hamiltonianGenerator h := by
  simp [hamiltonianGenerator, StarModule.star_smul, h.prop.star_eq]

/-- Passing to the Schrödinger generator preserves the operator norm. -/
@[simp] lemma norm_hamiltonianGenerator (h : selfAdjoint (Operator H)) :
    ‖hamiltonianGenerator h‖ = ‖h.val‖ := by
  simp [hamiltonianGenerator, norm_smul]

/-- Unitary evolution under a single self-adjoint Hamiltonian for real time `τ`. -/
def hamiltonianRotation (K : selfAdjoint (Operator H)) (τ : ℝ) : unitary (Operator H) :=
  selfAdjoint.expUnitary ((-τ) • K)

/-- The sampled rotation uses the same Schrödinger generator as exact evolution. -/
lemma hamiltonianRotation_val (K : selfAdjoint (Operator H)) (τ : ℝ) :
    (hamiltonianRotation K τ).val = NormedSpace.exp (τ • hamiltonianGenerator K) := by
  simp [hamiltonianRotation, selfAdjoint.expUnitary, hamiltonianGenerator, smul_comm Complex.I]

/-- A full Hamiltonian rotation is a power of its rotation over equal time slices. -/
lemma hamiltonianRotation_eq_pow_of_div (K : selfAdjoint (Operator H)) (t : ℝ)
    {n : ℕ} (hn : 0 < n) :
    hamiltonianRotation K t = hamiltonianRotation K (t / n) ^ n := by
  let : NormedAlgebra ℚ (Operator H) := .restrictScalars ℚ ℂ _
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, hamiltonianRotation_val, hamiltonianRotation_val]
  exact TrotterError.exp_smul_eq_pow_of_div _ t hn

/-- A unitary element of the Hilbert operator algebra as a qudit endomorphism. -/
def unitaryHom (U : unitary (Operator H)) : H ⟶ H := ofHom U.val

/-- A Hilbert operator unitary is unitary for the categorical dagger. -/
instance (U : unitary (Operator H)) : IsUnitary (unitaryHom U) := by
  rw [isUnitary_iff]
  constructor
  · apply hom_ext
    exact Unitary.star_mul_self_of_mem U.property
  · apply hom_ext
    exact Unitary.mul_star_self_of_mem U.property

namespace Density

/-- Evolution of a density state by a unitary operator. -/
def evolve (ρ : Density H) (U : unitary (Operator H)) : Density H :=
  ρ.map (unitaryHom U)

/-- Unitary evolution is conjugation of the density operator. -/
lemma op_evolve (ρ : Density H) (U : unitary (Operator H)) :
    (ρ.evolve U).op = U.val * ρ.op * U.val.adjoint := rfl

/-- The trace-norm error of unitary evolution is at most twice the operator error. -/
lemma traceNorm_evolve_sub_le (ρ : Density H) (U V : unitary (Operator H)) :
    LinearMap.traceNorm ((ρ.evolve U).op - (ρ.evolve V).op) ≤ 2 * ‖U.val - V.val‖ :=
  ρ.traceNorm_map_sub_le (unitaryHom U) (unitaryHom V)

/-- The trace distance of unitary outputs is bounded by their operator-norm difference. -/
lemma traceDistance_evolve_le_opNorm (ρ : Density H)
    (U V : unitary (Operator H)) :
    (ρ.evolve U).traceDistance (ρ.evolve V) ≤ ‖U.val - V.val‖ :=
  ρ.traceDistance_map_le_opNorm (unitaryHom U) (unitaryHom V)

/-- Transfer a supplied unitary operator error bound to trace distance. -/
lemma traceDistance_evolve_le (ρ : Density H)
    (U V : unitary (Operator H)) {ε : ℝ} (hε : ‖U.val - V.val‖ ≤ ε) :
    (ρ.evolve U).traceDistance (ρ.evolve V) ≤ ε :=
  (ρ.traceDistance_evolve_le_opNorm U V).trans hε

end Density

namespace POVM

/-- Transfer a supplied unitary operator error bound to each POVM probability. -/
lemma abs_probability_evolve_sub_le {ι : Type*} [Fintype ι] (M : POVM H ι)
    (ρ : Density H) (U V : unitary (Operator H)) {ε : ℝ}
    (hε : ‖U.val - V.val‖ ≤ ε) (i : ι) :
    |M.probability (ρ.evolve U) i - M.probability (ρ.evolve V) i| ≤ ε :=
  (M.abs_probability_sub_le_traceDistance _ _ i).trans (ρ.traceDistance_evolve_le U V hε)

end POVM

end

end Qudit
