/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bingyu Xia
-/
module

public import FQFP.CQM.Qudit.Biproducts
public import FQFP.CQM.Qudit.Measurement.Basis
public import FQFP.CQM.Qudit.Qubit.Gates

/-!
# Basis measurement maps and qubit examples

The orthogonal sum of scalar objects realizes the coordinate measurement map.
For probabilities alone, import `FQFP.CQM.Qudit.Measurement.Basis`.

## Main results

* `isUnitary_basisMeasurement` gives unitarity of the coordinate map.
* `hadamard_zero_probability` gives probability `1/2` for both Hadamard outcomes.
* `counterexample_probability_sum` shows completeness alone does not ensure normalization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.DaggerCategory
open scoped BigOperators

namespace Qudit

noncomputable section

/-- The coordinate measurement map into an explicit orthogonal sum of scalar objects. -/
def basisMeasurement {H : Qudit} {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H.state) : H ⟶ of (EuclideanSpace ℂ ι) :=
  (sumBicone (fun _ : ι ↦ of ℂ)).lift (sumBiconeIsBilimit _)
    (fun i ↦ braArrow (b i))

/-- Each component of a basis measurement is its usual inner-product amplitude. -/
theorem basisMeasurement_apply {H : Qudit} {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H.state) (v : H.state) (i : ι) :
    ((basisMeasurement b).hom v).ofLp i = inner ℂ (b i) v :=
  congrArg (fun f ↦ f.hom v)
    ((sumBicone (fun _ : ι ↦ of ℂ)).lift_π (sumBiconeIsBilimit _)
      (fun j ↦ braArrow (b j)) i)

/-- The underlying linear map of a basis measurement is the orthonormal coordinate map. -/
@[simp]
theorem hom_basisMeasurement {H : Qudit} {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H.state) :
    (basisMeasurement b).hom = b.repr.toLinearEquiv.toLinearMap := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  change ((basisMeasurement b).hom v).ofLp i = b.repr v i
  rw [b.repr_apply_apply]
  exact basisMeasurement_apply b v i

/-- **Example 2.54**: a basis measurement is unitary by the abstract complete/disjoint theorem. -/
instance isUnitary_basisMeasurement {H : Qudit} {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H.state) : IsUnitary (basisMeasurement b) :=
  Effect.isUnitary_bicone_lift_of_complete_disjoint
    (sumBicone (fun _ : ι ↦ of ℂ)) (sumBiconeIsBilimit _)
    (fun i ↦ braArrow (b i)) (complete_braArrow_orthonormalBasis b)
    (disjoint_braArrow_orthonormalBasis b)

/-- The first computational basis outcome has probability one in state `|0⟩`. -/
theorem qubit_zero_probability_zero : scalarRingEquiv
    (probability (ketArrow (ZBasis 2 0)) (braArrow (ZBasis 2 0))) = 1 := by
  simpa using probability_basis_vector (ZBasis 2) 0 0

/-- The other computational basis outcome has probability zero in state `|0⟩`. -/
theorem qubit_zero_probability_one : scalarRingEquiv
    (probability (ketArrow (ZBasis 2 0)) (braArrow (ZBasis 2 1))) = 0 := by
  simpa using probability_basis_vector (ZBasis 2) 0 1

/-- The two effects in the printed Proposition 2.55 counterexample. -/
def counterexampleEffect (i : Fin 2) : Effect Qubit :=
  if i = 0 then braArrow (ZBasis 2 0) else
    braArrow (ZBasis 2 0 + ZBasis 2 1)

/-- The counterexample effects are complete: they distinguish both basis directions. -/
theorem counterexample_complete : Effect.Complete counterexampleEffect := by
  intro Y f hf
  have h0 : f ≫ braArrow (ZBasis 2 0) = 0 := by
    simpa [counterexampleEffect] using hf 0
  have h1 : f ≫ braArrow (ZBasis 2 0 + ZBasis 2 1) = 0 := by
    simpa [counterexampleEffect] using hf 1
  have hother : f ≫ braArrow (ZBasis 2 1) = 0 := by
    rwa [braArrow_add, Preadditive.comp_add, h0, zero_add] at h1
  apply complete_braArrow_orthonormalBasis (ZBasis 2) f
  intro i
  fin_cases i
  · exact h0
  · exact hother

/-- Both printed-proposition effects assign probability one to `|0⟩`. -/
theorem counterexample_probability_zero :
    scalarRingEquiv
      (probability (ketArrow (ZBasis 2 0)) (counterexampleEffect 0)) = 1 := by
  simpa [counterexampleEffect] using qubit_zero_probability_zero

/-- The overlapping second effect also assigns probability one to `|0⟩`. -/
theorem counterexample_probability_one :
    scalarRingEquiv
      (probability (ketArrow (ZBasis 2 0)) (counterexampleEffect 1)) = 1 := by
  have h : counterexampleEffect 1 = braArrow (ZBasis 2 0 + ZBasis 2 1) := by
    simp [counterexampleEffect]
  rw [h, scalarRingEquiv_probability_ketArrow_braArrow]
  simp [inner_add_left]

/-- The printed Proposition 2.55 fails: these complete effects have probability sum `2`. -/
theorem counterexample_probability_sum :
    scalarRingEquiv
      (∑ i : Fin 2, probability (ketArrow (ZBasis 2 0)) (counterexampleEffect i)) = 2 := by
  rw [map_sum, Fin.sum_univ_two, counterexample_probability_zero, counterexample_probability_one]
  norm_num

/-- The input in the printed-proposition counterexample is a unit state. -/
theorem counterexample_unit_state : IsIsometry (ketArrow (ZBasis 2 0)) :=
  (isIsometry_ketArrow_iff _).2 ((ZBasis 2).orthonormal.norm_eq_one 0)

/-- The complete effects in the printed-proposition example do not normalize probabilities. -/
theorem counterexample_probability_sum_ne_one :
    (∑ i : Fin 2, probability (ketArrow (ZBasis 2 0)) (counterexampleEffect i)) ≠ 1 := by
  intro h
  have hsum := counterexample_probability_sum
  rw [h, map_one] at hsum
  norm_num at hsum

/-- The overlapping effects fail disjointness, consistently with the corrected Born rule. -/
theorem counterexample_not_disjoint : ¬ Effect.Disjoint counterexampleEffect := by
  intro hx
  let : IsIsometry (ketArrow (ZBasis 2 0)) := counterexample_unit_state
  apply counterexample_probability_sum_ne_one
  exact Effect.sum_probability_eq_one_of_complete_disjoint
    counterexampleEffect counterexample_complete hx (ketArrow (ZBasis 2 0))

/-- The Hadamard gate sends `|0⟩` to the equal superposition state. -/
theorem hadamard_zero_apply :
    Qubit.H.asHom.hom (ZBasis 2 0) =
      ((√2)⁻¹ : ℂ) • (ZBasis 2 0 + ZBasis 2 1) := by
  change (Matrix.toLin (ZBasis 2).toBasis (ZBasis 2).toBasis
    (((√2)⁻¹ : ℂ) • !![1, 1; 1, -1])) ((ZBasis 2).toBasis 0) = _
  rw [Matrix.toLin_self]
  simp [Fin.sum_univ_two, smul_add]

/-- The state obtained by applying Hadamard to the computational `|0⟩`. -/
def hadamardZero : Qubit.state := Qubit.H.asHom.hom (ZBasis 2 0)

/-- Both computational-basis amplitudes of the Hadamard state are `1 / √2`. -/
theorem inner_ZBasis_hadamardZero (i : Fin 2) :
    inner ℂ (ZBasis 2 i) hadamardZero = ((√2)⁻¹ : ℂ) := by
  rw [hadamardZero, hadamard_zero_apply, inner_smul_right, inner_add_right]
  fin_cases i <;> simp

/-- Hadamard produces a unit state, hence the abstract Born rule applies. -/
theorem hadamard_zero_unit : ‖hadamardZero‖ = 1 := by
  simp [hadamardZero, (ZBasis 2).orthonormal.norm_eq_one]

/-- The Hadamard state gives normalized probabilities in the computational basis. -/
theorem hadamard_zero_probability_sum :
    ∑ i : Fin 2, probability (ketArrow hadamardZero) (braArrow (ZBasis 2 i)) = 1 :=
  sum_probability_orthonormalBasis (ZBasis 2) hadamardZero hadamard_zero_unit

/-- Each computational-basis outcome of the Hadamard state has probability `1/2`. -/
theorem hadamard_zero_probability (i : Fin 2) :
    scalarRingEquiv (probability (ketArrow hadamardZero) (braArrow (ZBasis 2 i))) =
      (1 / 2 : ℂ) := by
  rw [scalarRingEquiv_probability_ketArrow_braArrow, inner_ZBasis_hadamardZero]
  simp [← Complex.ofReal_pow]

end

end Qudit
