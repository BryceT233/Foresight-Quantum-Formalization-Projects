/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.Observable

/-!
# Finite modes in the occupation basis

The level number and the transition weights are independent data. In particular,
rational approximations in a displacement operator never change the number observable.
-/

@[expose] public noncomputable section

namespace Qudit

variable {H : Qudit}

/-- Add the Hermitian conjugate of a transition, without a factor of one half. -/
def Observable.addAdjoint (A : Operator H) : Observable H :=
  ⟨_, IsSelfAdjoint.add_star_self A⟩

/-- Hermitian hopping between two lowering operators on the same ambient space. -/
def Observable.hopping (a b : Operator H) : Observable H :=
  addAdjoint (star a * b)

theorem Observable.hopping_val (a b : Operator H) :
    (Observable.hopping a b).val = star a * b + star b * a := by
  simp [hopping, addAdjoint]

theorem Observable.hopping_comm (a b : Operator H) :
    Observable.hopping a b = Observable.hopping b a := by
  ext1
  rw [hopping_val, hopping_val, add_comm]

/-- Observable obtained by assigning a real value to each basis vector. -/
def Observable.diagonal {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H.state)
    (w : ι → ℝ) : Observable H :=
  ⟨∑ i, (w i : ℂ) • Operator.outer (b i) (b i), by
    change (∑ i, (w i : ℂ) • Operator.outer (b i) (b i)).adjoint = _
    simp only [map_sum, map_smulₛₗ, Complex.conj_ofReal, Operator.adjoint_outer]⟩

theorem Observable.diagonal_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H.state)
    (w : ι → ℝ) (i : ι) :
    (Observable.diagonal b w).val (b i) = (w i : ℂ) • b i := by
  classical
  simp [diagonal, b.inner_eq_ite]

namespace FiniteMode

/-- Number of excitations, in a mode with levels zero through `d - 1`. -/
def number (d : ℕ) : Observable (std d) :=
  Observable.diagonal (ZBasis d) fun i => i.val

theorem number_apply {d : ℕ} (i : Fin d) :
    (number d).val (ZBasis d i) = (i.val : ℂ) • ZBasis d i := by
  simp [number, Observable.diagonal_apply]

variable {d : ℕ} (w : Fin d → ℝ)

/-- The weighted transition from level `i+1` to level `i` on a mode of dimension `d+1`. -/
def lowering : Operator (std (d + 1)) :=
  ∑ i, (w i : ℂ) • Operator.outer (ZBasis _ i.castSucc) (ZBasis _ i.succ)

/-- The adjoint transition, with no transition out of the top level. -/
def raising : Operator (std (d + 1)) := star (lowering w)

/-- Real symmetric tridiagonal observable with off-diagonal entries `w`. -/
def displacement : Observable (std (d + 1)) :=
  Observable.addAdjoint (lowering w)

theorem lowering_zero : lowering w (ZBasis _ 0) = 0 := by
  simp [lowering]

theorem lowering_succ (i : Fin d) :
    lowering w (ZBasis _ i.succ) = (w i : ℂ) • ZBasis _ i.castSucc := by
  simp [lowering, OrthonormalBasis.inner_eq_ite]

theorem raising_last : raising w (ZBasis _ (Fin.last d)) = 0 := by
  simp [raising, lowering, star_sum, star_smul, LinearMap.star_eq_adjoint]

theorem raising_castSucc (i : Fin d) :
    raising w (ZBasis _ i.castSucc) = (w i : ℂ) • ZBasis _ i.succ := by
  simp [raising, lowering, star_sum, star_smul, LinearMap.star_eq_adjoint,
    OrthonormalBasis.inner_eq_ite]

theorem displacement_val : (displacement w).val = lowering w + raising w := rfl

end FiniteMode

end Qudit
