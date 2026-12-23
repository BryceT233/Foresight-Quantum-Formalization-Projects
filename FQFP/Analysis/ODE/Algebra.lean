/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.ODE.Caratheodory

/-!
# Uniqueness of algebra-valued linear evolution

Continuous left-multiplication coefficients give uniqueness, including identical forcing.

## Main results

* `TrotterError.ode_solution_unique`, `TrotterError.ode_inhomogeneous_solution_unique`.
-/

@[expose] public section

namespace TrotterError

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedSpace ℝ 𝔸]

/-- Uniqueness of solutions to the ODE `U' = H·U`: two functions solving `U' = H·U` pointwise and
agreeing at one time `t₀` agree everywhere. Left and right multiplication are continuous and
additive, hence real-linear even without a chosen real algebra structure. -/
lemma ode_solution_unique (H : ℝ → 𝔸) (hH : Continuous H) {f g : ℝ → 𝔸}
    (hf : ∀ t, HasDerivAt f (H t * f t) t) (hg : ∀ t, HasDerivAt g (H t * g t) t)
    (t₀ : ℝ) (heq : f t₀ = g t₀) : f = g := by
  let : IsScalarTower ℝ 𝔸 𝔸 :=
    ⟨fun r x y => map_real_smul (AddMonoidHom.mulRight y) (continuous_id.mul continuous_const) r x⟩
  let : SMulCommClass ℝ 𝔸 𝔸 :=
    ⟨fun r x y => (map_real_smul (AddMonoidHom.mulLeft x)
      (continuous_const.mul continuous_id) r y).symm⟩
  exact ((ContinuousLinearMap.mul ℝ 𝔸).continuous.comp hH).eq_of_hasDerivAt_clm_apply hf hg heq

/-- Two solutions of `U' = H·U + R` with the same forcing term and the same value at
one time agree everywhere. Only the coefficient `H` needs to be continuous. -/
lemma ode_inhomogeneous_solution_unique (H R : ℝ → 𝔸) (hH : Continuous H)
    {f g : ℝ → 𝔸} (hf : ∀ t, HasDerivAt f (H t * f t + R t) t)
    (hg : ∀ t, HasDerivAt g (H t * g t + R t) t) (t₀ : ℝ) (heq : f t₀ = g t₀) :
    f = g := by
  have hd : ∀ t, HasDerivAt (fun s => f s - g s) (H t * (f t - g t)) t := by
    intro t
    have hderiv_eq : (H t * f t + R t) - (H t * g t + R t) = H t * (f t - g t) := by
      rw [mul_sub]
      abel
    exact hderiv_eq ▸ ((hf t).sub (hg t))
  have hzero : ∀ t, HasDerivAt (fun _ : ℝ => (0 : 𝔸)) (H t * (0 : 𝔸)) t := by
    intro t
    simpa using (hasDerivAt_const (x := t) (c := (0 : 𝔸)))
  have hd0 : f t₀ - g t₀ = 0 := by rw [heq, sub_self]
  have huniq := ode_solution_unique H hH hd hzero t₀ hd0
  funext t
  exact sub_eq_zero.mp (congr_fun huniq t)

end TrotterError
