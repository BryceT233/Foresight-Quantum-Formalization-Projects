/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch11/Exercise11_20.lean: the argument of
Measurement.IsProjective.vonNeumannEntropy_unreadState_eq_iff_of_concavity becomes
POVM.vonNeumannEntropy_luders_eq_iff. We isolate equality for any random unitary
distribution and use FQFP's all-false sign choice for the identity operation.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Mixture
public import FQFP.CQM.Qudit.Entropy.Holevo.Equality
public import FQFP.CQM.Qudit.Entropy.VonNeumann.Unital
import FQFP.CQM.Qudit.Error.UnitaryEvolution

/-!
# When mixing unitary images preserves entropy

Nielsen and Chuang, Theorem 11.9, p. 515 and Exercise 11.20, p. 518.
Strict concavity gives the equality case for a projective measurement with arbitrary
block dimensions. For a general unital channel the output may be a different state
on the same unitary orbit.
-/

public section

open CategoryTheory DaggerCategory Convexity

namespace Qudit

variable {H : Qudit} {ι : Type*} [Fintype ι]

/-- Every unitary used with nonzero probability must give the same output for the
entropy to stay constant. -/
theorem QuantumChannel.vonNeumannEntropy_randomUnitary_eq_iff (w : StdSimplex ℝ ι)
    (U : ι → unitary (Operator H)) (ρ : Density H) :
    ((randomUnitaryOfDistribution w U).map ρ).vonNeumannEntropy = ρ.vonNeumannEntropy ↔
      ∀ i, w.weights i ≠ 0 →
        (ofUnitary (U i)).map ρ = (randomUnitaryOfDistribution w U).map ρ := by
  let e : Ensemble H ι := ⟨w, fun i => (ofUnitary (U i)).map ρ⟩
  have he (i : ι) : (e.state i).vonNeumannEntropy = ρ.vonNeumannEntropy :=
    ρ.vonNeumannEntropy_map_unitary (unitaryHom (U i))
  rw [randomUnitaryOfDistribution_eq_mixture, mixtureOfDistribution_map]
  change e.mix.vonNeumannEntropy = ρ.vonNeumannEntropy ↔
    ∀ i, e.weight i ≠ 0 → e.state i = e.mix
  rw [← e.holevoChi_eq_zero_iff, Ensemble.holevoChi, sub_eq_zero]
  simp only [he, ← Finset.sum_mul, e.sum_weight, one_mul]

/-- Equality in Schur concavity characterizes the unitary orbit of the original state. -/
theorem Density.Majorize.vonNeumannEntropy_eq_iff {ρ σ : Density H} (h : ρ.Majorize σ) :
    ρ.vonNeumannEntropy = σ.vonNeumannEntropy ↔
      ∃ (U : H ⟶ H) (_ : IsUnitary U), ρ = σ.map U := by
  constructor
  · obtain ⟨ι, _, w, U, rfl⟩ := (Density.majorize_iff_exists_randomUnitary ρ σ).mp h
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (w.total_of_fintype.trans_ne one_ne_zero)
    intro he
    exact ⟨unitaryHom (U i), inferInstance,
      ((QuantumChannel.vonNeumannEntropy_randomUnitary_eq_iff w U σ).mp he i hi).symm⟩
  · rintro ⟨U, _, rfl⟩
    exact σ.vonNeumannEntropy_map_unitary U

/-- A unital channel preserves the entropy of an input precisely when a single unitary
can reproduce its action on that input. -/
theorem QuantumChannel.IsUnital.vonNeumannEntropy_eq_iff {Φ : QuantumChannel H H}
    (h : Φ.IsUnital) (ρ : Density H) :
    (Φ.map ρ).vonNeumannEntropy = ρ.vonNeumannEntropy ↔
      ∃ (U : H ⟶ H) (_ : IsUnitary U), Φ.map ρ = ρ.map U :=
  (h.majorize_map ρ).vonNeumannEntropy_eq_iff

/-- Ignoring a projective outcome preserves entropy exactly for fixed states. -/
theorem POVM.vonNeumannEntropy_luders_eq_iff (P : OrthogonalResolution H ι) (ρ : Density H) :
    let Φ := (ofOrthogonalResolution P).luders.toChannel
    (Φ.map ρ).vonNeumannEntropy = ρ.vonNeumannEntropy ↔ Φ.map ρ = ρ := by
  classical
  dsimp only
  refine ⟨?_, fun h => congrArg Density.vonNeumannEntropy h⟩
  rw [luders_toChannel_eq_randomUnitary, QuantumChannel.vonNeumannEntropy_randomUnitary_eq_iff]
  intro h
  have hi : QuantumChannel.ofUnitary (signUnitary P (fun _ => false)) = .id H := by
    have hu : (signUnitary P (fun _ => false)).val = 1 := by
      rw [signUnitary_val]
      simp only [Bool.false_eq_true, ite_false, one_smul]
      exact (ofOrthogonalResolution P).sum_op
    apply QuantumChannel.ext
    change Superoperator.conjugate (signUnitary P (fun _ => false)).val = _
    rw [hu]
    exact Superoperator.conjugate_id H
  have he := h (fun _ => false) (by simp)
  rw [hi, QuantumChannel.map_id] at he
  exact he.symm

end Qudit
