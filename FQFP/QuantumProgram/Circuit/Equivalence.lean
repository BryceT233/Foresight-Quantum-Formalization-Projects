/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Unitary
public import FQFP.CQM.Qudit.State.Pure.Qubit
import FQFP.CQM.Qudit.Channel.KrausComposition
import FQFP.CQM.Qudit.Channel.Process.Dual

/-! # Exact and channel equivalence of unitary programs

Comparing amplitudes on a basis determines the operator. Comparing channels allows
one common phase for the whole basis, including superpositions of distinct inputs.
-/

public section

open CategoryTheory MonoidalCategory Qudit
open scoped TensorProduct

namespace QuantumProgram.UnitaryProgram

variable {H : Qudit} {p q : UnitaryProgram H} {ι : Type*} [Fintype ι]

/-- Equality on a basis suffices for exact replacement, even under coherent control. -/
theorem toOperator_eq_iff_basis (b : OrthonormalBasis ι ℂ H.state) :
    p.toOperator = q.toOperator ↔ ∀ i, p.toOperator (b i) = q.toOperator (b i) :=
  ⟨fun h i => by rw [h], fun h => b.toBasis.ext h⟩

/-- Two unitary programs induce the same channel precisely when their operators differ
by a global phase. The zero-dimensional case admits the phase one. -/
theorem toChannel_eq_iff_exists_phase :
    p.toChannel = q.toChannel ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ p.toOperator = c • q.toOperator := by
  constructor
  · intro h
    have hk : Superoperator.kraus (fun _ : Unit => p.toOperator) =
        Superoperator.conjugate q.toOperator := by
      rw [Superoperator.kraus, Fintype.sum_unique]
      exact congrArg (fun Φ : QuantumChannel H H => Φ.toSuperoperator) h
    obtain ⟨c, hc⟩ := Superoperator.exists_smul_of_kraus_eq_conjugate hk ()
    change p.toOperator = c • q.toOperator at hc
    by_cases hq : q.toOperator = 0
    · exact ⟨1, norm_one, by rw [hc, hq, smul_zero, smul_zero]⟩
    have hu (u : UnitaryProgram H) : ‖u.toOperator‖ = ‖(1 : Operator H)‖ := by
      rw [← mul_one u.toOperator]
      exact CStarRing.norm_coe_unitary_mul u.unitaryOperator 1
    refine ⟨c, ?_, hc⟩
    have he := (hu p).trans (hu q).symm
    rw [hc, norm_smul] at he
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hq) (he.trans (one_mul _).symm)
  · rintro ⟨c, hc, he⟩
    apply QuantumChannel.ext
    change Superoperator.conjugate p.toOperator = Superoperator.conjugate q.toOperator
    rw [he, Superoperator.conjugate_smul_of_norm_eq_one _ c hc]

/-- The phase must be chosen before the basis index. Independent column phases can
change the channel on superpositions. -/
theorem toChannel_eq_iff_basis (b : OrthonormalBasis ι ℂ H.state) :
    p.toChannel = q.toChannel ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ i, p.toOperator (b i) = c • q.toOperator (b i) := by
  rw [toChannel_eq_iff_exists_phase]
  exact exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h i => by rw [h, LinearMap.smul_apply], fun h => b.toBasis.ext h⟩

/-- Execute the program on the control-one branch, retaining the relative phase. -/
@[expose] noncomputable def controlled (p : UnitaryProgram H) : UnitaryProgram (Qubit ⊗ H) :=
  .gateHom .whole (Qubit.controlled p.denoteHom)

/-- The operator of the coherently controlled program. -/
theorem toOperator_controlled (p : UnitaryProgram H) :
    p.controlled.toOperator = Qubit.controlledOp p.toOperator := rfl

/-- Coherent control makes the target's global phase observable. The control-zero
branch fixes the common phase on all target vectors, including in dimension zero. -/
theorem toChannel_controlled_eq_iff :
    p.controlled.toChannel = q.controlled.toChannel ↔ p.toOperator = q.toOperator := by
  constructor
  · intro h
    obtain ⟨c, _, he⟩ := toChannel_eq_iff_exists_phase.mp h
    rw [toOperator_controlled, toOperator_controlled] at he
    have branch (i : Fin 2) (w : H.state) :
        (if i = 0 then w else p.toOperator w) = c • (if i = 0 then w else q.toOperator w) := by
      have hb := LinearMap.congr_fun he (ZBasis 2 i ⊗ₜ[ℂ] w)
      rw [Qubit.controlledOp_basis, LinearMap.smul_apply, Qubit.controlledOp_basis,
        ← TensorProduct.tmul_smul] at hb
      rwa [← sub_eq_zero, ← TensorProduct.tmul_sub, ← norm_eq_zero, TensorProduct.norm_tmul,
        OrthonormalBasis.norm_eq_one, one_mul, norm_eq_zero, sub_eq_zero] at hb
    apply LinearMap.ext
    intro w
    exact (show p.toOperator w = c • q.toOperator w from branch 1 w).trans
      (branch 0 (q.toOperator w)).symm
  · intro h
    apply toChannel_eq_of_toOperator_eq
    rw [toOperator_controlled, toOperator_controlled, h]

end QuantumProgram.UnitaryProgram

namespace QuantumProgram.StraightLine

/-- In a sequential circuit, channel-equivalent blocks are interchangeable between
arbitrary surrounding gates. This does not assert equality under coherent control. -/
theorem toChannel_replace {H : Qudit} {G : Type*} (act : G → UnitaryProgram H)
    {xs ys : List G} (h : (program act xs).toChannel = (program act ys).toChannel)
    (pre post : List G) :
    (program act (pre ++ xs ++ post)).toChannel =
      (program act (pre ++ ys ++ post)).toChannel := by
  obtain ⟨c, hc, he⟩ := UnitaryProgram.toChannel_eq_iff_exists_phase.mp h
  exact UnitaryProgram.toChannel_eq_iff_exists_phase.mpr
    ⟨c, hc, denote_replace_smul act he pre post⟩

end QuantumProgram.StraightLine
