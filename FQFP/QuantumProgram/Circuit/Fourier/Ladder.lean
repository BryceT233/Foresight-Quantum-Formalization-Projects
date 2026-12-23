/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for the phase ladder and the output of a Fourier stage.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Register/Fourier.lean
Qhl/Examples/QFTTriple.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Circuit.ControlledPhase
public import FQFP.QuantumProgram.Circuit.Unitary
public import FQFP.QuantumProgram.Register.Tensor

/-!
# Controlled-phase gates on a Fourier ladder
-/

@[expose] public section

open scoped TauCeti.DaggerCategory

open CategoryTheory MonoidalCategory DaggerCategory Qudit
open scoped TensorProduct

namespace QuantumProgram.FourierLadder

noncomputable section

variable {n : ℕ}

/-- The controlled phase with its first operand at the head of the register. -/
def headPhaseGate (j : Fin n) (θ : ℝ) :
    UnitaryProgram (tensorMemory (fun _ : Fin (n + 1) => Qubit)) :=
  let V := (Register.site (fun _ : Fin n => Qubit) j).liftEnd (Qubit.phaseShift θ)
  (UnitaryProgram.gateHom .whole (Qubit.controlled V.asHom) :
    UnitaryProgram (Qubit ⊗ tensorMemory (fun _ : Fin n => Qubit)))

/-- Controlled phase on a pair of register sites, with identity on coincident sites. -/
def phaseGate : {m : ℕ} → Fin m → Fin m → ℝ →
    UnitaryProgram (tensorMemory (fun _ : Fin m => Qubit))
  | 0, i, _, _ => i.elim0
  | m + 1, i, j, θ => Fin.cases
      (Fin.cases (.gate .whole 1) (fun b => headPhaseGate b θ) j)
      (fun a => Fin.cases (headPhaseGate a θ)
        (fun b => .gate (.right (.whole (H := tensorMemory (fun _ : Fin m => Qubit))))
          (phaseGate (m := m) a b θ).denoteEnd) j) i

private theorem headPhaseGate_neg {m : ℕ} (j : Fin m) (θ : ℝ) :
    (headPhaseGate j (-θ)).denoteEnd = star (headPhaseGate j θ).denoteEnd := by
  let r := Register.site (fun _ : Fin m => Qubit) j
  apply End.ext
  change Qubit.controlled (r.liftEnd (Qubit.phaseShift (-θ))).asHom =
    (Qubit.controlled (r.liftEnd (Qubit.phaseShift θ)).asHom)†
  rw [← Qubit.star_phaseShift, Register.liftEnd_star, End.star_asHom,
    Qubit.controlled_dagger]

/-- A negative-angle rung is the adjoint of the positive-angle rung on the same sites. -/
theorem denoteEnd_phaseGate_neg (i j : Fin n) (θ : ℝ) :
    (phaseGate i j (-θ)).denoteEnd = star (phaseGate i j θ).denoteEnd := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (star_one (End _)).symm
      | succ j => exact headPhaseGate_neg j θ
    | succ i =>
      cases j using Fin.cases with
      | zero => exact headPhaseGate_neg i θ
      | succ j =>
        let r : Register (Qubit ⊗ tensorMemory (fun _ : Fin m => Qubit)) _ :=
          .right (.whole (H := tensorMemory (fun _ : Fin m => Qubit)))
        change r.liftEnd (phaseGate i j (-θ)).denoteEnd =
          star (r.liftEnd (phaseGate i j θ).denoteEnd)
        rw [ih, Register.liftEnd_star]

/-- The underlying morphism of a negative-angle rung is the dagger of the forward rung. -/
theorem phaseGate_neg (i j : Fin n) (θ : ℝ) :
    (phaseGate i j (-θ)).denoteHom = (phaseGate i j θ).denoteHom† :=
  congrArg End.asHom (denoteEnd_phaseGate_neg i j θ)

private theorem phaseGate_productState_update (i j : Fin n) (hij : i < j) (θ : ℝ)
    (v : Fin n → UnitState Qubit) (u : UnitState Qubit)
    (hhead : ∀ {m : ℕ} (k : Fin m) (w : Fin m → UnitState Qubit), w k = v j →
      (headPhaseGate k θ).toOperator
        ((v i).val ⊗ₜ[ℂ] (registerProductState (fun _ => Qubit) w).val) =
          u.val ⊗ₜ[ℂ] (registerProductState (fun _ => Qubit) w).val) :
    (phaseGate i j θ).toOperator (registerProductState (fun _ => Qubit) v).val =
      (registerProductState (fun _ => Qubit) (Function.update v i u)).val := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        simp only [registerProductState_succ, Function.update_self, Fin.tail_update_zero]
        exact hhead j (Fin.tail v) rfl
      | succ i =>
        simp only [registerProductState_succ, Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i)),
          Fin.tail_update_succ]
        change TensorProduct.map LinearMap.id (phaseGate i j θ).toOperator
          ((v 0).val ⊗ₜ[ℂ] _) = _
        exact congrArg (fun w => (v 0).val ⊗ₜ[ℂ] w)
          (ih i j (Fin.succ_lt_succ_iff.mp hij) (Fin.tail v) hhead)

/-- A rung adds the phase selected by its basis target and fixes every spectator factor. -/
theorem phaseGate_productState (i j : Fin n) (hij : i < j) (θ φ : ℝ) (b : Fin 2)
    (v : Fin n → UnitState Qubit) (hi : v i = Qubit.phaseState φ)
    (hj : v j = UnitState.ofBasis (ZBasis 2) b) :
    (phaseGate i j θ).toOperator (registerProductState (fun _ => Qubit) v).val =
      (registerProductState (fun _ => Qubit) (Function.update v i
        (Qubit.phaseState (φ + if b = 0 then 0 else θ)))).val := by
  refine phaseGate_productState_update i j hij θ v _ ?_
  intro m k w hk
  let V := (Register.site (fun _ : Fin m => Qubit) k).liftEnd (Qubit.phaseShift θ)
  let ψ := registerProductState (fun _ : Fin m => Qubit) w
  let δ : ℝ := if b = 0 then 0 else θ
  have hψ : V.asHom ψ.val = Complex.exp (δ * Complex.I) • ψ.val := by
    apply Register.liftEnd_site_productState_eigen
    rw [hk, hj]
    by_cases h : b = 0 <;> simpa [δ, h] using Qubit.phaseShift_basis θ b
  change Qubit.controlledOp V.asHom.hom ((v i).val ⊗ₜ[ℂ] ψ.val) =
    (Qubit.phaseState (φ + δ)).val ⊗ₜ[ℂ] ψ.val
  rw [hi, Qubit.controlledOp_tmul_eigen _ hψ, Qubit.phaseShift_phaseState]

/-- A zero control disables the phase gate for any target and spectator factors. -/
theorem phaseGate_productState_of_control_zero (i j : Fin n) (hij : i < j) (θ : ℝ)
    (v : Fin n → UnitState Qubit) (hi : v i = UnitState.ofBasis (ZBasis 2) 0) :
    (phaseGate i j θ).toOperator (registerProductState (fun _ => Qubit) v).val =
      (registerProductState (fun _ => Qubit) v).val := by
  have h := phaseGate_productState_update i j hij θ v (v i) (by
    intro m k w _
    let V := (Register.site (fun _ : Fin m => Qubit) k).liftEnd (Qubit.phaseShift θ)
    let ψ := (registerProductState (fun _ : Fin m => Qubit) w).val
    change Qubit.controlledOp V.asHom.hom ((v i).val ⊗ₜ[ℂ] ψ) = (v i).val ⊗ₜ[ℂ] ψ
    rw [hi, UnitState.coe_ofBasis, Qubit.controlledOp_basis, ite_eq_left rfl])
  simpa only [Function.update_eq_self] using h

/-- The Fourier angle of a big-endian binary fraction, including its leading bit. -/
def basisAngle {k : ℕ} (x : Fin k → Fin 2) : ℝ :=
  ∑ i, if x i = 0 then 0 else 2 * Real.pi / 2 ^ (i.val + 1)

end

end QuantumProgram.FourierLadder
