/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine
public import FQFP.QuantumProgram.Circuit.Dynamic
public import FQFP.QuantumProgram.Logic.Register.WeakestPrecondition
public import FQFP.QuantumProgram.Semantics.Refinement

/-!
# Compilation of straight-line circuits

The compiler implements the ordered unitary interpretation on each classical store.
-/

@[expose] public section

open CategoryTheory Qudit

namespace QuantumProgram.StraightLine

variable {n : ℕ} {Gate : Type*} {D : Fin n → Qudit}
variable {operands : Gate → (k : ℕ) × (Fin k ↪ Fin n)}
  (localGate : (g : Gate) → UnitaryProgram (tensorMemory (D ∘ (operands g).2)))

variable {Store : Type*} {Measurement : {k : ℕ} → (Fin k ↪ Fin n) → ℕ → Type*}
  (readout : ∀ {k m} (r : Fin k ↪ Fin n), Measurement r m → RegisterReadout Store D r m)

/-- The compiled gate list pulls back any store-dependent effect through its unitary channel. -/
theorem wp_compile_ofList (gs : List Gate) (B : Assertion Store (tensorMemory D)) (σ : Store) :
    wp ((DynamicCircuit.ofList gs).compile localGate readout) B σ =
      (program (instruction localGate) gs).toChannel.pullbackEffect (B σ) := by
  have hgate (g : Gate) : wp ((DynamicCircuit.gate g).compile localGate readout) =
      fun A => A.channelPre (fun _ => (instruction localGate g).toChannel) := by
    funext A τ
    change wp (Command.unitaryOnRegister D (operands g).2 (localGate g).denoteEnd) A τ =
      (onRegister D (operands g).2 (localGate g)).toChannel.pullbackEffect (A τ)
    rw [wp_unitaryOnRegister, onRegister, toChannel_liftGate_orderedLift]
  rw [DynamicCircuit.compile_ofList, wp_forList]
  simp only [hgate]
  exact congrFun (foldr_channelPre (instruction localGate) gs B) σ

/-- Equal unitary channels give an address-safe replacement of compiled gate lists. -/
theorem safeReplacement_compile_of_toChannel_eq {xs ys : List Gate}
    (h : (program (instruction localGate) xs).toChannel =
      (program (instruction localGate) ys).toChannel) :
    ((DynamicCircuit.ofList xs).compile localGate readout).SafeReplacement
      ((DynamicCircuit.ofList ys).compile localGate readout) := by
  constructor
  · funext B σ
    rw [wp_compile_ofList, wp_compile_ofList, h]
  · intro s
    rw [((DynamicCircuit.ofList xs).lossless_compile localGate readout).addressFaultMass_eq_zero s]
    exact zero_le

/-- Lists inducing the same channel yield identical terminal outputs in any classical store. -/
theorem outputKernel_compile_eq_of_toChannel_eq [DecidableEq Store] {xs ys : List Gate}
    (h : (program (instruction localGate) xs).toChannel =
      (program (instruction localGate) ys).toChannel) :
    ((DynamicCircuit.ofList xs).compile localGate readout).outputKernel =
      ((DynamicCircuit.ofList ys).compile localGate readout).outputKernel :=
  wp_eq_iff_outputKernel_eq.mp (safeReplacement_compile_of_toChannel_eq localGate readout h).1

/-- Operator-equal lists yield identical terminal outputs in any classical store. -/
theorem outputKernel_compile_eq_of_denote_eq [DecidableEq Store] {xs ys : List Gate}
    (h : denote (instruction localGate) xs = denote (instruction localGate) ys) :
    ((DynamicCircuit.ofList xs).compile localGate readout).outputKernel =
      ((DynamicCircuit.ofList ys).compile localGate readout).outputKernel :=
  outputKernel_compile_eq_of_toChannel_eq localGate readout
    (UnitaryProgram.toChannel_eq_of_toOperator_eq h)

/-- A unit-modulus global phase leaves the compiled terminal outputs unchanged. -/
theorem outputKernel_compile_eq_of_denote_eq_smul [DecidableEq Store] {xs ys : List Gate}
    {c : ℂ} (hc : ‖c‖ = 1)
    (h : denote (instruction localGate) xs = c • denote (instruction localGate) ys) :
    ((DynamicCircuit.ofList xs).compile localGate readout).outputKernel =
      ((DynamicCircuit.ofList ys).compile localGate readout).outputKernel := by
  apply outputKernel_compile_eq_of_toChannel_eq localGate readout
  apply QuantumChannel.ext
  change Superoperator.conjugate (denote (instruction localGate) xs) =
    Superoperator.conjugate (denote (instruction localGate) ys)
  rw [h, Superoperator.conjugate_smul_of_norm_eq_one _ c hc]

end QuantumProgram.StraightLine
