/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Dynamic
public import FQFP.QuantumProgram.Logic.Register.WeakestPrecondition
public import FQFP.QuantumProgram.Semantics.Refinement

/-!
# Straight-line programs on ordered registers

The ordered operand tuple and local gate interpretation are shared with the dynamic compiler.
List semantics retains global phase. Its weakest preconditions use the induced unitary channel.
-/

@[expose] public section

open CategoryTheory Qudit

namespace QuantumProgram.StraightLine

variable {n k : ℕ} {Gate : Type*} {D : Fin n → Qudit}

/-- Execute a local program on an ordered, injective selection of sites. -/
noncomputable def onRegister (D : Fin n → Qudit) (r : Fin k ↪ Fin n)
    (p : UnitaryProgram (tensorMemory (D ∘ r))) : UnitaryProgram (tensorMemory D) :=
  .liftGate (orderedLift D r) p.denoteEnd

/-- Whole-memory embedding of an endomorphism on the sole site of a one-wire instruction. -/
noncomputable def singleSiteLift (D : Fin n → Qudit) (r : Fin 1 ↪ Fin n) :
    End (D (r 0)) →* Operator (tensorMemory D) :=
  (orderedLift D r).toMonoidHom.comp ((endAlgEquiv (tensorMemory (D ∘ r))).toMonoidHom.comp
    (Register.left Register.whole).liftEnd)

/-- Disjoint instructions commute regardless of their gate alphabet. -/
theorem commute_onRegister {l : ℕ} (r : Fin k ↪ Fin n) (s : Fin l ↪ Fin n)
    (hd : ∀ i j, r i ≠ s j) (p : UnitaryProgram (tensorMemory (D ∘ r)))
    (q : UnitaryProgram (tensorMemory (D ∘ s))) :
    Commute (onRegister D r p).toOperator (onRegister D s q).toOperator :=
  commute_orderedLift D r s hd _ _

/-- Replace a segment on an ordered subregister inside a larger instruction list.
The placement of each instruction must implement the same register embedding. -/
theorem denote_replace_onRegister {Local : Type*} (r : Fin k ↪ Fin n)
    (localAct : Local → UnitaryProgram (tensorMemory (D ∘ r)))
    (act : Gate → UnitaryProgram (tensorMemory D)) (place : Local → Gate)
    (hp : ∀ g, (act (place g)).toOperator = orderedLift D r (localAct g).toOperator)
    {xs ys : List Local} (h : denote localAct xs = denote localAct ys) (pre post : List Gate) :
    denote act (pre ++ xs.map place ++ post) = denote act (pre ++ ys.map place ++ post) := by
  apply denote_replace
  have lift := denote_map localAct act place (orderedLift D r).toMonoidHom hp
  exact (lift xs).trans ((congrArg (orderedLift D r) h).trans (lift ys).symm)

variable {operands : Gate → (k : ℕ) × (Fin k ↪ Fin n)}
  (localGate : (g : Gate) → UnitaryProgram (tensorMemory (D ∘ (operands g).2)))

/-- Whole-memory interpretation of a named instruction with its declared operands. -/
noncomputable abbrev instruction (g : Gate) := onRegister D (operands g).2 (localGate g)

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

/-- Lists inducing the same channel yield identical terminal outputs in any classical store. -/
theorem outputKernel_compile_eq_of_toChannel_eq [DecidableEq Store] {xs ys : List Gate}
    (h : (program (instruction localGate) xs).toChannel =
      (program (instruction localGate) ys).toChannel) :
    ((DynamicCircuit.ofList xs).compile localGate readout).outputKernel =
      ((DynamicCircuit.ofList ys).compile localGate readout).outputKernel := by
  apply wp_eq_iff_outputKernel_eq.mp
  funext B σ
  rw [wp_compile_ofList, wp_compile_ofList, h]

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
