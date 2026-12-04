/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Program/FrameParameters.lean (Prog.AvoidsRegister and krausFrame_of_parameters)

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Command.Initialization
public import FQFP.QuantumProgram.Command.StoreLens
public import FQFP.QuantumProgram.Semantics.Frame.Kraus

/-!
# From register supports to program frames

The constructors witness the local implementation of each evaluated quantum instruction.
Sequential composition, conditionals and loops carry these witnesses through control flow.
-/

@[expose] public section

open CategoryTheory Qudit

namespace QuantumProgram.Command

section Ordered

variable {S : Type*} {n k : ℕ} (D : Fin n → Qudit) (cells : S → Fin k → Fin n)

/-- A whole-memory Kraus frame follows from commutation with the acted-on register algebra. -/
theorem KrausFrame.measureOn {m : ℕ} (I : ∀ σ, Function.Injective (cells σ) →
    Instrument (tensorMemory (D ∘ cells σ)) (tensorMemory (D ∘ cells σ)) (Fin m))
    (upd : Fin m → S → S) (K : S → Operator (tensorMemory D))
    (hc : ∀ σ (hi : Function.Injective (cells σ)) X, Commute (orderedLift D ⟨cells σ, hi⟩ X) (K σ))
    (hw : ∀ i σ, K (upd i σ) = K σ) : (Command.measureOn D cells I upd).KrausFrame K :=
  ⟨fun σ hi i ρ => LinearMap.congr_fun (orderedSuperoperator_commute_of_commute D
    ⟨cells σ, hi⟩ (K σ) (hc σ hi) ((I σ hi).branch i)).eq ρ, hw⟩

/-- The unitary frame only checks the lifted local gate on stores with distinct operands. -/
theorem KrausFrame.unitaryOn (U : ∀ σ, Function.Injective (cells σ) →
    End (tensorMemory (D ∘ cells σ)))
    [∀ σ hi, DaggerCategory.IsUnitary (U σ hi).asHom] (K : S → Operator (tensorMemory D))
    (hc : ∀ σ (hi : Function.Injective (cells σ)),
      Commute (orderedLift D ⟨cells σ, hi⟩ (endAlgEquiv _ (U σ hi))) (K σ)) :
    (Command.unitaryOn D cells U).KrausFrame K :=
  unitary_of_commute cells (fun σ hi => .liftGate (orderedLift D ⟨cells σ, hi⟩) (U σ hi)) K hc

/-- Initialization preserves any frame commuting with its selected register algebra. -/
theorem KrausFrame.initializeOn (p : S → Fin k ↪ Fin n)
    (τ : (σ : S) → Density (tensorMemory (D ∘ p σ))) (K : S → Operator (tensorMemory D))
    (hc : ∀ σ X, Commute (orderedLift D (p σ) X) (K σ)) :
    (Command.initializeOn D p τ).KrausFrame K :=
  fun σ ρ => LinearMap.congr_fun (orderedSuperoperator_commute_of_commute D (p σ) (K σ)
    (hc σ) (QuantumChannel.replacement _ (τ σ)).toSuperoperator).eq ρ

end Ordered

variable {S E : Type*} {n : ℕ} (D : Fin n → Qudit)

/-- Every executed quantum primitive acts on cells outside the indicated support. -/
inductive AvoidsRegister (support : S → Set (Fin n)) : Command S (Fin n) (tensorMemory D) → Prop
  /-- Skipping touches no register. -/
  | skip : AvoidsRegister support .skip
  /-- A classical assignment touches no quantum cells. -/
  | assign (f : S → S) : AvoidsRegister support (.assign f)
  /-- A reset may select a different number of disjoint cells at each store. -/
  | initializeCells (τ : (i : Fin n) → Density (D i)) (s : S → Finset (Fin n))
      (hd : ∀ σ i, i ∈ s σ → i ∉ support σ) : AvoidsRegister support (initializeCellsOn τ s)
  /-- All cells on which the channel acts are outside the frame. -/
  | channel {k : ℕ} (p : S → Fin k ↪ Fin n)
      (Φ : (σ : S) → QuantumChannel (tensorMemory (D ∘ p σ)) (tensorMemory (D ∘ p σ)))
      (hd : ∀ σ j, p σ j ∉ support σ) :
      AvoidsRegister support (.channel (fun σ => orderedChannel D (p σ) (Φ σ)))
  /-- Check the support of the gate whenever the evaluated tuple is distinct. -/
  | unitary {k : ℕ} (p : S → Fin k → Fin n) (U : ∀ σ, Function.Injective (p σ) →
      End (tensorMemory (D ∘ p σ)))
      [∀ σ hi, DaggerCategory.IsUnitary (U σ hi).asHom]
      (hd : ∀ σ, Function.Injective (p σ) → ∀ j, p σ j ∉ support σ) :
      AvoidsRegister support (unitaryOn D p U)
  /-- The instrument operates on a disjoint register at each executable store. -/
  | measure {k m : ℕ} (p : S → Fin k → Fin n) (I : ∀ σ, Function.Injective (p σ) →
      Instrument (tensorMemory (D ∘ p σ)) (tensorMemory (D ∘ p σ)) (Fin m))
      (upd : Fin m → S → S) (hd : ∀ σ, Function.Injective (p σ) → ∀ j, p σ j ∉ support σ) :
      AvoidsRegister support (measureOn D p I upd)
  /-- Both commands of a sequence avoid the support. -/
  | seq {p q} : AvoidsRegister support p → AvoidsRegister support q →
      AvoidsRegister support (.seq p q)
  /-- Both conditional branches avoid the support. -/
  | ite {p q} (b : S → Bool) : AvoidsRegister support p → AvoidsRegister support q →
      AvoidsRegister support (.ite b p q)
  /-- Each execution of the body avoids the support. -/
  | whileDo {p} (b : S → Bool) : AvoidsRegister support p → AvoidsRegister support (.whileDo b p)

/-- Store remapping preserves which registers the command can act on. -/
theorem AvoidsRegister.mapStore {T : Type*} {p : Command S (Fin n) (tensorMemory D)}
    {support : S → Set (Fin n)} (h : p.AvoidsRegister D support) (l : StoreLens T S) :
    (p.mapStore l).AvoidsRegister D (support ∘ l.get) := by
  induction h with
  | skip => exact .skip
  | assign f => exact .assign _
  | initializeCells τ s hd => exact .initializeCells τ (s ∘ l.get) fun σ => hd (l.get σ)
  | channel p Φ hd =>
    exact .channel (p ∘ l.get) (fun σ => Φ (l.get σ)) (fun σ => hd (l.get σ))
  | unitary p U hd => exact .unitary (p ∘ l.get) (fun σ => U (l.get σ)) fun σ => hd (l.get σ)
  | measure p I upd hd =>
    exact .measure (p ∘ l.get) (fun σ => I (l.get σ))
      (fun i σ => l.put σ (upd i (l.get σ))) (fun σ => hd (l.get σ))
  | seq _ _ h₁ h₂ => exact .seq h₁ h₂
  | ite b _ _ h₁ h₂ => exact .ite (b ∘ l.get) h₁ h₂
  | whileDo b _ h => exact .whileDo (b ∘ l.get) h

/-- Register disjointness and preservation of classical parameters establish a Kraus frame
for the whole program. The operator may depend on the value of those parameters. -/
theorem krausFrame_of_parameters {p : Command S (Fin n) (tensorMemory D)} (e : S → E)
    (support : E → Set (Fin n)) (K : E → Operator (tensorMemory D))
    (locality : ∀ a {k : ℕ} (r : Fin k ↪ Fin n), (∀ j, r j ∉ support a) →
      ∀ X, Commute (orderedLift D r X) (K a))
    (hq : p.AvoidsRegister D (support ∘ e)) (hp : p.PreservesParameters e) :
    p.KrausFrame (K ∘ e) := by
  induction hq with
  | skip => trivial
  | assign f => exact fun σ => congrArg K (hp σ)
  | initializeCells τ s hd =>
    intro σ
    let r := ((s σ).orderEmbOfFin rfl).toEmbedding
    have he : orderedInitialize D r (registerProductDensity (D ∘ r) (fun i => τ (r i))) =
        initializeCells D τ (s σ) := by
      rw [orderedInitialize_product, Finset.map_orderEmbOfFin_univ]
    change Function.Commute (initializeCells D τ (s σ)).toSuperoperator _
    rw [← he]
    exact fun ρ => LinearMap.congr_fun (orderedSuperoperator_commute_of_commute D r _
      (locality (e σ) r (fun j => hd σ _ ((s σ).orderEmbOfFin_mem rfl j))) _).eq ρ
  | channel p Φ hd =>
    exact fun σ ρ => LinearMap.congr_fun (orderedSuperoperator_commute_of_commute D (p σ) _
      (locality (e σ) (p σ) (hd σ)) (Φ σ).toSuperoperator).eq ρ
  | unitary p U hd =>
    exact KrausFrame.unitaryOn D p U _ fun σ hi =>
      locality (e σ) ⟨p σ, hi⟩ (hd σ hi) _
  | measure p I upd hd =>
    exact KrausFrame.measureOn D p I upd _ (fun σ hi => locality (e σ) ⟨p σ, hi⟩ (hd σ hi))
      (fun i σ => congrArg K (hp i σ))
  | seq _ _ ihp ihq | ite _ _ _ ihp ihq => exact ⟨ihp hp.1, ihq hp.2⟩
  | whileDo _ _ ih => exact ih hp

end QuantumProgram.Command

namespace QuantumProgram

/-- A command whose quantum actions are confined to its declared register support. -/
structure RegisterCommand (S : Type*) {n : ℕ} (D : Fin n → Qudit) where
  /-- The physical cells that the command may act on. -/
  support : Finset (Fin n)
  /-- The executable command on the whole memory. -/
  command : Command S (Fin n) (tensorMemory D)
  /-- Its local implementations avoid every cell outside the declared support. -/
  avoidsOutsideSupport : command.AvoidsRegister D fun _ => {i | i ∉ support}

end QuantumProgram
