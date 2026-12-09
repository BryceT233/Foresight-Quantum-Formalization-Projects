/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine.Cost
public import FQFP.QuantumProgram.Semantics.Cost.Bounds
public import FQFP.QuantumProgram.Semantics.Frame.Register
public import FQFP.QuantumProgram.Logic.StoreLens

/-!
# Finite dynamic circuits on ordered registers

The native gate alphabet determines each instruction's ordered operands. The syntax retains
these operands and gate identities through measurement and classical branching. Compilation
interprets each gate as a local unitary program and each measurement label as an instrument
with a classical store update. Static queries only inspect the labels and operands.
-/

@[expose] public section

open Qudit

namespace QuantumProgram

/-- Instruments on an ordered selection of sites, indexed by their number of outcomes. -/
abbrev RegisterInstrument {n : ℕ} (D : Fin n → Qudit) {k : ℕ} (r : Fin k ↪ Fin n) (m : ℕ) :=
  Instrument (tensorMemory (D ∘ r)) (tensorMemory (D ∘ r)) (Fin m)

/-- The local instrument and classical writeback specified by a measurement label.
Circuits with freely chosen updates can also use this structure directly as their label type. -/
structure RegisterReadout (Store : Type*) {n : ℕ} (D : Fin n → Qudit) {k : ℕ}
    (r : Fin k ↪ Fin n) (m : ℕ) where
  /-- Instrument acting on the selected sites. -/
  instrument : RegisterInstrument D r m
  /-- Record the observed outcome in the classical store. -/
  update : Fin m → Store → Store

/-- A loop-free circuit with named gates, local measurements and classical control. -/
inductive DynamicCircuit (Store : Type*) {n : ℕ}
    (Measurement : {k : ℕ} → (Fin k ↪ Fin n) → ℕ → Type*) {Gate : Type*}
    (operands : Gate → (k : ℕ) × (Fin k ↪ Fin n)) where
  /-- The empty circuit. -/
  | skip
  /-- One instruction from the native gate alphabet. -/
  | gate (g : Gate)
  /-- Measure the selected sites and write the outcome into the store. -/
  | measure {k m : ℕ} (r : Fin k ↪ Fin n) (label : Measurement r m)
  /-- Run the circuits in sequence. -/
  | seq (first second : DynamicCircuit Store (@Measurement) operands)
  /-- Select a circuit by testing the classical store. -/
  | ite (guard : Store → Bool) (yes no : DynamicCircuit Store (@Measurement) operands)

namespace DynamicCircuit

variable {Store Gate : Type*} {n : ℕ} {Measurement : {k : ℕ} → (Fin k ↪ Fin n) → ℕ → Type*}
  {operands : Gate → (k : ℕ) × (Fin k ↪ Fin n)}

/-- Observable native instructions in a circuit execution. -/
inductive Event (Gate : Type*) {n : ℕ}
    (Measurement : {k : ℕ} → (Fin k ↪ Fin n) → ℕ → Type*) where
  /-- The native gate label, including its declared operands. -/
  | gate (label : Gate)
  /-- The selected operands and native label of an executed readout. -/
  | readout {k m : ℕ} (r : Fin k ↪ Fin n) (label : Measurement r m)

/-- Execute a list of native gates in order. -/
def ofList (gs : List Gate) : DynamicCircuit Store Measurement operands :=
  gs.foldr (fun g rest => .seq (.gate g) rest) .skip

/-- All wires mentioned by the circuit, including both arms of each conditional. -/
def support : DynamicCircuit Store Measurement operands → Finset (Fin n)
  | .skip => ∅
  | .gate g => Finset.univ.map (operands g).2
  | .measure r _ => Finset.univ.map r
  | .seq p q | .ite _ p q => p.support ∪ q.support

/-- A wire appears in a straight-line circuit exactly when an instruction mentions it. -/
theorem mem_support_ofList (gs : List Gate) (i : Fin n) :
    i ∈ (ofList (Store := Store) (Measurement := Measurement) (operands := operands) gs).support ↔
      ∃ g ∈ gs, i ∈ Set.range (operands g).2 := by
  induction gs with
  | nil => simp [ofList, support]
  | cons g gs ih =>
    change i ∈ Finset.univ.map (operands g).2 ∪ (ofList gs).support ↔ _
    simp [ih, Set.mem_range, eq_comm]

/-- Static budget for an execution. Gates and readouts carry prices, sequences add, and a
conditional reserves the larger branch budget. -/
def resourceBound (price : Gate → ℕ)
    (readout : ∀ {k m} (r : Fin k ↪ Fin n), Measurement r m → ℕ) :
    DynamicCircuit Store Measurement operands → ℕ
  | .skip => 0
  | .gate g => price g
  | .measure r label => readout r label
  | .seq p q => p.resourceBound price readout + q.resourceBound price readout
  | .ite _ p q => max (p.resourceBound price readout) (q.resourceBound price readout)

/-- A gate list has exactly its additive instruction cost under any readout pricing. -/
theorem resourceBound_ofList (gs : List Gate) (price : Gate → ℕ)
    (readout : ∀ {k m} (r : Fin k ↪ Fin n), Measurement r m → ℕ) :
    (ofList (Store := Store) (Measurement := Measurement) (operands := operands) gs).resourceBound
      price readout = StraightLine.weightedCost price gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact congrArg (price g + ·) ih

/-- A static upper bound on the number of selected native gates along any one execution. -/
def gateCountBound (select : Gate → Bool) (c : DynamicCircuit Store Measurement operands) : ℕ :=
  c.resourceBound (fun g => if select g then 1 else 0) (fun _ _ => 0)

/-- On a straight-line gate list the bound counts exactly the selected instructions. -/
theorem gateCountBound_ofList (gs : List Gate) (select : Gate → Bool) :
    (ofList (Store := Store) (Measurement := Measurement) (operands := operands) gs).gateCountBound
      select = gs.countP select := by
  rw [gateCountBound, resourceBound_ofList, StraightLine.weightedCost_eq_countP]

/-- Replacing a block saves the same number of selected gates in every list context. -/
theorem gateCountBound_replace_ofList (select : Gate → Bool) {xs ys : List Gate} {saved : ℕ}
    (h : xs.countP select = ys.countP select + saved) (pre post : List Gate) :
    (ofList (Store := Store) (Measurement := Measurement) (operands := operands)
      (pre ++ xs ++ post)).gateCountBound select =
    (ofList (Store := Store) (Measurement := Measurement) (operands := operands)
      (pre ++ ys ++ post)).gateCountBound select + saved := by
  simp only [gateCountBound_ofList, List.countP_append, h]
  lia

variable {D : Fin n → Qudit}
  (localGate : (g : Gate) → UnitaryProgram (tensorMemory (D ∘ (operands g).2)))
  (localMeasure : ∀ {k m} (r : Fin k ↪ Fin n), Measurement r m → RegisterReadout Store D r m)

/-- Compile each native gate as one local unitary instruction on its declared operands. -/
noncomputable def compile :
    DynamicCircuit Store Measurement operands → Command Store (Fin n) (tensorMemory D)
  | .skip => .skip
  | .gate g => .unitaryOnRegister D (operands g).2 (localGate g).denoteEnd
  | .measure r label =>
      let readout := localMeasure r label
      .measureOnRegister D r readout.instrument readout.update
  | .seq p q => .seq (compile p) (compile q)
  | .ite b p q => .ite b (compile p) (compile q)

/-- Compiling a gate list sequences the individual compiled gates in the same order. -/
theorem compile_ofList (gs : List Gate) :
    (ofList gs).compile localGate localMeasure =
      .forList gs (fun g => (gate g).compile localGate localMeasure) :=
  (List.foldr_hom (compile localGate localMeasure) (fun _ _ => rfl)).symm

/-- Gates and readouts use injective placements, and both conditional branches are finite. -/
theorem lossless_compile (c : DynamicCircuit Store Measurement operands) :
    Lossless (c.compile localGate localMeasure) := by
  induction c with
  | skip => exact Lossless.skip
  | gate g => exact Lossless.unitary _ (fun _ => (operands g).2.injective)
  | measure r _ => exact Lossless.measure _ _ (fun _ => r.injective)
  | seq _ _ hp hq => exact hp.seq hq
  | ite b _ _ hp hq => exact Lossless.ite b hp hq

/-- Compiled circuits satisfy safe partial correctness for the identity observation. -/
theorem validSafePar_compile (c : DynamicCircuit Store Measurement operands) :
    validSafePar Assertion.identity (c.compile localGate localMeasure) Assertion.identity :=
  (validSafePar_identity_iff _).mpr
    (c.lossless_compile localGate localMeasure).addressFaultMass_eq_zero

/-- Compile while retaining each executed native event in an accumulator. The accumulator
can store the event trace itself or fold each event into a resource count. -/
noncomputable def compileWithAccounting {R : Type*}
    (record : Event Gate Measurement → R → R) :
    DynamicCircuit Store Measurement operands → Command (Store × R) (Fin n) (tensorMemory D)
  | .skip => .skip
  | .gate g =>
    (Command.assign fun σ : Store × R => (σ.1, record (.gate g) σ.2)).seq
      ((.gate g : DynamicCircuit Store Measurement operands).compile localGate localMeasure
        |>.liftStore WritableStoreLens.fst)
  | .measure r label =>
    (Command.assign fun σ : Store × R => (σ.1, record (.readout r label) σ.2)).seq
      ((.measure r label : DynamicCircuit Store Measurement operands)
        |>.compile localGate localMeasure
        |>.liftStore WritableStoreLens.fst)
  | .seq p q => .seq (compileWithAccounting record p) (compileWithAccounting record q)
  | .ite b p q =>
    .ite (b ∘ Prod.fst) (compileWithAccounting record p) (compileWithAccounting record q)

/-- Accounting preserves the weakest precondition of every effect on the original store. -/
theorem wp_compileWithAccounting {R : Type*} (record : Event Gate Measurement → R → R)
    (c : DynamicCircuit Store Measurement operands) (B : Assertion Store (tensorMemory D)) :
    wp (c.compileWithAccounting localGate localMeasure record) (B ∘ Prod.fst) =
      wp (c.compile localGate localMeasure) B ∘ Prod.fst := by
  induction c generalizing B with
  | skip => simp only [compileWithAccounting, compile, wp_skip]
  | gate | measure =>
    simp only [compileWithAccounting, wp_seq, wp_assign, wp_mapStore_fst]
    rfl
  | seq p q hp hq => simp only [compileWithAccounting, compile, wp_seq, hp, hq]
  | ite b p q hp hq =>
    funext σ
    simp only [compileWithAccounting, compile, wp_ite, hp, hq, Function.comp_apply]

/-- A gate list records its native labels exactly once in execution order. This applies to
arbitrary effects that can inspect the resulting accumulator. -/
theorem wp_compileWithAccounting_ofList {R : Type*} (record : Event Gate Measurement → R → R)
    (gs : List Gate) (B : Assertion (Store × R) (tensorMemory D)) (σ : Store) (r : R) :
    wp ((ofList gs).compileWithAccounting localGate localMeasure record) B (σ, r) =
      wp ((ofList gs).compile localGate localMeasure)
        (fun τ => B (τ, gs.foldl (fun acc g => record (.gate g) acc) r)) σ := by
  induction gs generalizing r with
  | nil =>
    simp only [ofList, List.foldr_nil, compileWithAccounting, compile, wp_skip, List.foldl_nil]
  | cons g gs ih =>
    simp only [ofList, List.foldr_cons, compileWithAccounting, compile, wp_seq, wp_assign,
      Function.comp_apply, List.foldl_cons]
    rw [Command.unitaryOnRegister, Command.unitaryOnEmbedding, Command.unitaryOn, Command.liftStore,
      Command.mapStore, wp_unitary, wp_unitary]
    simp only [Assertion.unitaryPre, Function.comp_apply, dite_eq_left (operands g).2.injective]
    exact congrArg (channelEffect _) (ih _)

/-- Realized resource cost of a native event, before its label is interpreted as an operator. -/
def Event.cost (price : Gate → ℕ)
    (readout : ∀ {k m} (r : Fin k ↪ Fin n), Measurement r m → ℕ) :
    Event Gate Measurement → ℕ
  | .gate g => price g
  | .readout r label => readout r label

/-- Compile a circuit with a counter for its realized native resource cost. -/
noncomputable def compileWithCost (price : Gate → ℕ)
    (readout : ∀ {k m} (r : Fin k ↪ Fin n), Measurement r m → ℕ)
    (c : DynamicCircuit Store Measurement operands) :
    Command (Store × ℕ) (Fin n) (tensorMemory D) :=
  c.compileWithAccounting localGate localMeasure
    (fun event cost => cost + event.cost price readout)

/-- On a straight-line circuit the compiled counter increases by the exact static gate cost. -/
theorem wp_compileWithCost_ofList (price : Gate → ℕ)
    (readout : ∀ {k m} (r : Fin k ↪ Fin n), Measurement r m → ℕ)
    (gs : List Gate) (B : Assertion (Store × ℕ) (tensorMemory D)) (σ : Store) (cost : ℕ) :
    wp ((ofList gs).compileWithCost localGate localMeasure price readout) B (σ, cost) =
      wp ((ofList gs).compile localGate localMeasure)
        (fun τ => B (τ, cost + StraightLine.weightedCost price gs)) σ := by
  rw [compileWithCost, wp_compileWithAccounting_ofList]
  simp only [Event.cost, StraightLine.foldl_add_weightedCost]

/-- Pricing selected gates at one increments the compiled counter by their total count. -/
theorem wp_compileWithCost_ofList_countP (select : Gate → Bool)
    (readout : ∀ {k m} (r : Fin k ↪ Fin n), Measurement r m → ℕ)
    (gs : List Gate) (B : Assertion (Store × ℕ) (tensorMemory D)) (σ : Store) (cost : ℕ) :
    wp ((ofList gs).compileWithCost localGate localMeasure
      (fun g => if select g then 1 else 0) readout) B (σ, cost) =
      wp ((ofList gs).compile localGate localMeasure)
        (fun τ => B (τ, cost + gs.countP select)) σ := by
  rw [wp_compileWithCost_ofList, StraightLine.weightedCost_eq_countP]

/-- A circuit's static resource budget bounds the expected cost per unit of input trace when
its instruction and readout prices cover the corresponding compiled primitives. -/
theorem costBound_compile_of_prices (c : DynamicCircuit Store Measurement operands)
    (price : Gate → ℕ) (readout : ∀ {k m} (r : Fin k ↪ Fin n), Measurement r m → ℕ)
    (model : CostModel (tensorMemory D))
    (hg : ∀ g, model.unitaryCost (.liftGate (orderedLift D (operands g).2) (localGate g).denoteEnd)
      ≤ price g)
    (hm : ∀ {k m} (r : Fin k ↪ Fin n) (label : Measurement r m),
      model.measurementCost (orderedInstrument D r (localMeasure r label).instrument) ≤
        readout r label) :
    CostBound model (c.compile localGate localMeasure) (c.resourceBound price readout) := by
  induction c with
  | skip => simpa only [compile, resourceBound, Nat.cast_zero] using CostBound.skip model
  | gate g =>
    apply CostBound.unitary
    intro σ hi
    exact_mod_cast hg g
  | measure r label =>
    apply CostBound.measure
    intro σ hi
    exact_mod_cast hm r label
  | seq p q hp hq => simpa only [compile, resourceBound, Nat.cast_add] using hp.seq hq
  | ite b p q hp hq => simpa only [compile, resourceBound, Nat.cast_max] using hp.ite b hq

/-- The compiled command obeys the static count whenever its primitive prices do. -/
theorem costBound_compile (c : DynamicCircuit Store Measurement operands)
    (select : Gate → Bool) (model : CostModel (tensorMemory D))
    (hg : ∀ g, model.unitaryCost (.liftGate (orderedLift D (operands g).2) (localGate g).denoteEnd)
      ≤ (if select g then 1 else 0))
    (hm : ∀ {m} (I : Instrument (tensorMemory D) (tensorMemory D) (Fin m)),
      model.measurementCost I = 0) :
    CostBound model (c.compile localGate localMeasure) (c.gateCountBound select) := by
  exact costBound_compile_of_prices localGate localMeasure c _ (fun _ _ => 0) model hg
    (fun r label => (hm (orderedInstrument D r (localMeasure r label).instrument)).le)

/-- Compiling a circuit preserves any register disjoint from its syntactic support. -/
theorem avoidsRegister_compile (c : DynamicCircuit Store Measurement operands)
    (R : Finset (Fin n))
    (hd : Disjoint c.support R) :
    (c.compile localGate localMeasure).AvoidsRegister D (fun _ => ↑R) := by
  induction c with
  | skip => exact .skip
  | gate g =>
    apply Command.AvoidsRegister.unitary
    exact fun _ _ j => Finset.disjoint_left.mp hd (Finset.mem_map_of_mem _ (Finset.mem_univ j))
  | measure r label =>
    apply Command.AvoidsRegister.measure
    exact fun _ _ j => Finset.disjoint_left.mp hd (Finset.mem_map_of_mem _ (Finset.mem_univ j))
  | seq p q hp hq =>
    exact .seq (hp (Finset.disjoint_union_left.mp hd).1) (hq (Finset.disjoint_union_left.mp hd).2)
  | ite b p q hp hq =>
    exact .ite b (hp (Finset.disjoint_union_left.mp hd).1) (hq (Finset.disjoint_union_left.mp hd).2)

/-- Compile a circuit together with a proof of the physical cells it can access. -/
noncomputable def compileRegister (c : DynamicCircuit Store Measurement operands) :
    RegisterCommand Store D where
  support := c.support
  command := c.compile localGate localMeasure
  avoidsOutsideSupport := by
    classical
    simpa only [Finset.coe_compl, Set.compl_def, Finset.mem_coe] using
      c.avoidsRegister_compile localGate localMeasure c.supportᶜ disjoint_compl_right

/-- Recording executed events in classical storage does not enlarge the quantum support. -/
theorem avoidsRegister_compileWithAccounting {R : Type*}
    (record : Event Gate Measurement → R → R) (c : DynamicCircuit Store Measurement operands)
    (untouched : Finset (Fin n)) (hd : Disjoint c.support untouched) :
    (c.compileWithAccounting localGate localMeasure record).AvoidsRegister D
      (fun _ => ↑untouched) := by
  induction c with
  | skip => exact .skip
  | gate g =>
    have h := avoidsRegister_compile localGate localMeasure (.gate g) untouched hd
    exact .seq (.assign _) (Command.AvoidsRegister.mapStore D h StoreLens.fst)
  | measure r label =>
    have h := avoidsRegister_compile localGate localMeasure (.measure r label) untouched hd
    exact .seq (.assign _) (Command.AvoidsRegister.mapStore D h StoreLens.fst)
  | seq p q hp hq =>
    exact .seq (hp (Finset.disjoint_union_left.mp hd).1) (hq (Finset.disjoint_union_left.mp hd).2)
  | ite b p q hp hq =>
    exact .ite _ (hp (Finset.disjoint_union_left.mp hd).1) (hq (Finset.disjoint_union_left.mp hd).2)

/-- Compile with a native resource counter while retaining the certified quantum support. -/
noncomputable def compileRegisterWithCost (price : Gate → ℕ)
    (readout : ∀ {k m} (r : Fin k ↪ Fin n), Measurement r m → ℕ)
    (c : DynamicCircuit Store Measurement operands) : RegisterCommand (Store × ℕ) D where
  support := c.support
  command := c.compileWithCost localGate localMeasure price readout
  avoidsOutsideSupport := by
    classical
    simpa only [compileWithCost, Finset.coe_compl, Set.compl_def, Finset.mem_coe] using
      c.avoidsRegister_compileWithAccounting localGate localMeasure
        (fun event cost => cost + event.cost price readout) c.supportᶜ disjoint_compl_right

end DynamicCircuit

end QuantumProgram
