/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for command syntax, configurations and ordered one-step execution.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Program/Syntax.lean
Qhl/Program/State.lean
Qhl/Program/Step.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Command.Measurement
public import FQFP.QuantumProgram.Circuit.Unitary

/-!
# Small-step execution with classical control

The control and sequencing clauses follow `Qhl/Program/Step.lean`. The execution language
applies whole-memory operations. The checked global primitives use their address tuples for
runtime alias checks. The local interfaces `Command.unitaryOn` and `Command.measureOn`
construct these operations from the evaluated ordered tensor register.
-/

@[expose] public section

open Qudit

namespace QuantumProgram

/-- Commands on a classical store and a fixed quantum memory with named cells. -/
inductive Command (Store Cell : Type*) (H : Qudit) where
  /-- Terminate successfully without modifying the state. -/
  | skip
  /-- Update the classical store. -/
  | assign (f : Store → Store)
  /-- Apply an evaluated whole-memory channel. -/
  | channel (f : Store → QuantumChannel H H)
  /-- Apply a whole-memory unitary after checking a tuple of addresses for aliases. -/
  | checkedGlobalUnitary {k : ℕ} (r : Store → Fin k → Cell)
      (gate : ∀ σ, Function.Injective (r σ) → UnitaryProgram H)
  /-- Apply a whole-memory instrument after an alias check and record the outcome. -/
  | checkedGlobalMeasure {k m : ℕ} (r : Store → Fin k → Cell)
      (instrument : ∀ σ, Function.Injective (r σ) → Instrument H H (Fin m))
      (update : Fin m → Store → Store)
  /-- Execute the second command after the first finishes. -/
  | seq (first second : Command Store Cell H)
  /-- Select a continuation using the classical store. -/
  | ite (guard : Store → Bool) (yes no : Command Store Cell H)
  /-- Repeat the body while the classical guard holds. -/
  | whileDo (guard : Store → Bool) (body : Command Store Cell H)

/-- The remaining command (`none` at termination) and the weighted classical–quantum state. -/
structure Configuration (Store Cell : Type*) (H : Qudit) where
  /-- The command still to be executed. -/
  control : Option (Command Store Cell H)
  /-- The classical store and the positive operator at this occurrence. -/
  state : CQState Store H

variable {Store Cell : Type*} {H : Qudit}

/-- Every assignment and measurement write-back in the command preserves the given
classical parameter, including writes nested under conditionals and loops. -/
def Command.PreservesParameters {P : Type*} (p : Command Store Cell H) (read : Store → P) : Prop :=
  match p with
  | .skip | .channel _ | .checkedGlobalUnitary _ _ => True
  | .assign f => ∀ σ, read (f σ) = read σ
  | .checkedGlobalMeasure _ _ upd => ∀ i σ, read (upd i σ) = read σ
  | .seq p q | .ite _ p q => p.PreservesParameters read ∧ q.PreservesParameters read
  | .whileDo _ body => body.PreservesParameters read

/-- Every command preserves a constant classical parameter. -/
theorem Command.preservesParameters_const {P : Type*} (p : Command Store Cell H) (a : P) :
    p.PreservesParameters (fun _ => a) := by
  induction p <;> simp_all [PreservesParameters]

/-- Attach a continuation to the result of a step of the first command. -/
def Configuration.seqWith (c : Configuration Store Cell H) (q : Command Store Cell H) :
    Configuration Store Cell H :=
  ⟨some (c.control.elim q (·.seq q)), c.state⟩

/-- One branch of a command step, acting linearly on the input quantum operator. -/
structure Transition (Store Cell : Type*) (H : Qudit) where
  /-- The remaining command, or successful completion of this branch. -/
  control : Option (Command Store Cell H)
  /-- The store after this step. -/
  store : Store
  /-- The completely positive action of this branch. -/
  process : CPMap H H

/-- Apply the branch action to the input operator. -/
def Transition.apply (t : Transition Store Cell H) (s : CQState Store H) :
    Configuration Store Cell H :=
  ⟨t.control, ⟨t.store, t.process.toSuperoperator s.op,
    t.process.completelyPositive.isPositive _ s.positive⟩⟩

/-- Attach a continuation to a transition of the first command. -/
def Transition.seqWith (t : Transition Store Cell H) (q : Command Store Cell H) :
    Transition Store Cell H :=
  { t with control := some (t.control.elim q (·.seq q)) }

/-- Ordered symbolic branches at this store. The absence of a branch list records an
address fault before any action. A branch with no remaining control records success. -/
noncomputable def Command.transitions : Command Store Cell H → Store →
    Option (List (Transition Store Cell H))
  | .skip, σ => some [⟨none, σ, CPMap.id H⟩]
  | .assign f, σ => some [⟨none, f σ, CPMap.id H⟩]
  | .channel f, σ => some [⟨none, σ, (f σ).toCPMap⟩]
  | .checkedGlobalUnitary r U, σ => open Classical in
    if h : Function.Injective (r σ) then some [⟨none, σ, (U σ h).toChannel.toCPMap⟩] else none
  | .checkedGlobalMeasure r I upd, σ => open Classical in
    if h : Function.Injective (r σ) then
      some (List.ofFn fun i => ⟨none, upd i σ, (I σ h).operation i⟩)
    else none
  | .seq p q, σ => (p.transitions σ).map (List.map (·.seqWith q))
  | .ite b p q, σ => some [⟨some (if b σ then p else q), σ, CPMap.id H⟩]
  | .whileDo b p, σ => some
      [⟨if b σ then some (p.seq (.whileDo b p)) else none, σ, CPMap.id H⟩]

/-- Ordered one-step successors obtained by acting on the input state. -/
noncomputable def Command.step (p : Command Store Cell H) (s : CQState Store H) :
    List (Configuration Store Cell H) :=
  ((p.transitions s.store).getD []).map (·.apply s)

/-- A skip terminates in the input state. -/
@[simp] theorem Command.step_skip (s : CQState Store H) :
    (Command.skip : Command Store Cell H).step s = [⟨none, s⟩] := rfl

/-- Assignment changes only the classical store. -/
@[simp] theorem Command.step_assign (f : Store → Store) (s : CQState Store H) :
    (Command.assign f : Command Store Cell H).step s =
      [⟨none, { s with store := f s.store }⟩] := rfl

/-- A channel acts on the whole-memory quantum operator. -/
@[simp] theorem Command.step_channel (f : Store → QuantumChannel H H) (s : CQState Store H) :
    (Command.channel f : Command Store Cell H).step s = [⟨none, s.map (f s.store)⟩] := rfl

/-- A checked unitary has a successor exactly when its addresses are distinct. -/
@[simp] theorem Command.step_checkedGlobalUnitary {k : ℕ} (r : Store → Fin k → Cell)
    (U : ∀ σ, Function.Injective (r σ) → UnitaryProgram H) (s : CQState Store H) :
    (Command.checkedGlobalUnitary r U).step s = open Classical in
      if h : Function.Injective (r s.store) then [⟨none, s.map (U s.store h).toChannel⟩]
      else [] := by
  classical
  by_cases h : Function.Injective (r s.store)
  · simp only [step, transitions, dite_eq_left h, Option.getD_some, List.map_cons, List.map_nil]
    rfl
  · simp [step, transitions, h]

/-- A checked measurement returns its branches in outcome order. -/
@[simp] theorem Command.step_checkedGlobalMeasure {k m : ℕ} (r : Store → Fin k → Cell)
    (I : ∀ σ, Function.Injective (r σ) → Instrument H H (Fin m))
    (upd : Fin m → Store → Store) (s : CQState Store H) :
    (Command.checkedGlobalMeasure r I upd).step s =
      (measurementSuccessors r I upd s).map (⟨none, ·⟩) := by
  classical
  by_cases h : Function.Injective (r s.store) <;>
    simp [step, transitions, measurementSuccessors, h, List.map_ofFn,
      Function.comp_def, Transition.apply, measurementBranch]

/-- A sequence attaches its continuation to each branch of the first step. -/
@[simp] theorem Command.step_seq (p q : Command Store Cell H) (s : CQState Store H) :
    (p.seq q).step s = (p.step s).map (·.seqWith q) := by
  unfold step
  rw [transitions]
  cases p.transitions s.store with
  | none => rfl
  | some ts =>
    simp only [Option.map_some, Option.getD_some, List.map_map]
    rfl

/-- A conditional chooses a continuation without changing the state. -/
@[simp] theorem Command.step_ite (b : Store → Bool) (p q : Command Store Cell H)
    (s : CQState Store H) :
    (Command.ite b p q).step s = [⟨some (if b s.store then p else q), s⟩] := rfl

/-- A loop evaluates its guard and either enters the body or terminates. -/
@[simp] theorem Command.step_whileDo (b : Store → Bool) (p : Command Store Cell H)
    (s : CQState Store H) :
    (Command.whileDo b p).step s =
      if b s.store then [⟨some (p.seq (.whileDo b p)), s⟩] else [⟨none, s⟩] := by
  cases h : b s.store <;>
    simp only [step, transitions, h, Bool.false_eq_true, ite_false, ite_true,
      Option.getD_some, List.map_cons, List.map_nil] <;> rfl

/-- Advance a running configuration. Completed configurations have no successors. -/
noncomputable def Configuration.next (c : Configuration Store Cell H) :
    List (Configuration Store Cell H) := c.control.elim [] (·.step c.state)

/-- The symbolic step reports an address fault at this store. -/
def Command.AddressFault (p : Command Store Cell H) (σ : Store) : Prop :=
  p.transitions σ = none

/-- Every failed alias check stops this execution branch before it can take a step. -/
theorem Command.step_eq_nil_of_addressFault {p : Command Store Cell H} {s : CQState Store H}
    (h : p.AddressFault s.store) : p.step s = [] := by
  simp [step, show p.transitions s.store = none from h]
/-- The two ways in which an execution can finish in finite time. -/
inductive ExitReason where
  /-- All instructions finished successfully. -/
  | success
  /-- The next quantum instruction selected a site more than once. -/
  | addressFault
  deriving DecidableEq

/-- The reason a branch stopped, if its current configuration has finished. -/
noncomputable def Configuration.exitReason (c : Configuration Store Cell H) : Option ExitReason :=
  match c.control with
  | none => some .success
  | some p => (p.transitions c.state.store).elim (some .addressFault) (fun _ => none)

/-- Every finite exit leaves no successor. -/
theorem Configuration.next_eq_nil_of_exitReason {c : Configuration Store Cell H}
    (h : c.exitReason.isSome) : c.next = [] := by
  obtain ⟨_ | p, s⟩ := c
  · rfl
  · cases hs : p.transitions s.store with
    | none => exact Command.step_eq_nil_of_addressFault hs
    | some _ => simp [exitReason, hs] at h

/-- The successful exits are exactly the configurations with no remaining control. -/
theorem Configuration.exitReason_eq_success (c : Configuration Store Cell H) :
    (c.exitReason == some .success) = c.control.isNone := by
  obtain ⟨_ | p, s⟩ := c
  · rfl
  · cases h : p.transitions s.store <;> simp [exitReason, h]

/-- A conditional enters the selected branch without modifying the state. -/
theorem Configuration.next_ite (b : Store → Bool) (p q : Command Store Cell H)
    (s : CQState Store H) :
    (Configuration.mk (some (.ite b p q)) s).next =
      [⟨some (if b s.store then p else q), s⟩] := rfl

/-- A true guard hands control to the body followed by the same loop. -/
theorem next_whileDo_of_true {b : Store → Bool} (p : Command Store Cell H)
    {s : CQState Store H} (hb : b s.store = true) :
    (Configuration.mk (some (.whileDo b p)) s).next =
      [(Configuration.mk (some p) s).seqWith (.whileDo b p)] := by
  simp [Configuration.next, Configuration.seqWith, hb]

/-- A false guard terminates the loop in the current state. -/
theorem next_whileDo_of_false {b : Store → Bool} (p : Command Store Cell H)
    {s : CQState Store H} (hb : b s.store = false) :
    (Configuration.mk (some (.whileDo b p)) s).next = [⟨none, s⟩] := by
  simp [Configuration.next, hb]

/-- Configurations at exactly the given depth, retaining branch order and multiplicity. -/
noncomputable def Configuration.frontier (c : Configuration Store Cell H) :
    ℕ → List (Configuration Store Cell H)
  | 0 => [c]
  | n + 1 => (c.frontier n).flatMap Configuration.next

/-- Resume execution at each occurrence of an intermediate frontier, in branch order. -/
theorem Configuration.frontier_add (c : Configuration Store Cell H) (m n : ℕ) :
    c.frontier (m + n) = (c.frontier m).flatMap (·.frontier n) := by
  induction n with
  | zero => simp [frontier]
  | succ n ih =>
    rw [Nat.add_succ, frontier, ih, List.flatMap_assoc]
    rfl

/-- A map that preserves the successor lists along an execution preserves its frontiers
in order, including repeated occurrences. -/
theorem Configuration.frontier_map {Store' Cell' : Type*} {K : Qudit}
    (c : Configuration Store Cell H) (f : Configuration Store Cell H → Configuration Store' Cell' K)
    (hnext : ∀ n d, d ∈ c.frontier n → (f d).next = d.next.map f) (n : ℕ) :
    (f c).frontier n = (c.frontier n).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [frontier, ih, List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr (fun d hd => hnext n d hd)

/-- Partition the next depth by the first successor, retaining repeated occurrences. -/
theorem Configuration.frontier_succ (c : Configuration Store Cell H) (n : ℕ) :
    c.frontier (n + 1) = c.next.flatMap (·.frontier n) := by
  rw [Nat.add_comm, c.frontier_add]
  simp [frontier]

/-- The depth-one frontier is the ordered list of immediate successors. -/
theorem Configuration.frontier_one (c : Configuration Store Cell H) : c.frontier 1 = c.next := by
  simp [frontier]

/-- A sum over selected occurrences splits over the configurations at an intermediate depth. -/
theorem Configuration.sum_filter_frontier_add {M : Type*} [AddMonoid M]
    (c : Configuration Store Cell H) (m n : ℕ) (keep : Configuration Store Cell H → Bool)
    (weight : Configuration Store Cell H → M) :
    (((c.frontier (m + n)).filter keep).map weight).sum =
      ((c.frontier m).map fun d => (((d.frontier n).filter keep).map weight).sum).sum := by
  rw [c.frontier_add, List.filter_flatMap, List.map_flatMap, List.flatMap_def,
    List.sum_flatten, List.map_map, Function.comp_def]

/-- A sum over selected occurrences at positive depth splits over the first successors. -/
theorem Configuration.sum_filter_frontier_succ {M : Type*} [AddMonoid M]
    (c : Configuration Store Cell H) (n : ℕ) (keep : Configuration Store Cell H → Bool)
    (weight : Configuration Store Cell H → M) :
    (((c.frontier (n + 1)).filter keep).map weight).sum =
      (c.next.map fun d => (((d.frontier n).filter keep).map weight).sum).sum := by
  simpa only [Nat.one_add, frontier_one] using c.sum_filter_frontier_add 1 n keep weight

/-- With a single successor, the frontier one step deeper is that successor's frontier. -/
theorem Configuration.frontier_succ_of_next_eq_singleton {c d : Configuration Store Cell H}
    (h : c.next = [d]) (n : ℕ) : c.frontier (n + 1) = d.frontier n := by
  simp [frontier_succ, h]

/-- A terminated configuration has no occurrences at any positive depth. -/
theorem Configuration.frontier_succ_terminal (s : CQState Store H) (n : ℕ) :
    (Configuration.mk (Cell := Cell) none s).frontier (n + 1) = [] := by
  rw [frontier_succ]
  rfl

/-- Execution can resume at the sole configuration of an intermediate frontier. -/
theorem Configuration.frontier_add_of_singleton {c d : Configuration Store Cell H} {m : ℕ}
    (h : c.frontier m = [d]) (n : ℕ) : c.frontier (m + n) = d.frontier n := by
  simp [c.frontier_add m n, h]

end QuantumProgram
