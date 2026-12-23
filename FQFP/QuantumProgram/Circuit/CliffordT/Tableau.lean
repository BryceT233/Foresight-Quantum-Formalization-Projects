/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Exact
public import FQFP.QuantumProgram.Circuit.CliffordT.Optimize

/-!
# Signed Clifford tableau synthesis

Track the conjugates of all X and Z generators. Eliminate one anticommuting pair at a
time, recording inverse operations. The resulting circuit can differ by a scalar phase.
Only the independent exact verifier can authorize phase-sensitive replacement.
-/

@[expose] public section

namespace QuantumProgram.CliffordT.Tableau

variable {n : ℕ}

/-- The Pauli word i^phase X^x Z^z, with all X factors preceding all Z factors. -/
structure Row (n : ℕ) where
  /-- Support of the X factors. -/
  x : BitVec n
  /-- Support of the Z factors. -/
  z : BitVec n
  /-- Exponent of i modulo four. -/
  phase : Fin 4 := 0
  deriving DecidableEq

/-- Conjugate one Pauli word, including signs. -/
def update (p : Row n) : Exact.Op n → Row n
  | .x w => { p with phase := p.phase + if p.z[(w 0).val] then 2 else 0 }
  | .s w =>
    let i := (w 0).val
    if p.x[i] then { p with z := p.z ^^^ BitVec.twoPow n i, phase := p.phase + 1 } else p
  | .h w =>
    let i := (w 0).val
    let mask := if p.x[i] != p.z[i] then BitVec.twoPow n i else 0
    ⟨p.x ^^^ mask, p.z ^^^ mask, p.phase + if p.x[i] && p.z[i] then 2 else 0⟩
  | .cx w =>
    let c := (w 0).val
    let t := (w 1).val
    { p with
      x := if p.x[c] then p.x ^^^ BitVec.twoPow n t else p.x
      z := if p.z[t] then p.z ^^^ BitVec.twoPow n c else p.z }

/-- Images of the X and Z generators together with the inverse elimination circuit. -/
structure State (n : ℕ) where
  /-- Images of the single-wire X operators. -/
  xs : Vector (Row n) n
  /-- Images of the single-wire Z operators. -/
  zs : Vector (Row n) n
  /-- Inverses of the elimination steps in reverse order. -/
  circuit : List (Instruction n) := []

/-- Initial generator images for the identity circuit. -/
def identity (n : ℕ) : State n where
  xs := Vector.ofFn fun i => ⟨BitVec.twoPow n i, 0, 0⟩
  zs := Vector.ofFn fun i => ⟨0, BitVec.twoPow n i, 0⟩

/-- Update every generator. -/
def State.apply (s : State n) (op : Exact.Op n) : State n :=
  { s with xs := s.xs.map (update · op), zs := s.zs.map (update · op) }

/-- Perform a Clifford elimination step and prepend its inverse to the output.
Unsupported instructions leave both the generator images and the circuit unchanged. -/
def State.step (s : State n) (g : Instruction n) : State n :=
  match Exact.lower g with
  | none => s
  | some ops =>
    let t := ops.foldl State.apply s
    let inv := if g.isGate .s then [g, g, g] else [g]
    { t with circuit := inv ++ s.circuit }

/-- Add a controlled bit, ignoring diagonal entries during elimination. -/
def State.cx (s : State n) (i j : Fin n) : State n :=
  if h : i ≠ j then s.step ⟨.cnot, Parametric.cnotWires i j h⟩ else s

/-- Reduce the generator pair at i to Xᵢ and Zᵢ without disturbing earlier pairs. -/
def eliminate (s : State n) (i : Fin n) : State n := Id.run do
  let mut t := s
  for j in List.finRange n do
    let p := t.xs[i.val]
    if p.z[j.val] then
      t := t.step (.onWire (if p.x[j.val] then .s else .h) j)
  if !t.xs[i.val].x[i.val] then
    if let some j := (List.finRange n).find? fun j => t.xs[i.val].x[j.val] then
      t := t.cx j i
  for j in List.finRange n do
    if t.xs[i.val].x[j.val] then t := t.cx i j
  if t.zs[i.val].x[i.val] then
    t := ((t.step (.onWire .h i)).step (.onWire .s i)).step (.onWire .h i)
  for j in List.finRange n do
    if j != i then
      if t.zs[i.val].x[j.val] then
        if t.zs[i.val].z[j.val] then t := t.step (.onWire .s j)
        t := t.step (.onWire .h j)
      if t.zs[i.val].z[j.val] then t := t.cx j i
  if t.xs[i.val].phase == 2 then t := t.step (.onWire .z i)
  if t.zs[i.val].phase == 2 then t := t.step (.onWire .x i)
  return t

/-- Synthesize generator images in a chosen pivot order. This proposal is untrusted. -/
def synthesize (ops : List (Exact.Op n)) (order : List (Fin n)) : List (Instruction n) :=
  optimize (order.foldl eliminate (ops.foldl State.apply (identity n))).circuit

/-- Bound the number of input/output words and branching paths checked per proposal. -/
structure Limits where
  /-- Maximum number of distinct operands in a block. -/
  maxWires : ℕ := 4
  /-- Maximum number of input gates in a block. -/
  maxGates : ℕ := 64
  /-- Upper bound on twice the active width plus the Hadamard count. -/
  maxPathBits : ℕ := 14

/-- Only compare matrices when the path count fits the requested budget. -/
def fits (limits : Limits) (gs : List (Instruction n)) : Bool :=
  2 * n + gs.countP (Instruction.isGate .h) ≤ limits.maxPathBits

/-- Compare a shorter proposal, including its global phase, only if both circuits fit. -/
def accept (limits : Limits) (gs ys : List (Instruction n)) :=
  if ys.length < gs.length && fits limits gs && fits limits ys && Exact.check ys gs then ys else gs

theorem denote_accept (limits : Limits) (gs ys : List (Instruction n)) :
    denote (accept limits gs ys) = denote gs := by
  unfold accept
  split
  · rename_i h
    exact Exact.check_sound (Bool.and_eq_true_iff.mp h).2
  · rfl

/-- Try both pivot orders on a compact register. -/
def compact (limits : Limits) (gs : List (Instruction n)) := Id.run do
  unless fits limits gs do return gs
  let some ops := StraightLine.translate? Exact.lower gs | return gs
  let order := List.finRange n
  let a := accept limits gs (synthesize ops order)
  return accept limits a (synthesize ops order.reverse)

theorem denote_compact (limits : Limits) (gs : List (Instruction n)) :
    denote (compact limits gs) = denote gs := by
  unfold compact
  split <;> try rfl
  split <;> try rfl
  exact (denote_accept _ _ _).trans (denote_accept _ _ _)

/-- Restrict operands to the ordered active register. -/
def restrict (ws : List (Fin n)) (g : Instruction n) : Option (Instruction ws.length) :=
  if h : ∀ i, g.wires i ∈ ws then
    let f : Fin g.arity → Fin ws.length := fun i =>
      ⟨ws.idxOf (g.wires i), List.idxOf_lt_length_iff.mpr (h i)⟩
    have left (i) : ws.get (f i) = g.wires i := List.getElem_idxOf _
    some ⟨g.gate, ⟨f, fun i j he =>
      g.wires.injective ((left i).symm.trans ((congrArg ws.get he).trans (left j)))⟩⟩
  else none

/-- Synthesize only on active wires and lift the certificate back to the full register. -/
def onWires (limits : Limits) (ws : List (Fin n)) (nodup : ws.Nodup)
    (gs : List (Instruction n)) : List (Instruction n) :=
  let r : Fin ws.length ↪ Fin n := ⟨ws.get, List.nodup_iff_injective_get.mp nodup⟩
  match gs.mapM (restrict ws) with
  | none => gs
  | some xs =>
    if xs.map (Instruction.reindex r) = gs then
      (compact limits xs).map (Instruction.reindex r)
    else gs

theorem denote_onWires (limits : Limits) (ws : List (Fin n)) (nodup : ws.Nodup)
    (gs : List (Instruction n)) : denote (onWires limits ws nodup gs) = denote gs := by
  unfold onWires
  dsimp only
  split <;> try rfl
  split <;> try rfl
  rename_i h
  rw [denote_reindex, denote_compact, ← denote_reindex, h]

/-- Restrict a Clifford run to its active wires. Skip runs exceeding the search budget. -/
def block (limits : Limits) (gs : List (Instruction n)) : List (Instruction n) :=
  if 2 ≤ gs.length ∧ gs.length ≤ limits.maxGates then
    let ws := (gs.flatMap fun g => (List.finRange g.arity).map g.wires).dedup
    if ws.length ≤ limits.maxWires then onWires limits ws (List.nodup_dedup _) gs else gs
  else gs

theorem denote_block (limits : Limits) (gs : List (Instruction n)) :
    denote (block limits gs) = denote gs := by
  unfold block
  split <;> try rfl
  dsimp only
  split <;> try rfl
  exact denote_onWires _ _ _ _

/-- Replace maximal Clifford runs. T and Toffoli are barriers. -/
def resynthesize (gs : List (Instruction n)) (limits : Limits := {}) :=
  StraightLine.mapRuns (fun g => (Exact.lower g).isSome) (block limits) gs

theorem denote_resynthesize (gs : List (Instruction n)) (limits : Limits := {}) :
    denote (resynthesize gs limits) = denote gs :=
  StraightLine.denote_mapRuns Instruction.program _ (denote_block limits) gs

end QuantumProgram.CliffordT.Tableau
