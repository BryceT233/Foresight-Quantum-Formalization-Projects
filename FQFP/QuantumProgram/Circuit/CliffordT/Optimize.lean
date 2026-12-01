/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Relations
public import FQFP.QuantumProgram.Circuit.StraightLine.Fusion
public import FQFP.QuantumProgram.Circuit.StraightLine.GateAlgebra

/-!
# Exact Clifford+T gate cancellation and fusion

The first pass contracts adjacent Hadamard conjugations of X and Z. The next pass fuses
identical instructions across disjoint gates and across commuting Z, S and T on the same wire.
The pass preserves the whole-memory operator. The instruction and T counts are at most
their original values.
-/

@[expose] public section

open CategoryTheory Qudit

namespace QuantumProgram.CliffordT

variable {n : ℕ}

local notation "siteLift" => StraightLine.singleSiteLift (fun _ => Qubit)

/-- Certify a native square using its multiplication law on its ordered operands. -/
def Instruction.reduceSquare? (g : Instruction n) :
    Option (StraightLine.PairReduction Instruction.program (Instruction.isGate .t) g g) :=
  match g with
  | ⟨.x, r⟩ => some (.cancel (map_mul_eq_one (siteLift r) Qubit.pauliX_mul_self))
  | ⟨.y, r⟩ => some (.cancel (map_mul_eq_one (siteLift r) Qubit.pauliY_mul_self))
  | ⟨.z, r⟩ => some (.cancel (map_mul_eq_one (siteLift r) Qubit.pauliZ_mul_self))
  | ⟨.h, r⟩ => some (.cancel (map_mul_eq_one (siteLift r) Qubit.H_mul_self))
  | ⟨.s, r⟩ => some (.fuse ⟨.z, r⟩ ((map_mul (siteLift r) _ _).symm.trans
      (congrArg (siteLift r) Qubit.S_mul_self)) (fun h => by contradiction))
  | ⟨.t, r⟩ => some (.fuse ⟨.s, r⟩ ((map_mul (siteLift r) _ _).symm.trans
      (congrArg (siteLift r) Qubit.T_mul_self)) (fun _ => Or.inl rfl))
  | ⟨.cnot, r⟩ => some (.cancel (cnot_mul_self r))
  | ⟨.swap, r⟩ => some (.cancel (swap_mul_self r))
  | ⟨.toffoli, r⟩ => some (.cancel (toffoli_mul_self r))

/-- Shorter exact implementations of native squares. -/
def Instruction.square? (g : Instruction n) : Option (List (Instruction n)) :=
  g.reduceSquare?.map Subtype.val

private theorem square?_spec {g : Instruction n} {ys : List (Instruction n)}
    (hs : g.square? = some ys) :
    StraightLine.RefinesCost Instruction.program (Instruction.isGate .t) ys [g, g] :=
  StraightLine.PairReduction.refinesCost (result := g.reduceSquare?) hs

/-- Every replacement in the square table denotes two applications of the instruction. -/
theorem Instruction.denote_square? {g : Instruction n} {ys : List (Instruction n)}
    (h : g.square? = some ys) : denote ys = g.program.toOperator * g.program.toOperator := by
  have he : denote ys = denote [g, g] := (square?_spec h).denote_eq
  simpa only [denote_cons, denote_nil, one_mul] using he

/-- Search for the second copy, retaining the relative order of all intervening gates. -/
def fuseAcross? (g : Instruction n) (replacement : List (Instruction n)) :
    List (Instruction n) → Option (List (Instruction n)) :=
  StraightLine.fuseFirst? (fun h => if h = g then some replacement else none)
    g.canPass

/-- Try a square rewrite only when the gate has an entry in the native square table. -/
def fuseSquare? : StraightLine.RewriteRule (Instruction n) := fun g xs =>
  g.square?.bind (fun replacement => fuseAcross? g replacement xs)

/-- Include the next instruction, fusing its square if the suffix permits it. -/
def insertGate (g : Instruction n) (xs : List (Instruction n)) : List (Instruction n) :=
  StraightLine.RewriteRule.step fuseSquare? g xs

/-- For X and Z, return the surrounding Hadamard and the conjugated Pauli on the same wire. -/
def Instruction.hadamardConjugate? : Instruction n → Option (Instruction n × Instruction n)
  | ⟨.x, r⟩ => some (⟨.h, r⟩, ⟨.z, r⟩)
  | ⟨.z, r⟩ => some (⟨.h, r⟩, ⟨.x, r⟩)
  | _ => none

/-- Contract a same-wire H-X-H or H-Z-H at the head of the list. -/
def contractHadamard? (g : Instruction n) : List (Instruction n) → Option (List (Instruction n))
  | m :: last :: tail => do
    let (h, k) ← m.hadamardConjugate?
    if g = h ∧ last = h then some (k :: tail) else none
  | _ => none

private theorem contractHadamard?_split {g : Instruction n} {xs ys : List (Instruction n)}
    (hit : contractHadamard? g xs = some ys) :
    ∃ m k tail, xs = m :: g :: tail ∧ ys = k :: tail ∧ m.hadamardConjugate? = some (g, k) := by
  match xs with
  | [] | [_] => contradiction
  | m :: last :: tail =>
    obtain ⟨⟨h, k⟩, hm, hk⟩ := Option.bind_eq_some_iff.mp hit
    change (if g = h ∧ last = h then some (k :: tail) else none) = some ys at hk
    split at hk
    · obtain ⟨rfl, rfl⟩ := ‹g = h ∧ last = h›
      exact ⟨m, k, tail, rfl, (Option.some.inj hk).symm, hm⟩
    · contradiction

private theorem conjugate_spec {m h k : Instruction n} (hm : m.hadamardConjugate? = some (h, k)) :
    denote [k] = denote [h, m, h] ∧ k.isGate .t = false := by
  obtain ⟨gate, r⟩ := m
  cases gate <;> simp only [Instruction.hadamardConjugate?, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq] at hm
  all_goals
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨?_, rfl⟩
    simp only [denote_cons, denote_nil, one_mul]
  · change siteLift r Qubit.pauliZ =
      siteLift r Qubit.H * siteLift r Qubit.pauliX * siteLift r Qubit.H
    rw [← map_mul, ← map_mul, Qubit.H_mul_pauliX, mul_assoc, Qubit.H_mul_self, mul_one]
  · change siteLift r Qubit.pauliX =
      siteLift r Qubit.H * siteLift r Qubit.pauliZ * siteLift r Qubit.H
    rw [← map_mul, ← map_mul, Qubit.H_mul_pauliZ, mul_assoc, Qubit.H_mul_self, mul_one]

private theorem contractHadamard?_spec (g : Instruction n) (xs ys : List (Instruction n))
    (hit : contractHadamard? g xs = some ys) :
    StraightLine.RefinesCost Instruction.program (Instruction.isGate .t) ys (g :: xs) := by
  obtain ⟨m, k, tail, rfl, rfl, hm⟩ := contractHadamard?_split hit
  obtain ⟨he, hc⟩ := conjugate_spec hm
  refine ⟨denote_replace he [] tail, by simp, ?_⟩
  simp only [List.countP_cons, hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  lia

/-- Contract Hadamard conjugations, then fuse squares across commuting gates. -/
def optimize (gs : List (Instruction n)) : List (Instruction n) :=
  StraightLine.RewriteRule.optimize fuseSquare?
    (StraightLine.RewriteRule.optimize contractHadamard? gs)

/-- Each local hit is exact, including the gates skipped on disjoint wires. -/
theorem denote_fuse_square {g : Instruction n} {replacement : List (Instruction n)}
    (hs : g.square? = some replacement) (mid tail : List (Instruction n))
    (hd : ∀ h ∈ mid, g.Disjoint h) :
    denote (mid ++ replacement ++ tail) = denote (g :: (mid ++ g :: tail)) :=
  StraightLine.denote_fuse_pair (square?_spec hs).denote_eq (fun h hh => (hd h hh).commute)

private theorem squareMatch {g h : Instruction n} {repl ys : List (Instruction n)}
    (hit : (if h = g then some repl else none) = some ys) : h = g ∧ repl = ys := by
  split at hit <;> simp_all

/-- Both passes preserve the operator and bound total length and T count together. -/
theorem optimize_spec (gs : List (Instruction n)) :
    StraightLine.RefinesCost Instruction.program (Instruction.isGate .t) (optimize gs) gs := by
  refine (StraightLine.RewriteRule.refinesCost_optimize fuseSquare? ?_ _).trans
    (StraightLine.RewriteRule.refinesCost_optimize contractHadamard? contractHadamard?_spec gs)
  intro g xs ys hit
  obtain ⟨repl, hs, hf⟩ := Option.bind_eq_some_iff.mp hit
  apply StraightLine.RefinesCost.of_fuseFirst? (hit := hf)
  · intro h zs hm
    obtain ⟨rfl, rfl⟩ := squareMatch hm
    exact square?_spec hs
  · intro h hskip
    exact Instruction.commute_of_canPass hskip

/-- Optimization preserves the whole-memory operator exactly. -/
theorem denote_optimize (gs : List (Instruction n)) : denote (optimize gs) = denote gs :=
  (optimize_spec gs).denote_eq

/-- Optimization never increases the total number of instructions. -/
theorem length_optimize_le (gs : List (Instruction n)) : (optimize gs).length ≤ gs.length :=
  (optimize_spec gs).length_le

/-- Location-dependent gate prices decrease weakly over the whole pass whenever every native
square or Hadamard conjugate costs at most the subcircuit it replaces. -/
theorem weightedCost_optimize_le (price : Instruction n → ℕ)
    (hsq : ∀ g repl, Instruction.square? g = some repl →
      StraightLine.weightedCost price repl ≤ price g + price g)
    (hconj : ∀ m h k, Instruction.hadamardConjugate? m = some (h, k) →
      price k ≤ price h + price m + price h) (gs : List (Instruction n)) :
    StraightLine.weightedCost price (optimize gs) ≤ StraightLine.weightedCost price gs := by
  apply Nat.le_trans (StraightLine.RewriteRule.weightedCost_optimize_le fuseSquare? price ?_ _)
  · apply StraightLine.RewriteRule.weightedCost_optimize_le
    intro g xs ys hit
    obtain ⟨m, k, tail, rfl, rfl, hm⟩ := contractHadamard?_split hit
    have bound := hconj m g k hm
    simp only [StraightLine.weightedCost_cons]
    lia
  intro g xs ys hit
  obtain ⟨repl, hs, hf⟩ := Option.bind_eq_some_iff.mp hit
  apply StraightLine.weightedCost_fuseFirst?_le price (hit := hf)
  intro h zs hm
  obtain ⟨rfl, rfl⟩ := squareMatch hm
  exact hsq _ _ hs

/-- The T count of the optimized circuit is bounded by the original T count. -/
theorem count_t_optimize_le (gs : List (Instruction n)) :
    Circuit.count (.ofList (optimize gs)) .t ≤ Circuit.count (.ofList gs) .t := by
  simpa only [Circuit.count, DynamicCircuit.gateCountBound_ofList] using
    (optimize_spec gs).countP_le

/-- Compiling after optimization preserves all terminal classical-quantum outputs. -/
theorem outputKernel_compile_optimize (gs : List (Instruction n)) :
    (Circuit.compile (.ofList (optimize gs))).outputKernel =
      (Circuit.compile (.ofList gs)).outputKernel :=
  outputKernel_compile_eq_of_denote_eq (denote_optimize gs)

/-- Optimize a native block before placing it on any ordered wires of a larger circuit. -/
theorem outputKernel_compile_optimize_reindex {k : ℕ} (r : Fin k ↪ Fin n)
    (gs : List (Instruction k)) (pre post : List (Instruction n)) :
    (Circuit.compile (.ofList
      (pre ++ (optimize gs).map (Instruction.reindex r) ++ post))).outputKernel =
      (Circuit.compile (.ofList (pre ++ gs.map (Instruction.reindex r) ++ post))).outputKernel :=
  outputKernel_compile_eq_of_denote_eq (denote_replace_reindex r (denote_optimize gs) pre post)

/-- The scan implements each table entry on an adjacent pair. -/
theorem optimize_pair {g : Instruction n} {ys : List (Instruction n)} (hs : g.square? = some ys) :
    optimize [g, g] = ys := by
  simp [optimize, contractHadamard?, StraightLine.RewriteRule.optimize,
    StraightLine.RewriteRule.step, fuseSquare?, hs, fuseAcross?, StraightLine.fuseFirst?]

-- Each Pauli cancellation exposes the next pair on the same wire.
example : optimize ([.x, .y, .z, .z, .y, .x].map
    (fun g => Instruction.onWire g (0 : Fin 1))) = [] := rfl

-- On one wire T commutes past Z, but the intervening X blocks the search.
example :
    let wire := fun g => Instruction.onWire g (0 : Fin 1)
    optimize [wire .t, wire .z, wire .t] = [wire .z, wire .s] ∧
      optimize [wire .t, wire .x, wire .t] = [wire .t, wire .x, wire .t] := ⟨rfl, rfl⟩

-- Contract both Pauli conjugations. Y would introduce a global minus sign.
example :
    let wire := fun g => Instruction.onWire g (0 : Fin 2)
    let other := Instruction.onWire .x (1 : Fin 2)
    optimize [wire .h, wire .x, wire .h] = [wire .z] ∧
      optimize [wire .h, wire .z, wire .h] = [wire .x] ∧
      optimize [wire .h, wire .y, wire .h] = [wire .h, wire .y, wire .h] ∧
      optimize [wire .h, other, wire .h] = [other] := ⟨rfl, rfl, rfl, rfl⟩

-- All three multi-wire squares cancel, while opposite CNOT directions remain distinct.
example :
    let pair : Fin 2 ↪ Fin 3 := Fin.castSuccEmb
    let cx : Instruction 3 := ⟨.cnot, pair⟩
    let rev : Instruction 3 := ⟨.cnot, (Equiv.swap 0 1).toEmbedding.trans pair⟩
    let sw : Instruction 3 := ⟨.swap, pair⟩
    let ccx : Instruction 3 := ⟨.toffoli, Function.Embedding.refl _⟩
    optimize [cx, cx, sw, sw, ccx, ccx] = [] ∧ optimize [cx, rev] = [cx, rev] := ⟨rfl, rfl⟩

/-- Fusing two T gates produces one S and saves exactly two T gates in any context. -/
theorem fuse_t_pair (i : Fin n) (pre post : List (Instruction n)) :
    let pair := [Instruction.onWire .t i, .onWire .t i]
    optimize pair = [.onWire .s i] ∧
      Circuit.count (.ofList (pre ++ pair ++ post)) .t =
        Circuit.count (.ofList (pre ++ optimize pair ++ post)) .t + 2 := by
  dsimp only
  have he : optimize [.onWire .t i, .onWire .t i] = [.onWire .s i] := optimize_pair rfl
  refine ⟨he, ?_⟩
  rw [he]
  exact DynamicCircuit.gateCountBound_replace_ofList (Instruction.isGate .t) rfl pre post

/-- The scan removes two Hadamards around a Hadamard on a different wire. -/
theorem optimize_hadamard_disjoint (a b : Fin n) (hab : a ≠ b) :
    optimize [.onWire .h a, .onWire .h b, .onWire .h a] = [.onWire .h b] := by
  have hne : Instruction.onWire .h a ≠ .onWire .h b := by
    intro he
    apply hab
    exact congrArg (fun g : Instruction n => match g with
      | ⟨.h, r⟩ => r 0
      | _ => a) he
  have hd : (Instruction.onWire .h a).Disjoint (.onWire .h b) := fun _ _ => hab
  have hd' : (Instruction.onWire .h b).Disjoint (.onWire .h a) := fun _ _ => hab.symm
  have hs (i : Fin n) : (Instruction.onWire .h i).square? = some [] := rfl
  change StraightLine.RewriteRule.optimize fuseSquare?
    [.onWire .h a, .onWire .h b, .onWire .h a] = _
  simp [StraightLine.RewriteRule.optimize, StraightLine.RewriteRule.step, fuseSquare?,
    Instruction.canPass,
    fuseAcross?, StraightLine.fuseFirst?, hs, hne, Ne.symm hne, hd, hd']

/-- Replacing this Hadamard triple in any context preserves its operator and saves two gates. -/
theorem cancel_hadamard_disjoint (a b : Fin n) (hab : a ≠ b) (pre post : List (Instruction n)) :
    let before := pre ++ [.onWire .h a, .onWire .h b, .onWire .h a] ++ post
    let after := pre ++ [.onWire .h b] ++ post
    denote before = denote after ∧ before.length = after.length + 2 := by
  dsimp only
  constructor
  · apply denote_replace
    rw [← optimize_hadamard_disjoint a b hab]
    exact (denote_optimize _).symm
  · simp only [List.length_append, List.length_cons, List.length_nil]
    lia

end QuantumProgram.CliffordT
