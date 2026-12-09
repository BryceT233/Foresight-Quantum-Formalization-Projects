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

The first pass contracts Hadamard conjugations of X and Z and three-CNOT swaps.
The next pass fuses identical instructions across commuting gates, including compatible CNOTs,
X on their target, phases on their control, and same-wire diagonal gates. Fusion repeats after
a strict decrease in length so that products such as S from two T gates can fuse in turn.
The pass preserves the whole-memory operator. The instruction and T counts are at most
their original values.
-/

@[expose] public section

open CategoryTheory Qudit

namespace QuantumProgram.CliffordT

variable {n : ℕ}

local notation "siteLift" => StraightLine.singleSiteLift (fun _ => Qubit)

/-- Exact native implementation of a square on its ordered operands. -/
def Instruction.squareReduction (g : Instruction n) :
    StraightLine.ExactPairReduction Instruction.program g g :=
  match g with
  | ⟨.x, r⟩ => .cancel (map_mul_eq_one (siteLift r) Qubit.pauliX_mul_self)
  | ⟨.y, r⟩ => .cancel (map_mul_eq_one (siteLift r) Qubit.pauliY_mul_self)
  | ⟨.z, r⟩ => .cancel (map_mul_eq_one (siteLift r) Qubit.pauliZ_mul_self)
  | ⟨.h, r⟩ => .cancel (map_mul_eq_one (siteLift r) Qubit.H_mul_self)
  | ⟨.s, r⟩ => .fuse ⟨.z, r⟩ ((map_mul (siteLift r) _ _).symm.trans
      (congrArg (siteLift r) Qubit.S_mul_self))
  | ⟨.t, r⟩ => .fuse ⟨.s, r⟩ ((map_mul (siteLift r) _ _).symm.trans
      (congrArg (siteLift r) Qubit.T_mul_self))
  | ⟨.cnot, r⟩ => .cancel (cnot_mul_self r)
  | ⟨.swap, r⟩ => .cancel (swap_mul_self r)
  | ⟨.toffoli, r⟩ => .cancel (toffoli_mul_self r)

/-- Every entry in the square table is shorter and contains no T gate. -/
def Instruction.reduceSquare? (g : Instruction n) :
    Option (StraightLine.PairReduction Instruction.program (Instruction.isGate .t) g g) := by
  have bounds : g.squareReduction.val.length ≤ [g, g].length ∧
      g.squareReduction.val.countP (Instruction.isGate .t) = 0 := by
    obtain ⟨gate, r⟩ := g
    cases gate <;> simp [squareReduction, StraightLine.ExactPairReduction.cancel,
      StraightLine.ExactPairReduction.fuse, isGate]
  exact some (g.squareReduction.withCost bounds.1 (bounds.2 ▸ Nat.zero_le _))

/-- Shorter exact implementations of native squares. -/
def Instruction.square? (g : Instruction n) : Option (List (Instruction n)) :=
  g.reduceSquare?.map Subtype.val

private theorem square?_spec {g : Instruction n} {ys : List (Instruction n)}
    (hs : g.square? = some ys) :
    StraightLine.RefinesCost Instruction.program (Instruction.isGate .t) ys [g, g] :=
  StraightLine.PairReduction.refinesCost (result := g.reduceSquare?) hs

/-- Every replacement in the square table denotes two applications of the instruction. -/
theorem Instruction.denote_square? {g : Instruction n} {ys : List (Instruction n)}
    (h : g.square? = some ys) : denote ys = g.program.toOperator * g.program.toOperator :=
  (square?_spec h).denote_eq.trans (StraightLine.denote_pair Instruction.program g g)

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

/-- Contract a triple when the middle gate specifies the outer gates and their replacement. -/
def contractTriple? (pattern : Instruction n → Option (Instruction n × Instruction n))
    (g : Instruction n) : List (Instruction n) → Option (List (Instruction n))
  | m :: last :: tail => do
    let (h, k) ← pattern m
    if g = h ∧ last = h then some (k :: tail) else none
  | _ => none

/-- Contract a same-wire H-X-H or H-Z-H at the head of the list. -/
def contractHadamard? : StraightLine.RewriteRule (Instruction n) :=
  contractTriple? Instruction.hadamardConjugate?

/-- Native single-gate implementations of Hadamard and reversed-CNOT conjugations. -/
def nativeConjugate? : Instruction n → Option (Instruction n × Instruction n)
  | ⟨.cnot, r⟩ =>
    let s := Parametric.reverseWires r
    some (⟨.cnot, s⟩, ⟨.swap, s⟩)
  | m => m.hadamardConjugate?

private theorem contractTriple?_split
    {pattern : Instruction n → Option (Instruction n × Instruction n)}
    {g : Instruction n} {xs ys : List (Instruction n)}
    (hit : contractTriple? pattern g xs = some ys) :
    ∃ m k tail, xs = m :: g :: tail ∧ ys = k :: tail ∧ pattern m = some (g, k) := by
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
    StraightLine.RefinesCost Instruction.program (Instruction.isGate .t) [k] [h, m, h] := by
  obtain ⟨gate, r⟩ := m
  cases gate <;> simp only [Instruction.hadamardConjugate?, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq] at hm
  all_goals
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨?_, by simp, Nat.zero_le _⟩
    simp only [StraightLine.denote_cons, StraightLine.denote_nil, one_mul]
  · change siteLift r Qubit.pauliZ =
      siteLift r Qubit.H * siteLift r Qubit.pauliX * siteLift r Qubit.H
    rw [← map_mul, ← map_mul, Qubit.H_mul_pauliX, mul_assoc, Qubit.H_mul_self, mul_one]
  · change siteLift r Qubit.pauliX =
      siteLift r Qubit.H * siteLift r Qubit.pauliZ * siteLift r Qubit.H
    rw [← map_mul, ← map_mul, Qubit.H_mul_pauliZ, mul_assoc, Qubit.H_mul_self, mul_one]

private theorem nativeConjugate?_cases {m h k : Instruction n}
    (hm : nativeConjugate? m = some (h, k)) :
    m.hadamardConjugate? = some (h, k) ∨ ∃ r : Fin 2 ↪ Fin n,
      m = ⟨.cnot, Parametric.reverseWires r⟩ ∧ h = ⟨.cnot, r⟩ ∧ k = ⟨.swap, r⟩ := by
  unfold nativeConjugate? at hm
  split at hm
  · rename_i s
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    right
    refine ⟨Parametric.reverseWires s, ?_, rfl, rfl⟩
    rw [Parametric.reverseWires_reverseWires]
  · exact Or.inl hm

private theorem contractNative_spec (g : Instruction n) (xs ys : List (Instruction n))
    (hit : contractTriple? nativeConjugate? g xs = some ys) :
    StraightLine.RefinesCost Instruction.program (Instruction.isGate .t) ys (g :: xs) := by
  obtain ⟨m, k, tail, rfl, rfl, hm⟩ := contractTriple?_split hit
  apply StraightLine.RefinesCost.append (ys := [k]) (xs := [g, m, g]) _ (.refl tail)
  rcases nativeConjugate?_cases hm with hh | ⟨r, rfl, rfl, rfl⟩
  · exact conjugate_spec hh
  · refine ⟨?_, by simp, Nat.zero_le _⟩
    rw [StraightLine.denote_singleton, toOperator_swap, ← Parametric.denote_three_cnot_eq_wireSwap]
    rfl

/-- Fuse commuting squares until a pass no longer shortens the circuit. Each successful
pass consumes at least one of the original instructions. -/
def fuseSquares (xs : List (Instruction n)) : List (Instruction n) :=
  go xs.length xs
where
  /-- Repeat only after a strict decrease, bounded by the original instruction count. -/
  go : ℕ → List (Instruction n) → List (Instruction n)
    | 0, gs => gs
    | k + 1, gs =>
      let ys := StraightLine.RewriteRule.optimize fuseSquare? gs
      if ys.length < gs.length then go k ys else ys

private theorem fuseSquares_rel {R : List (Instruction n) → List (Instruction n) → Prop}
    (refl : ∀ xs, R xs xs) (trans : ∀ {xs ys zs}, R xs ys → R ys zs → R xs zs)
    (step : ∀ xs, R (StraightLine.RewriteRule.optimize fuseSquare? xs) xs)
    (xs : List (Instruction n)) : R (fuseSquares xs) xs := by
  unfold fuseSquares
  generalize xs.length = k
  induction k generalizing xs with
  | zero => exact refl xs
  | succ k ih =>
    simp only [fuseSquares.go]
    split
    · exact trans (ih _) (step xs)
    · exact step xs

/-- Contract Hadamard conjugations and three-CNOT swaps, then exhaust commuting squares. -/
def optimize (gs : List (Instruction n)) : List (Instruction n) :=
  fuseSquares (StraightLine.RewriteRule.optimize (contractTriple? nativeConjugate?) gs)

/-- Each local hit is exact, including the gates skipped on disjoint wires. -/
theorem denote_fuse_square {g : Instruction n} {replacement : List (Instruction n)}
    (hs : g.square? = some replacement) (mid tail : List (Instruction n))
    (hd : ∀ h ∈ mid, g.Disjoint h) :
    denote (mid ++ replacement ++ tail) = denote (g :: (mid ++ g :: tail)) :=
  StraightLine.denote_fuse_pair (square?_spec hs).denote_eq (fun h hh => (hd h hh).commute)

/-- Both passes preserve the operator and bound total length and T count together. -/
theorem optimize_spec (gs : List (Instruction n)) :
    StraightLine.RefinesCost Instruction.program (Instruction.isGate .t) (optimize gs) gs := by
  refine (fuseSquares_rel StraightLine.RefinesCost.refl (fun h₁ h₂ => h₁.trans h₂)
    (StraightLine.RewriteRule.refinesCost_optimize fuseSquare? ?_) _).trans
    (StraightLine.RewriteRule.refinesCost_optimize _ contractNative_spec gs)
  intro g xs ys hit
  obtain ⟨repl, hs, hf⟩ := Option.bind_eq_some_iff.mp hit
  exact StraightLine.RefinesCost.of_fuseFirst?_eq (square?_spec hs)
    (fun _ => Instruction.commute_of_canPass) hf

/-- Optimization preserves the whole-memory operator exactly. -/
theorem denote_optimize (gs : List (Instruction n)) : denote (optimize gs) = denote gs :=
  (optimize_spec gs).denote_eq

/-- Optimization never increases the total number of instructions. -/
theorem length_optimize_le (gs : List (Instruction n)) : (optimize gs).length ≤ gs.length :=
  (optimize_spec gs).length_le

/-- Location-dependent gate prices decrease weakly over the whole pass whenever every native
square, Hadamard conjugate or SWAP costs at most the subcircuit it replaces. -/
theorem weightedCost_optimize_le (price : Instruction n → ℕ)
    (hsq : ∀ g repl, Instruction.square? g = some repl →
      StraightLine.weightedCost price repl ≤ price g + price g)
    (hconj : ∀ m h k, Instruction.hadamardConjugate? m = some (h, k) →
      price k ≤ price h + price m + price h)
    (hswap : ∀ r : Fin 2 ↪ Fin n, price ⟨.swap, r⟩ ≤
      price ⟨.cnot, r⟩ + price ⟨.cnot, Parametric.reverseWires r⟩ + price ⟨.cnot, r⟩)
    (gs : List (Instruction n)) :
    StraightLine.weightedCost price (optimize gs) ≤ StraightLine.weightedCost price gs := by
  apply Nat.le_trans (fuseSquares_rel (R := fun ys xs =>
    StraightLine.weightedCost price ys ≤ StraightLine.weightedCost price xs) (fun _ => le_rfl)
    Nat.le_trans
    (StraightLine.RewriteRule.weightedCost_optimize_le fuseSquare? price ?_) _)
  · apply StraightLine.RewriteRule.weightedCost_optimize_le
    intro g xs ys hit
    obtain ⟨m, k, tail, rfl, rfl, hm⟩ := contractTriple?_split hit
    refine StraightLine.weightedCost_append_le price (xs := [g, m, g]) (ys := [k]) ?_ tail
    rw [StraightLine.weightedCost_singleton, StraightLine.weightedCost_cons,
      StraightLine.weightedCost_cons, StraightLine.weightedCost_singleton, ← add_assoc]
    rcases nativeConjugate?_cases hm with hh | ⟨r, rfl, rfl, rfl⟩
    · exact hconj m g k hh
    · exact hswap r
  intro g xs ys hit
  obtain ⟨repl, hs, hf⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨mid, tail, rfl, rfl, _⟩ := StraightLine.fuseFirst?_eq_split hf
  apply StraightLine.cost_fuse_pair_le (StraightLine.weightedCost_append price)
  simpa only [StraightLine.weightedCost_pair] using hsq g repl hs

/-- The scan implements each table entry on an adjacent pair. -/
theorem optimize_pair {g : Instruction n} {ys : List (Instruction n)} (hs : g.square? = some ys) :
    optimize [g, g] = ys := by
  have pair : StraightLine.RewriteRule.optimize fuseSquare? [g, g] = ys := by
    simp [StraightLine.RewriteRule.optimize, StraightLine.RewriteRule.step, fuseSquare?, hs,
      fuseAcross?, StraightLine.fuseFirst?_singleton, StraightLine.fuseFirst?]
  change fuseSquares.go 2 [g, g] = ys
  rw [fuseSquares.go, pair]
  obtain ⟨gate, r⟩ := g
  cases gate <;> cases hs <;> rfl

-- Each Pauli cancellation exposes the next pair on the same wire.
example : optimize ([.x, .y, .z, .z, .y, .x].map
    (fun g => Instruction.onWire g (0 : Fin 1))) = [] := rfl

-- Products exposed within a run and across a commuting S are fused in one call.
example :
    let w := fun g => Instruction.onWire g (0 : Fin 1)
    optimize (List.replicate 4 (w .t)) = [w .z] ∧
      optimize (List.replicate 8 (w .t)) = [] ∧
      optimize [w .t, w .s, w .t] = [w .z] := ⟨rfl, rfl, rfl⟩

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

-- CNOTs can share controls or targets; writing the next control blocks cancellation.
example :
    let cx (c t : Fin 3) (hd : c ≠ t) : Instruction 3 := ⟨.cnot, Parametric.cnotWires c t hd⟩
    let a := cx 0 1 (by decide)
    let b := cx 0 2 (by decide)
    let c := cx 2 1 (by decide)
    let d := cx 1 2 (by decide)
    optimize [a, b, a] = [b] ∧ optimize [a, c, a] = [c] ∧
      optimize [a, d, a] = [a, d, a] := ⟨rfl, rfl, rfl⟩

/-- The optimizer recognizes the native SWAP decomposition at every register placement. -/
theorem optimize_three_cnot (r : Fin 2 ↪ Fin n) :
    optimize [⟨.cnot, r⟩, ⟨.cnot, Parametric.reverseWires r⟩, ⟨.cnot, r⟩] = [⟨.swap, r⟩] := by
  have block : StraightLine.RewriteRule.optimize (contractTriple? nativeConjugate?)
      [⟨.cnot, r⟩, ⟨.cnot, Parametric.reverseWires r⟩, ⟨.cnot, r⟩] = [⟨.swap, r⟩] := by
    simp [StraightLine.RewriteRule.optimize, StraightLine.RewriteRule.step, contractTriple?,
      nativeConjugate?, Parametric.reverseWires_reverseWires]
  rw [optimize, block]
  rfl

example :
    let a : Instruction 2 := ⟨.cnot, Function.Embedding.refl _⟩
    let t := Instruction.onWire .x (1 : Fin 2)
    let c := Instruction.onWire .x (0 : Fin 2)
    optimize [a, t, a] = [t] ∧ optimize [t, a, t] = [a] ∧
      optimize [a, c, a] = [a, c, a] := ⟨rfl, rfl, rfl⟩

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
  have pass : (Instruction.onWire .h a).canPass (.onWire .h b) = true := by
    simp [Instruction.canPass, Instruction.cnotCanPass, hd]
  have hs (i : Fin n) : (Instruction.onWire .h i).square? = some [] := rfl
  change fuseSquares [.onWire .h a, .onWire .h b, .onWire .h a] = _
  simp [fuseSquares, fuseSquares.go, StraightLine.RewriteRule.optimize,
    StraightLine.RewriteRule.step, fuseSquare?,
    fuseAcross?, StraightLine.fuseFirst?_singleton, StraightLine.fuseFirst?_cons_of_skip,
    StraightLine.fuseFirst?, hs, hne, Ne.symm hne, pass]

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
