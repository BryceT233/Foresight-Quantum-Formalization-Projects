/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.PauliProduct
public import FQFP.QuantumProgram.Circuit.CliffordT.Symmetry
public import FQFP.QuantumProgram.Circuit.CnotReversal
public import FQFP.QuantumProgram.Circuit.CnotSynthesis
public import FQFP.QuantumProgram.Circuit.StraightLine.Fusion
public import FQFP.QuantumProgram.Circuit.StraightLine.GateAlgebra
public import FQFP.QuantumProgram.Circuit.StraightLine.Pass

/-!
# Exact Clifford+T gate cancellation and fusion

Each round contracts adjacent windows, fuses commuting squares, searches through
commuting instructions for basis changes and Pauli conjugations, and resynthesizes
consecutive CNOTs. Operand symmetries are used only for matching. A strict decrease
in total length starts another round. The complete operator and the upper bounds
on instruction count and T count are preserved throughout.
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

/-- Squaring a native gate produces at most one instruction and eliminates all T gates. -/
theorem Instruction.squareReduction_bounds (g : Instruction n) :
    g.squareReduction.val.length < 2 ∧
      g.squareReduction.val.countP (Instruction.isGate .t) = 0 := by
  obtain ⟨gate, r⟩ := g
  cases gate <;> simp [Instruction.squareReduction, StraightLine.ExactPairReduction.cancel,
    StraightLine.ExactPairReduction.fuse, Instruction.isGate]

/-- Every entry in the square table is shorter and contains no T gate. -/
def Instruction.reduceSquare? (g : Instruction n) :
    Option (StraightLine.PairReduction Instruction.program (Instruction.isGate .t) g g) := by
  have bounds := g.squareReduction_bounds
  exact some (g.squareReduction.withCost bounds.1.le (bounds.2 ▸ Nat.zero_le _))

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

private theorem fuseSquare?_split {g : Instruction n} {xs ys : List (Instruction n)}
    (hit : fuseSquare? g xs = some ys) :
    ∃ repl, g.square? = some repl ∧ ∃ mid tail, xs = mid ++ g :: tail ∧
      ys = mid ++ repl ++ tail ∧ ∀ h ∈ mid, g.canPass h = true := by
  obtain ⟨repl, hs, hf⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨repl, hs, StraightLine.fuseFirst?_eq_split hf⟩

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

/-- Propagate a Pauli on the selected operand of a CNOT onto both wires. -/
def contractPauli? (p : Gate 1) (wire : (Fin 2 ↪ Fin n) → Fin 1 ↪ Fin n) :
    StraightLine.RewriteRule (Instruction n)
  | g, (@Instruction.mk _ 1 q w) :: ⟨.cnot, r⟩ :: tail =>
    if g = ⟨.cnot, r⟩ ∧ q = p ∧ w 0 = wire r 0 then
      some (⟨p, Parametric.controlWire r⟩ :: ⟨p, Parametric.targetWire r⟩ :: tail)
    else none
  | _, _ => none

/-- Contract a target Z between two CNOTs on the same ordered pair. -/
def contractTargetZ? : StraightLine.RewriteRule (Instruction n) :=
  contractPauli? .z Parametric.targetWire

private theorem contractPauli?_rel (p : Gate 1) (wire : (Fin 2 ↪ Fin n) → Fin 1 ↪ Fin n)
    {R : List (Instruction n) → List (Instruction n) → Prop}
    (contract : ∀ (r : Fin 2 ↪ Fin n) tail,
      R (⟨p, Parametric.controlWire r⟩ :: ⟨p, Parametric.targetWire r⟩ :: tail)
        (⟨.cnot, r⟩ :: ⟨p, wire r⟩ :: ⟨.cnot, r⟩ :: tail))
    (g : Instruction n) (xs ys : List (Instruction n))
    (hit : contractPauli? p wire g xs = some ys) :
    R ys (g :: xs) := by
  unfold contractPauli? at hit
  split at hit
  · split at hit
    · rename_i _ w r _ _
      obtain ⟨rfl, rfl, hw⟩ := ‹_ ∧ _›
      have he : w = wire r := by ext1 i; fin_cases i; exact hw
      subst w
      cases hit
      apply contract
    · contradiction
  · contradiction

/-- Try the native three-gate contractions at the head of the circuit. -/
def contractWindow? : StraightLine.RewriteRule (Instruction n) := fun g xs =>
  contractTriple? nativeConjugate? g xs <|>
    (contractTargetZ? g xs <|> contractPauli? .x Parametric.controlWire g xs)

-- Classify the hit once for semantics, weighted cost and strict shortening.
private theorem contractWindow?_rel {R : List (Instruction n) → List (Instruction n) → Prop}
    (suffix : ∀ {ys xs}, R ys xs → ∀ tail, R (ys ++ tail) (xs ++ tail))
    (conj : ∀ {m h k}, Instruction.hadamardConjugate? m = some (h, k) → R [k] [h, m, h])
    (swap : ∀ r : Fin 2 ↪ Fin n, R [⟨.swap, r⟩]
      [⟨.cnot, r⟩, ⟨.cnot, Parametric.reverseWires r⟩, ⟨.cnot, r⟩])
    (target : ∀ r : Fin 2 ↪ Fin n,
      R [⟨.z, Parametric.controlWire r⟩, ⟨.z, Parametric.targetWire r⟩]
        [⟨.cnot, r⟩, ⟨.z, Parametric.targetWire r⟩, ⟨.cnot, r⟩])
    (control : ∀ r : Fin 2 ↪ Fin n,
      R [⟨.x, Parametric.controlWire r⟩, ⟨.x, Parametric.targetWire r⟩]
        [⟨.cnot, r⟩, ⟨.x, Parametric.controlWire r⟩, ⟨.cnot, r⟩])
    (g : Instruction n) (xs ys : List (Instruction n)) (hit : contractWindow? g xs = some ys) :
    R ys (g :: xs) := by
  refine StraightLine.RewriteRule.orElse_rel (left := contractTriple? nativeConjugate?)
    (right := fun g xs => contractTargetZ? g xs <|> contractPauli? .x Parametric.controlWire g xs)
    (r := R) ?_ ?_ g xs ys hit
  · intro g xs ys h
    obtain ⟨m, k, tail, rfl, rfl, hm⟩ := contractTriple?_split h
    apply suffix (ys := [k]) (xs := [g, m, g]) _ tail
    rcases nativeConjugate?_cases hm with hh | ⟨r, rfl, rfl, rfl⟩
    · exact conj hh
    · exact swap r
  · exact StraightLine.RewriteRule.orElse_rel (left := contractTargetZ?)
      (right := contractPauli? .x Parametric.controlWire)
      (contractPauli?_rel .z Parametric.targetWire (fun r => suffix (target r)))
      (contractPauli?_rel .x Parametric.controlWire (fun r => suffix (control r)))

export StraightLine (repeatShortening)
open StraightLine (repeatShortening_rel repeatShortening_fixed)

/-- Fuse commuting squares until a pass no longer shortens the circuit. -/
def fuseSquares (xs : List (Instruction n)) : List (Instruction n) :=
  go xs.length xs
where
  /-- Repeat square fusion with the given bound on the number of passes. -/
  go := repeatShortening (StraightLine.RewriteRule.optimize (fuseSquare? (n := n)))

/-- Perform one window contraction scan followed by one commuting-square fusion scan. -/
def optimizeRound (gs : List (Instruction n)) : List (Instruction n) :=
  StraightLine.RewriteRule.optimize fuseSquare?
    (StraightLine.RewriteRule.optimize contractWindow? gs)

/-- Recover the ordered pair of a native CNOT. -/
def Instruction.cnotWires? : Instruction n → Option (Fin 2 ↪ Fin n)
  | ⟨.cnot, r⟩ => some r
  | _ => none

/-- Decoding a CNOT determines the original instruction. -/
theorem emit_cnotWires (g : Instruction n) (r : Fin 2 ↪ Fin n)
    (h : g.cnotWires? = some r) : Instruction.mk .cnot r = g := by
  obtain ⟨gate, w⟩ := g
  cases gate <;> cases h
  rfl

/-- The Hadamard and CNOT fragment used for exact direction reversal. -/
def cnotBasis : CnotBasis (Instruction n) n where
  h := Instruction.mk .h
  cx := Instruction.mk .cnot
  readH := fun | ⟨.h, w⟩ => some w | _ => none
  readCx := Instruction.cnotWires?
  emitH := by
    intro g w hw
    obtain ⟨gate, r⟩ := g
    cases gate <;> cases hw
    rfl
  emitCx := fun {_ _} => emit_cnotWires _ _

/-- Select gates meeting either wire of the leading instruction. -/
def Instruction.overlaps (g h : Instruction n) : Bool := !decide (g.Disjoint h)

/-- Change CNOT direction through independent gates. -/
def reverseCnot? : StraightLine.RewriteRule (Instruction n) :=
  cnotBasis.rewrite Instruction.overlaps Instruction.canPass

/-- Keep the closing copy even when a CNOT commutes with itself. -/
def Instruction.inConjugation (g h : Instruction n) : Bool :=
  !g.canPass h || decide (g = h)

/-- Match a three-gate conjugation through commuting gates. -/
def conjugateAcross? : StraightLine.RewriteRule (Instruction n) :=
  contractWindow?.across 2 Instruction.inConjugation Instruction.canPass

/-- Recognize both factors of a Pauli product, including the commuting one. -/
def pauliProductAcross? : StraightLine.RewriteRule (Instruction n) :=
  contractPauliProduct?.across 3 Instruction.overlaps Instruction.canPass

/-- Only launch a search when the head can begin the corresponding template. -/
def template? : StraightLine.RewriteRule (Instruction n) := fun g xs =>
  match g with
  | ⟨.h, _⟩ => reverseCnot? g xs <|> conjugateAcross? g xs
  | ⟨.cnot, _⟩ => pauliProductAcross? g xs <|> conjugateAcross? g xs
  | _ => cancelSymmetric? g xs

private theorem template?_rel {R : List (Instruction n) → List (Instruction n) → Prop}
    (reverse : ∀ g xs ys, reverseCnot? g xs = some ys → R ys (g :: xs))
    (product : ∀ g xs ys, pauliProductAcross? g xs = some ys → R ys (g :: xs))
    (conj : ∀ g xs ys, conjugateAcross? g xs = some ys → R ys (g :: xs))
    (symm : ∀ g xs ys, cancelSymmetric? g xs = some ys → R ys (g :: xs))
    (g : Instruction n) (xs ys : List (Instruction n)) (hit : template? g xs = some ys) :
    R ys (g :: xs) := by
  unfold template? at hit
  split at hit
  · exact StraightLine.RewriteRule.orElse_rel reverse conj _ _ _ hit
  · exact StraightLine.RewriteRule.orElse_rel product conj _ _ _ hit
  · exact symm _ _ _ hit

/-- One complete pass, including CNOT resynthesis. -/
def pipeline (gs : List (Instruction n)) : List (Instruction n) :=
  CnotSynthesis.mapBlocks Instruction.cnotWires? (Instruction.mk .cnot)
    (StraightLine.RewriteRule.optimize template? (optimizeRound gs))

/-- Repeat the entire pipeline so that resynthesis can expose new local cancellations. -/
def optimize (gs : List (Instruction n)) : List (Instruction n) :=
  StraightLine.stabilize pipeline gs

/-- All strictly improving rounds have already been performed. -/
theorem optimize_idempotent (gs : List (Instruction n)) :
    optimize (optimize gs) = optimize gs :=
  StraightLine.stabilize_idempotent pipeline gs

/-- Each local hit is exact, including the gates skipped on disjoint wires. -/
theorem denote_fuse_square {g : Instruction n} {replacement : List (Instruction n)}
    (hs : g.square? = some replacement) (mid tail : List (Instruction n))
    (hd : ∀ h ∈ mid, g.Disjoint h) :
    denote (mid ++ replacement ++ tail) = denote (g :: (mid ++ g :: tail)) :=
  StraightLine.denote_fuse_pair (square?_spec hs).denote_eq (fun h hh => (hd h hh).commute)

private theorem fuseSquare_scan_spec (gs : List (Instruction n)) :
    StraightLine.RefinesCost Instruction.program (Instruction.isGate .t)
      (StraightLine.RewriteRule.optimize fuseSquare? gs) gs := by
  apply StraightLine.RewriteRule.refinesCost_optimize
  intro g xs ys hit
  obtain ⟨repl, hs, mid, tail, rfl, rfl, pass⟩ := fuseSquare?_split hit
  exact (square?_spec hs).fuse_pair (fun h hh => Instruction.commute_of_canPass (pass h hh))

/-- Iterating square fusion preserves the operator, length bound and T count bound. -/
theorem fuseSquares_spec (gs : List (Instruction n)) :
    StraightLine.RefinesCost Instruction.program (Instruction.isGate .t) (fuseSquares gs) gs :=
  repeatShortening_rel .refl (fun h₁ h₂ => h₁.trans h₂) fuseSquare_scan_spec gs.length gs

private theorem contractWindow?_spec (g : Instruction n) (xs ys : List (Instruction n))
    (hit : contractWindow? g xs = some ys) :
    StraightLine.RefinesCost Instruction.program (Instruction.isGate .t) ys (g :: xs) := by
  refine contractWindow?_rel (R := StraightLine.RefinesCost Instruction.program
    (Instruction.isGate .t)) (fun h tail => h.append (.refl tail)) conjugate_spec
      ?_ ?_ ?_ g xs ys hit
  · intro r
    refine ⟨?_, by simp, Nat.zero_le _⟩
    rw [StraightLine.denote_singleton, toOperator_swap, ← Parametric.denote_three_cnot_eq_wireSwap]
    rfl
  · exact fun r => ⟨(denote_cnot_target_z_cnot r).symm, by simp, Nat.zero_le _⟩
  · exact fun r => ⟨(denote_cnot_control_x_cnot r).symm, by simp, Nat.zero_le _⟩

/-- One round of local contractions and commuting-square fusion is exact and cost bounded. -/
theorem optimizeRound_spec (gs : List (Instruction n)) :
    StraightLine.RefinesCost Instruction.program (Instruction.isGate .t) (optimizeRound gs) gs := by
  refine (fuseSquare_scan_spec _).trans
    (StraightLine.RewriteRule.refinesCost_optimize contractWindow?
      contractWindow?_spec gs)

private theorem fuseSquare_scan_eq_or_length_lt (xs : List (Instruction n)) :
    StraightLine.RewriteRule.optimize fuseSquare? xs = xs ∨
      (StraightLine.RewriteRule.optimize fuseSquare? xs).length < xs.length := by
  apply StraightLine.RewriteRule.optimize_eq_or_length_lt
  intro g tail ys hit
  obtain ⟨repl, hs, mid, rest, rfl, rfl, _⟩ := fuseSquare?_split hit
  change some g.squareReduction.val = some repl at hs
  obtain rfl := Option.some.inj hs
  have h := g.squareReduction_bounds.1
  simp only [List.length_append, List.length_cons]
  lia

/-- No further commuting squares can be fused after square fusion. -/
theorem fuseSquares_idempotent (xs : List (Instruction n)) :
    fuseSquares (fuseSquares xs) = fuseSquares xs := by
  have he : StraightLine.RewriteRule.optimize fuseSquare? (fuseSquares xs) = fuseSquares xs :=
    repeatShortening_fixed fuseSquare_scan_eq_or_length_lt xs.length xs le_rfl
  change repeatShortening (StraightLine.RewriteRule.optimize fuseSquare?) (fuseSquares xs).length
    (fuseSquares xs) = _
  cases (fuseSquares xs).length <;> simp [repeatShortening, he]

/-- Local optimization reaches a fixed point before CNOT block resynthesis. -/
theorem optimizeRound_repeatShortening (xs : List (Instruction n)) :
    optimizeRound (repeatShortening optimizeRound xs.length xs) =
      repeatShortening optimizeRound xs.length xs := by
  refine repeatShortening_fixed ?_ _ _ le_rfl
  intro gs
  have shorter : ∀ g tail ys, contractWindow? (n := n) g tail = some ys →
      ys.length < (g :: tail).length := by
    refine contractWindow?_rel (R := fun ys xs => ys.length < xs.length) ?_ ?_ ?_ ?_ ?_
    · intro ys xs h tail
      simp only [List.length_append]
      lia
    all_goals intros; simp
  unfold optimizeRound
  rcases StraightLine.RewriteRule.optimize_eq_or_length_lt _ shorter gs with he | hlt
  · rw [he]
    exact fuseSquare_scan_eq_or_length_lt gs
  · exact .inr ((fuseSquare_scan_spec _).length_le.trans_lt hlt)

/-- Both passes preserve the operator and bound total length and T count together. -/
theorem optimize_spec (gs : List (Instruction n)) :
    StraightLine.RefinesCost Instruction.program (Instruction.isGate .t) (optimize gs) gs := by
  refine StraightLine.stabilize_rel .refl (fun h k => h.trans k) ?_ gs
  intro input
  have hc (r : Fin 2 ↪ Fin n) : (Instruction.mk .cnot r).program.toOperator =
      (Parametric.Instruction.cnot r).program.toOperator := rfl
  refine (CnotSynthesis.mapBlocks_spec Instruction.cnotWires? (Instruction.mk .cnot)
    emit_cnotWires Instruction.program hc (Instruction.isGate .t) false (fun _ => rfl)
    _).trans ?_
  refine (StraightLine.RewriteRule.refinesCost_optimize template? ?_ _).trans
    (optimizeRound_spec input)
  refine template?_rel (R := StraightLine.RefinesCost Instruction.program (Instruction.isGate .t))
    ?_ ?_ ?_ cancelSymmetric?_spec
  · exact cnotBasis.rewrite_spec (fun _ => rfl) hc (fun _ => rfl)
      (pass := Instruction.canPass) Instruction.commute_of_canPass
  · exact StraightLine.RewriteRule.across_spec (contractPauliProduct?_spec _)
      (pass := Instruction.canPass) Instruction.commute_of_canPass
  · exact StraightLine.RewriteRule.across_spec contractWindow?_spec
      (pass := Instruction.canPass) Instruction.commute_of_canPass

/-- Optimization preserves the whole-memory operator exactly. -/
theorem denote_optimize (gs : List (Instruction n)) : denote (optimize gs) = denote gs :=
  (optimize_spec gs).denote_eq

/-- Optimization never increases the total number of instructions. -/
theorem length_optimize_le (gs : List (Instruction n)) : (optimize gs).length ≤ gs.length :=
  (optimize_spec gs).length_le

/-- Location-dependent costs decrease weakly when local contractions and resynthesized CNOT
blocks pay for their replacements. -/
theorem weightedCost_optimize_le (price : Instruction n → ℕ)
    (hsq : ∀ g repl, Instruction.square? g = some repl →
      StraightLine.weightedCost price repl ≤ price g + price g)
    (hconj : ∀ m h k, Instruction.hadamardConjugate? m = some (h, k) →
      price k ≤ price h + price m + price h)
    (hswap : ∀ r : Fin 2 ↪ Fin n, price ⟨.swap, r⟩ ≤
      price ⟨.cnot, r⟩ + price ⟨.cnot, Parametric.reverseWires r⟩ + price ⟨.cnot, r⟩)
    (htarget : ∀ r : Fin 2 ↪ Fin n, price ⟨.z, Parametric.controlWire r⟩ ≤ 2 * price ⟨.cnot, r⟩)
    (hcontrol : ∀ r : Fin 2 ↪ Fin n, price ⟨.x, Parametric.targetWire r⟩ ≤ 2 * price ⟨.cnot, r⟩)
    (hblocks : ∀ rs, StraightLine.weightedCost price
      ((CnotSynthesis.resynthesize rs).map (Instruction.mk .cnot)) ≤
        StraightLine.weightedCost price (rs.map (Instruction.mk .cnot)))
    (hreverse : ∀ r, price ⟨.cnot, Parametric.reverseWires r⟩ ≤
      StraightLine.weightedCost price (cnotBasis.block r))
    (gs : List (Instruction n)) :
    StraightLine.weightedCost price (optimize gs) ≤ StraightLine.weightedCost price gs := by
  have windows : ∀ g xs ys, contractWindow? g xs = some ys →
      StraightLine.weightedCost price ys ≤ StraightLine.weightedCost price (g :: xs) := by
    refine contractWindow?_rel (R := fun ys xs =>
      StraightLine.weightedCost price ys ≤ StraightLine.weightedCost price xs)
      (StraightLine.weightedCost_append_le price) ?_ ?_ ?_ ?_
    · intro m h k hm
      rw [StraightLine.weightedCost_singleton, StraightLine.weightedCost_triple]
      exact hconj m h k hm
    · intro r
      rw [StraightLine.weightedCost_singleton, StraightLine.weightedCost_triple]
      exact hswap r
    · intro r
      rw [StraightLine.weightedCost_pair, StraightLine.weightedCost_triple]
      specialize htarget r
      lia
    · intro r
      rw [StraightLine.weightedCost_pair, StraightLine.weightedCost_triple]
      specialize hcontrol r
      lia
  refine StraightLine.stabilize_rel (R := fun ys xs =>
    StraightLine.weightedCost price ys ≤ StraightLine.weightedCost price xs)
    (fun _ => le_rfl) Nat.le_trans ?_ gs
  intro input
  refine (CnotSynthesis.weightedCost_mapBlocks_le _ _ emit_cnotWires price hblocks _).trans ?_
  refine (StraightLine.RewriteRule.weightedCost_optimize_le template? price ?_ _).trans ?_
  · exact template?_rel (R := fun us vs =>
      StraightLine.weightedCost price us ≤ StraightLine.weightedCost price vs)
      (cnotBasis.rewrite_cost price hreverse)
      (StraightLine.RewriteRule.weightedCost_across_le price
        (weightedCost_contractPauliProduct_le price))
      (StraightLine.RewriteRule.weightedCost_across_le price windows)
      (weightedCost_cancelSymmetric_le price)
  refine (StraightLine.RewriteRule.weightedCost_optimize_le fuseSquare? price ?_ _).trans
    (StraightLine.RewriteRule.weightedCost_optimize_le contractWindow? price windows input)
  · intro g xs ys hit
    obtain ⟨repl, hs, mid, tail, rfl, rfl, _⟩ := fuseSquare?_split hit
    apply StraightLine.cost_fuse_pair_le (StraightLine.weightedCost_append price)
    simpa only [StraightLine.weightedCost_pair] using hsq g repl hs

/-- The scan implements each table entry on an adjacent pair. -/
theorem optimize_pair {g : Instruction n} {ys : List (Instruction n)} (hs : g.square? = some ys) :
    optimize [g, g] = ys := by
  have pair : optimizeRound [g, g] = ys := by
    have window : StraightLine.RewriteRule.optimize contractWindow? [g, g] = [g, g] := by
      obtain ⟨gate, r⟩ := g
      cases gate <;> rfl
    rw [optimizeRound, window]
    simp [StraightLine.RewriteRule.optimize, StraightLine.RewriteRule.step, fuseSquare?, hs,
      fuseAcross?, StraightLine.fuseFirst?_singleton, StraightLine.fuseFirst?]
  rw [optimize, StraightLine.stabilize_eq]
  change repeatShortening (StraightLine.shorten pipeline) 2 [g, g] = ys
  rw [repeatShortening, StraightLine.shorten, pipeline, pair]
  obtain ⟨gate, r⟩ := g
  cases gate <;> cases hs <;> rfl

-- Each Pauli cancellation exposes the next pair on the same wire.
example : optimize ([.x, .y, .z, .z, .y, .x].map
    (fun g => Instruction.onWire g (0 : Fin 1))) = [] := rfl

-- The first scan exposes S², which needs a second scan.
example :
    let w := fun g => Instruction.onWire g (0 : Fin 1)
    StraightLine.RewriteRule.optimize fuseSquare? [w .t, w .s, w .t] = [w .s, w .s] ∧
      fuseSquares [w .t, w .s, w .t] = [w .z] := ⟨rfl, rfl⟩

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
      optimize [a, d, a] = [d, b] := ⟨rfl, rfl, rfl⟩

-- Separated runs are resynthesized in place without moving a gate across the barrier.
example :
    let cx (c t : Fin 4) (h : c ≠ t) : Instruction 4 := ⟨.cnot, Parametric.cnotWires c t h⟩
    let a := cx 0 1 (by decide)
    let b := cx 1 2 (by decide)
    let remote := cx 0 2 (by decide)
    let h := Instruction.onWire .h (2 : Fin 4)
    optimize [a, b, a, b] = [remote] ∧
      optimize [a, b, a, b, h, a, b, a, b] = [remote, h, remote] := ⟨rfl, rfl⟩

/-- The optimizer recognizes the native SWAP decomposition at every register placement. -/
theorem optimize_three_cnot (r : Fin 2 ↪ Fin n) :
    optimize [⟨.cnot, r⟩, ⟨.cnot, Parametric.reverseWires r⟩, ⟨.cnot, r⟩] = [⟨.swap, r⟩] := by
  have block : StraightLine.RewriteRule.optimize contractWindow?
      [⟨.cnot, r⟩, ⟨.cnot, Parametric.reverseWires r⟩, ⟨.cnot, r⟩] = [⟨.swap, r⟩] := by
    simp [StraightLine.RewriteRule.optimize, StraightLine.RewriteRule.step, contractTriple?,
      contractWindow?, contractTargetZ?, contractPauli?, nativeConjugate?,
      Parametric.reverseWires_reverseWires]
  rw [optimize, StraightLine.stabilize_eq]
  change repeatShortening (StraightLine.shorten pipeline) 3 _ = _
  rw [repeatShortening, StraightLine.shorten, pipeline, optimizeRound, block]
  rfl

example :
    let r := Function.Embedding.refl (Fin 2)
    let a : Instruction 2 := ⟨.cnot, r⟩
    let t : Instruction 2 := ⟨.x, Parametric.targetWire r⟩
    let c : Instruction 2 := ⟨.x, Parametric.controlWire r⟩
    optimize [a, t, a] = [t] ∧ optimize [t, a, t] = [a] ∧
      optimize [a, c, a] = [c, t] := ⟨rfl, rfl, rfl⟩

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
  have round : optimizeRound [.onWire .h a, .onWire .h b, .onWire .h a] = [.onWire .h b] := by
    change StraightLine.RewriteRule.optimize fuseSquare?
      [.onWire .h a, .onWire .h b, .onWire .h a] = _
    simp [StraightLine.RewriteRule.optimize, StraightLine.RewriteRule.step, fuseSquare?,
      fuseAcross?, StraightLine.fuseFirst?_singleton, StraightLine.fuseFirst?_cons_of_skip,
      StraightLine.fuseFirst?, hs, hne, Ne.symm hne, pass]
  rw [optimize, StraightLine.stabilize_eq]
  change repeatShortening (StraightLine.shorten pipeline) 3 _ = _
  rw [repeatShortening, StraightLine.shorten, pipeline, round]
  rfl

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

/-- The native optimizer as a certified pass on instruction lists. -/
def optimizePass : Pass (List (Instruction n))
    (StraightLine.RefinesCost Instruction.program (Instruction.isGate .t)) :=
  ⟨optimize, optimize_spec⟩

end QuantumProgram.CliffordT
