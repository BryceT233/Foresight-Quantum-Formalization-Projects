/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.StraightLine
public import FQFP.QuantumProgram.Circuit.Parametric

/-!
# Exact Clifford+T gate cancellation and fusion

The pass scans the circuit from right to left. It can fuse two identical instructions when
every intervening instruction acts on disjoint wires. The search stops at the first overlap
with another instruction and keeps the suffix in its original order if no fusion is possible.
The pass preserves the whole-memory operator. The instruction and T counts are at most
their original values.
-/

@[expose] public section

open CategoryTheory Qudit

namespace QuantumProgram.CliffordT

variable {n : ℕ}

/-- Shorter exact implementations of the square of a native instruction. -/
def Instruction.square? : Instruction n → Option (List (Instruction n))
  | ⟨.h, _⟩ => some []
  | ⟨.t, r⟩ => some [⟨.s, r⟩]
  | ⟨.s, r⟩ => some [⟨.z, r⟩]
  | _ => none

/-- Every replacement in the square table denotes two applications of the instruction. -/
theorem Instruction.denote_square? {g : Instruction n} {ys : List (Instruction n)}
    (h : g.square? = some ys) : denote ys = g.program.toOperator * g.program.toOperator := by
  obtain ⟨gate, r⟩ := g
  cases gate <;> simp only [square?, Option.some.injEq, reduceCtorEq] at h
  all_goals subst ys
  case h =>
    let F := StraightLine.singleSiteLift (fun _ => Qubit) r
    change 1 = F Qubit.H * F Qubit.H
    rw [← map_mul, Qubit.H_mul_self, map_one]
  case s =>
    rw [denote_cons, denote_nil, one_mul]
    exact (congrArg (StraightLine.singleSiteLift (fun _ => Qubit) r) Qubit.S_mul_self.symm).trans
      (map_mul ..)
  case t =>
    have ht := Parametric.denote_phase_pair r (Real.pi / 4) (Real.pi / 4)
    rw [show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring] at ht
    simp only [Parametric.denote, StraightLine.denote_cons, StraightLine.denote_nil, one_mul] at ht
    rw [denote_cons, denote_nil, one_mul]
    exact ht.symm

/-- Search for the second copy, retaining the relative order of all intervening gates. -/
def fuseAcross? (g : Instruction n) (replacement : List (Instruction n)) :
    List (Instruction n) → Option (List (Instruction n))
  | [] => none
  | h :: tail =>
    if h = g then some (replacement ++ tail)
    else if g.Disjoint h then (fuseAcross? g replacement tail).map (h :: ·)
    else none

private theorem fuseAcross?_split {g : Instruction n} {replacement xs ys : List (Instruction n)}
    (hit : fuseAcross? g replacement xs = some ys) :
    ∃ mid tail, xs = mid ++ g :: tail ∧ ys = mid ++ replacement ++ tail ∧
      ∀ h ∈ mid, g.Disjoint h := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons h xs ih =>
    unfold fuseAcross? at hit
    split at hit
    · subst h
      exact ⟨[], xs, rfl, (Option.some.inj hit).symm, by simp⟩
    · split at hit
      · obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨mid, tail, rfl, rfl, hd⟩ := ih hrest
        exact ⟨h :: mid, tail, rfl, rfl, List.forall_mem_cons.mpr ⟨by assumption, hd⟩⟩
      · contradiction

/-- Include the next instruction, fusing its square if the suffix permits it. -/
def insertGate (g : Instruction n) (xs : List (Instruction n)) : List (Instruction n) :=
  ((g.square?).bind (fun replacement => fuseAcross? g replacement xs)).getD (g :: xs)

/-- Cancel Hadamard pairs and fuse equal T or S gates, including across disjoint instructions. -/
def optimize (gs : List (Instruction n)) : List (Instruction n) := gs.foldr insertGate []

private theorem commute_denote {g : Instruction n} {mid : List (Instruction n)}
    (hd : ∀ h ∈ mid, g.Disjoint h) : Commute g.program.toOperator (denote mid) := by
  induction mid with
  | nil => exact Commute.one_right _
  | cons h mid ih =>
    obtain ⟨hh, ht⟩ := List.forall_mem_cons.mp hd
    rw [denote_cons]
    exact (ih ht).mul_right hh.commute

/-- Each local hit is exact, including the gates skipped on disjoint wires. -/
theorem denote_fuse_square {g : Instruction n} {replacement : List (Instruction n)}
    (hs : g.square? = some replacement) (mid tail : List (Instruction n))
    (hd : ∀ h ∈ mid, g.Disjoint h) :
    denote (mid ++ replacement ++ tail) = denote (g :: (mid ++ g :: tail)) := by
  simp only [denote_append, denote_cons, g.denote_square? hs, mul_assoc]
  rw [(commute_denote hd).eq]

private theorem insertGate_spec (g : Instruction n) (xs : List (Instruction n)) :
    denote (insertGate g xs) = denote (g :: xs) ∧
    (insertGate g xs).length ≤ (g :: xs).length ∧
    (insertGate g xs).countP (Instruction.isGate .t) ≤
      (g :: xs).countP (Instruction.isGate .t) := by
  unfold insertGate
  cases hs : g.square? with
  | none => exact ⟨rfl, le_rfl, le_rfl⟩
  | some repl =>
    cases hf : fuseAcross? g repl xs with
    | none => simp [hf]
    | some ys =>
      simp only [Option.bind_some, hf, Option.getD_some]
      obtain ⟨mid, tail, rfl, rfl, hd⟩ := fuseAcross?_split hf
      have hcost : repl.length ≤ 2 ∧
          repl.countP (Instruction.isGate .t) ≤ [g, g].countP (Instruction.isGate .t) := by
        obtain ⟨gate, r⟩ := g
        cases gate <;> simp only [Instruction.square?, Option.some.injEq, reduceCtorEq] at hs
        all_goals
          subst repl
          exact ⟨by simp, Nat.zero_le _⟩
      refine ⟨denote_fuse_square hs mid tail hd, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons]
        lia
      · simp only [List.countP_append, List.countP_cons, List.countP_nil] at *
        lia

private theorem optimize_spec (gs : List (Instruction n)) :
    denote (optimize gs) = denote gs ∧ (optimize gs).length ≤ gs.length ∧
    (optimize gs).countP (Instruction.isGate .t) ≤ gs.countP (Instruction.isGate .t) := by
  induction gs with
  | nil => exact ⟨rfl, le_rfl, le_rfl⟩
  | cons g gs ih =>
    obtain ⟨he, hl, ht⟩ := insertGate_spec g (optimize gs)
    refine ⟨he.trans ?_, hl.trans ?_, ht.trans ?_⟩
    · simp only [denote_cons, ih.1]
    · exact Nat.succ_le_succ ih.2.1
    · simp only [List.countP_cons]
      exact Nat.add_le_add_right ih.2.2 _

/-- Optimization preserves the whole-memory operator exactly. -/
theorem denote_optimize (gs : List (Instruction n)) : denote (optimize gs) = denote gs :=
  (optimize_spec gs).1

/-- Optimization never increases the total number of instructions. -/
theorem length_optimize_le (gs : List (Instruction n)) : (optimize gs).length ≤ gs.length :=
  (optimize_spec gs).2.1

/-- The T count of the optimized circuit is bounded by the original T count. -/
theorem count_t_optimize_le (gs : List (Instruction n)) :
    Circuit.count (.ofList (optimize gs)) .t ≤ Circuit.count (.ofList gs) .t := by
  simpa only [Circuit.count, DynamicCircuit.gateCountBound_ofList] using (optimize_spec gs).2.2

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
  simp [optimize, insertGate, hs, fuseAcross?]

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
  simp [optimize, insertGate, fuseAcross?, hs, hne, Ne.symm hne, hd, hd']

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
