/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CnotReversal
public import FQFP.QuantumProgram.Circuit.Parametric.Period
public import FQFP.QuantumProgram.Circuit.Parametric.PhasePolynomial
public import FQFP.QuantumProgram.Circuit.Parametric.EulerSynthesis
public import FQFP.QuantumProgram.Circuit.StraightLine.GateFamilyAttribute
public import FQFP.QuantumProgram.Circuit.StraightLine.Pass

/-!
# Exact optimization of parameterized gate lists

The CZ pass replaces the two-CNOT phase decomposition by Hadamards around a single CNOT.
The next scan removes symbolic full turns, replaces a CNOT conjugation of target Z by Z on both
operands, and fuses phases modulo four when their angles are signed quarter turns. It cancels
pairs of Hadamards or CNOTs across disjoint gates. A phase can pass a CNOT on its control wire.
Two CNOTs can pass if neither changes the other's control.
Mixed blocks collect phases on equal input parities and resynthesize the residual linear map.
Binary row elimination shortens CNOT runs. Phase-exact Euler resynthesis then shortens
single-wire runs, counting the scalar instruction as a gate.
The commuting templates also reverse CNOT direction and recognize interrupted CZ blocks.
The complete pipeline repeats on strict length decrease. An equal-length result, including
one produced by custom pair rules, is discarded. Explicit rational multiples of π support
exact cancellation of scalar and single-wire full turns. Real-valued parameters stay opaque.

Tag a definition of `GateFamily.Product` with `@[gate_family_law]` to include it in subsequent
calls to `optimize`. A priority such as `@[gate_family_law high]` takes precedence over the
default priority. The rule list is built at elaboration of the call.
-/

@[expose] public section

namespace QuantumProgram.Parametric

variable {n : ℕ}

/-- Two instructions have disjoint operands, including the empty tuple of a scalar gate. -/
def Instruction.Disjoint (g h : Instruction n) : Prop :=
  ∀ i j, g.operands.2 i ≠ h.operands.2 j

instance (g h : Instruction n) : Decidable (g.Disjoint h) :=
  inferInstanceAs (Decidable (∀ i j, g.operands.2 i ≠ h.operands.2 j))

/-- Disjoint parameterized instructions commute as exact operators. -/
theorem Instruction.Disjoint.commute {g h : Instruction n} (hd : g.Disjoint h) :
    Commute g.program.toOperator h.program.toOperator :=
  StraightLine.commute_onRegister (D := fun _ => Qudit.Qubit) _ _ hd _ _

/-- Decide whether the scan may exchange two instructions without changing their operator. -/
def Instruction.canPass (g h : Instruction n) : Bool :=
  decide (g.Disjoint h) || match g, h with
    | .cnot r, .phaseGate _ s | .phaseGate _ s, .cnot r => decide (s = controlWire r)
    | .cnot r, .cnot s => decide (r 0 ≠ s 1 ∧ s 0 ≠ r 1)
    | _, _ => false

/-- Every exchange performed by the scan preserves the exact operator. -/
theorem Instruction.commute_of_canPass {g h : Instruction n} (pass : g.canPass h = true) :
    Commute g.program.toOperator h.program.toOperator := by
  rcases Bool.or_eq_true_iff.mp pass with hd | hc
  · exact (of_decide_eq_true hd : g.Disjoint h).commute
  · cases g <;> cases h <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at hc
    all_goals subst_vars
    · exact (commute_cnot_control_phase _ (PhaseAngle.value _)).symm
    · exact commute_cnot_control_phase _ (PhaseAngle.value _)
    · exact commute_cnot_cnot _ _ hc.1 hc.2

/-- Hadamards indexed by their one-wire placement. -/
abbrev Instruction.hadamardFamily : StraightLine.GateFamily (Instruction n) (Fin 1 ↪ Fin n) Unit :=
  ⟨fun _ => .h, fun | .h r => some ⟨((), r), rfl⟩ | _ => none⟩

/-- CNOTs indexed by their ordered control and target. -/
abbrev Instruction.cnotFamily : StraightLine.GateFamily (Instruction n) (Fin 2 ↪ Fin n) Unit :=
  ⟨fun _ => .cnot, fun | .cnot r => some ⟨((), r), rfl⟩ | _ => none⟩

/-- Phase shifts indexed by angle and wire. -/
abbrev Instruction.phaseFamily :
    StraightLine.GateFamily (Instruction n) (Fin 1 ↪ Fin n) PhaseAngle :=
  ⟨.phaseGate, fun | .phaseGate a r => some ⟨(a, r), rfl⟩ | _ => none⟩

/-- Scalar phases with ordinary real parameters, indexed by the empty operand tuple. -/
abbrev Instruction.globalPhaseFamily : StraightLine.GateFamily (Instruction n) Unit ℝ :=
  ⟨fun a _ => .globalPhase a, fun | .scalarGate (.radians a) => some ⟨(a, ()), rfl⟩ | _ => none⟩

/-- Scalar gates may also carry an exact expression produced by Euler synthesis. -/
abbrev Instruction.scalarGateFamily : StraightLine.GateFamily (Instruction n) Unit PhaseAngle :=
  ⟨fun a _ => .scalarGate a, fun | .scalarGate a => some ⟨(a, ()), rfl⟩ | _ => none⟩

/-- The Hadamard square cancels on every wire. -/
@[gate_family_law] def Instruction.hadamardProduct :
    (hadamardFamily (n := n)).Product program isCnot :=
  .involution hadamard_mul_self

/-- The CNOT square cancels on the same ordered operands. -/
@[gate_family_law] def Instruction.cnotProduct : (cnotFamily (n := n)).Product program isCnot :=
  .involution cnot_mul_self

/-- Opposite phase angles give inverse operators on the same wire. -/
theorem phaseGate_mul_eq_one (r : Fin 1 ↪ Fin n) (a b : PhaseAngle)
    (hab : b.value + a.value = 0) :
    (Instruction.phaseGate b r).program.toOperator *
      (Instruction.phaseGate a r).program.toOperator = 1 := by
  let F := StraightLine.singleSiteLift (fun _ => Qudit.Qubit) r
  change F (Qudit.Qubit.phaseShift b.value) * F (Qudit.Qubit.phaseShift a.value) = 1
  rw [← map_mul, Qudit.Qubit.phaseShift_mul, hab, Qudit.Qubit.phaseShift_zero, map_one]

/-- A canonical signed phase expression for each quarter-turn residue. -/
def PhaseAngle.ofQuarterTurns : Fin 4 → PhaseAngle :=
  ![.sum .halfPi .negHalfPi, .halfPi, .sum .halfPi .halfPi, .negHalfPi]

/-- Reading back a canonical quarter-turn expression recovers the residue. -/
theorem PhaseAngle.quarterTurns?_ofQuarterTurns (k : Fin 4) :
    (ofQuarterTurns k).quarterTurns? = some k := by
  fin_cases k <;> rfl

/-- The placed product of two phases with a known total quarter-turn residue. -/
theorem phaseGate_mul_of_quarterTurns (a b : PhaseAngle) (r : Fin 1 ↪ Fin n) {k : Fin 4}
    (h : (a.sum b).quarterTurns? = some k) :
    (Instruction.phaseGate b r).program.toOperator *
        (Instruction.phaseGate a r).program.toOperator =
      StraightLine.singleSiteLift (fun _ => Qudit.Qubit) r (Qudit.Qubit.S ^ k.val) := by
  let F := StraightLine.singleSiteLift (fun _ => Qudit.Qubit) r
  change F (Qudit.Qubit.phaseShift b.value) * F (Qudit.Qubit.phaseShift a.value) = _
  rw [← map_mul, Qudit.Qubit.phaseShift_mul, add_comm b.value a.value]
  exact congrArg F (PhaseAngle.phaseShift_of_quarterTurns (a := a.sum b) h)

/-- Fuse signed quarter turns modulo four and otherwise retain the ordinary angle sum. -/
def Instruction.exactPhaseProduct (a b : PhaseAngle) (r : Fin 1 ↪ Fin n) :
    StraightLine.ExactPairReduction program (phaseGate a r) (phaseGate b r) :=
  match h : (PhaseAngle.sum a b).quarterTurns? with
  | none => .fuse _ (phaseGate_mul a b r)
  | some k =>
    if hk : k = 0 then
      .cancel (by simpa [hk] using phaseGate_mul_of_quarterTurns a b r h)
    else
      .fuse (phaseGate (.ofQuarterTurns k) r) ((phaseGate_mul_of_quarterTurns a b r h).trans
        (congrArg (StraightLine.singleSiteLift (fun _ => Qudit.Qubit) r)
          (PhaseAngle.phaseShift_of_quarterTurns (PhaseAngle.quarterTurns?_ofQuarterTurns k)).symm))

/-- Phase fusion emits at most one instruction and introduces no CNOTs. -/
@[gate_family_law] def Instruction.phaseProduct : (phaseFamily (n := n)).Product program isCnot :=
  fun a b r => by
    have bounds : (exactPhaseProduct a b r).val.length ≤ 2 ∧
        (exactPhaseProduct a b r).val.countP isCnot = 0 := by
      unfold exactPhaseProduct
      split
      · simp [StraightLine.ExactPairReduction.fuse, isCnot]
      · split <;> simp [StraightLine.ExactPairReduction.cancel,
          StraightLine.ExactPairReduction.fuse, isCnot]
    exact (exactPhaseProduct a b r).withCost bounds.1 (bounds.2 ▸ Nat.zero_le _)

/-- Scalar phases fuse by angle addition at any width. -/
@[gate_family_law] def Instruction.globalPhaseProduct :
    (globalPhaseFamily (n := n)).Product program isCnot :=
  .fusion (· + ·) (fun a b _ => globalPhase_mul a b) (fun _ _ _ h => by contradiction)

/-- Fuse scalar expressions, including a scalar returned by Euler synthesis. -/
@[gate_family_law low] def Instruction.scalarGateProduct :
    (scalarGateFamily (n := n)).Product program isCnot :=
  .fusion PhaseAngle.fuse (fun a b _ => by
    change (Instruction.globalPhase (n := n) b.value).program.toOperator *
      (Instruction.globalPhase a.value).program.toOperator =
        (Instruction.globalPhase (a.fuse b).value).program.toOperator
    rw [PhaseAngle.value_fuse, globalPhase_mul])
    (fun _ _ _ h => by contradiction)

/-- Certified pair rules for the CNOT-counting parameterized optimizer. -/
abbrev PairRules (n : ℕ) :=
  List (StraightLine.PairRule (Instruction.program (n := n)) Instruction.isCnot)

/-- Family rules visible where this list is requested, in priority order. -/
abbrev Instruction.pairRules (rules : PairRules n := by collect_gate_family_laws) := rules

/-- Select the first applicable family law for two instructions in execution order. -/
def Instruction.reducePair? (g h : Instruction n)
    (rules : PairRules n := by collect_gate_family_laws) :
    Option (StraightLine.PairReduction program isCnot g h) :=
  StraightLine.PairRule.first? rules g h

/-- The product laws of the parameterized families give zero or one gates in execution order. -/
def Instruction.fuse? (g h : Instruction n) (rules : PairRules n := by collect_gate_family_laws) :
    Option (List (Instruction n)) := (g.reducePair? h rules).map Subtype.val

/-- Fuse a pair across intervening instructions allowed by the commutation test. -/
def fusePair? (g : Instruction n) (xs : List (Instruction n))
    (rules : PairRules n := by collect_gate_family_laws) : Option (List (Instruction n)) :=
  StraightLine.PairRule.rewrite rules Instruction.canPass g xs

/-- Contract the paper's five-gate phase decomposition of CZ at the head of a circuit. -/
def contractCZ? : StraightLine.RewriteRule (Instruction n)
  | .phaseGate .halfPi c, .phaseGate .halfPi t :: .cnot r ::
      .phaseGate .negHalfPi u :: .cnot s :: tail =>
    if ((c = controlWire r ∧ t = targetWire r) ∨ (c = targetWire r ∧ t = controlWire r)) ∧
        u = targetWire r ∧ s = r then
      some (.h (targetWire r) :: .cnot r :: .h (targetWire r) :: tail)
    else none
  | _, _ => none

/-- Apply the CZ contraction at the head if its angles and operands match. -/
def contractCZ (g : Instruction n) (xs : List (Instruction n)) : List (Instruction n) :=
  StraightLine.RewriteRule.step contractCZ? g xs

/-- Drop symbolic full turns and contract CNOT conjugations of a symbolic target Z. -/
def contractPhase? : StraightLine.RewriteRule (Instruction n)
  | .phaseGate a _, tail => if a.quarterTurns? = some 0 then some tail else none
  | .cnot r, .phaseGate a w :: .cnot s :: tail =>
    if a.quarterTurns? = some 2 ∧ w = targetWire r ∧ s = r then
      some (.phaseGate a (controlWire r) :: .phaseGate a w :: tail)
    else none
  | _, _ => none

private theorem contractPhase?_rel {R : List (Instruction n) → List (Instruction n) → Prop}
    (zero : ∀ a w tail, a.quarterTurns? = some 0 → R tail (.phaseGate a w :: tail))
    (target : ∀ a r tail, a.quarterTurns? = some 2 →
      R (.phaseGate a (controlWire r) :: .phaseGate a (targetWire r) :: tail)
        (.cnot r :: .phaseGate a (targetWire r) :: .cnot r :: tail))
    (g : Instruction n) (xs ys : List (Instruction n)) (hit : contractPhase? g xs = some ys) :
    R ys (g :: xs) := by
  unfold contractPhase? at hit
  split at hit
  · split at hit
    · cases hit
      exact zero _ _ _ ‹_›
    · contradiction
  · split at hit
    · obtain ⟨ha, rfl, rfl⟩ := ‹_ ∧ _ ∧ _›
      cases hit
      exact target _ _ _ ha
    · contradiction
  · contradiction

private theorem contractPhase?_spec (g : Instruction n) (xs ys : List (Instruction n))
    (hit : contractPhase? g xs = some ys) :
    StraightLine.RefinesCost Instruction.program Instruction.isCnot ys (g :: xs) := by
  apply contractPhase?_rel (g := g) (xs := xs) (ys := ys) (hit := hit)
  · intro a w tail ha
    have hid : (Instruction.phaseGate a w).program.toOperator = 1 := by
      change StraightLine.singleSiteLift (fun _ => Qudit.Qubit) w (Qudit.Qubit.phaseShift _) = 1
      simp [PhaseAngle.phaseShift_of_quarterTurns ha]
    exact ⟨by simp [StraightLine.denote_cons, hid], by simp, by simp [Instruction.isCnot]⟩
  · intro a r tail ha
    have hz : Qudit.Qubit.phaseShift a.value = Qudit.Qubit.pauliZ := by
      rw [PhaseAngle.phaseShift_of_quarterTurns ha]
      exact (pow_two _).trans Qudit.Qubit.S_mul_self
    apply StraightLine.RefinesCost.append (xs := [.cnot r, .phaseGate a (targetWire r), .cnot r])
      (ys := [.phaseGate a (controlWire r), .phaseGate a (targetWire r)]) _ (.refl tail)
    exact ⟨(denote_cnot_target_z_cnot r a hz).symm, by simp, Nat.zero_le _⟩

/-- Try an exact phase contraction before searching the suffix for a fusion partner. -/
def reduceHead? (rules : PairRules n) : StraightLine.RewriteRule (Instruction n) :=
  fun g tail => contractPhase? g tail <|> fusePair? g tail rules

/-- Insert an instruction, contracting a symbolic phase or fusing a pair in the optimized suffix. -/
def insertGate (g : Instruction n) (xs : List (Instruction n))
    (rules : PairRules n := by collect_gate_family_laws) : List (Instruction n) :=
  StraightLine.RewriteRule.step (reduceHead? rules) g xs

/-- The Hadamard and CNOT fragment used for exact direction reversal. -/
def cnotBasis : CnotBasis (Instruction n) n where
  h := .h
  cx := .cnot
  readH := fun | .h w => some w | _ => none
  readCx := Instruction.cnotWires?
  emitH := by
    intro g w hw
    cases g <;> cases hw
    rfl
  emitCx := fun {_ _} => emit_cnotWires _ _

/-- Select gates meeting either wire of the leading instruction. -/
def Instruction.overlaps (g h : Instruction n) : Bool := !decide (g.Disjoint h)

/-- Change CNOT direction through independent gates. -/
def reverseCnot? : StraightLine.RewriteRule (Instruction n) :=
  cnotBasis.rewrite Instruction.overlaps Instruction.canPass

/-- Exact periods, direction changes and nonadjacent CZ and target-Z templates. -/
def template? : StraightLine.RewriteRule (Instruction n) := fun g xs =>
  if g.isFullTurn then some xs else
  match g with
  | .h _ => reverseCnot? g xs
  | .phaseGate .halfPi _ =>
    contractCZ?.across 4 (fun _ => cnotBasis.select Instruction.overlaps g xs)
      Instruction.canPass g xs
  | .cnot _ => contractPhase?.across 2 Instruction.overlaps Instruction.canPass g xs
  | _ => none

private theorem template?_rel {R : List (Instruction n) → List (Instruction n) → Prop}
    (drop : ∀ g tail, g.isFullTurn = true → R tail (g :: tail))
    (reverse : ∀ g xs ys, reverseCnot? g xs = some ys → R ys (g :: xs))
    (cz : ∀ keep g xs ys, contractCZ?.across 4 keep Instruction.canPass g xs = some ys →
      R ys (g :: xs))
    (phase : ∀ g xs ys, contractPhase?.across 2 Instruction.overlaps Instruction.canPass
      g xs = some ys → R ys (g :: xs))
    (g : Instruction n) (xs ys : List (Instruction n)) (hit : template? g xs = some ys) :
    R ys (g :: xs) := by
  unfold template? at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    exact drop _ _ ‹_›
  · split at hit
    · exact reverse _ _ _ hit
    · exact cz _ _ _ _ hit
    · exact phase _ _ _ hit
    · contradiction

/-- A complete pass of local rewrites followed by block resynthesis. -/
def pipeline (rules : PairRules n) (xs : List (Instruction n)) : List (Instruction n) :=
  StraightLine.RewriteRule.scanThen contractCZ? xs fun s =>
  StraightLine.RewriteRule.scanThen (reduceHead? rules) s fun t =>
  StraightLine.RewriteRule.scanThen template? t fun u =>
  resynthesizeEuler (CnotSynthesis.mapBlocks Instruction.cnotWires? .cnot
    (PhasePolynomial.resynthesizeBlocks u))

/-- Repeat the whole pipeline while it strictly shortens the circuit. -/
def optimizeWith (rules : PairRules n) (xs : List (Instruction n)) : List (Instruction n) :=
  StraightLine.stabilize (pipeline rules) xs

/-- Contract CZ blocks and optimize symbolic phases with the declared pair rules. -/
def optimize (xs : List (Instruction n)) (rules : PairRules n := by collect_gate_family_laws) :
    List (Instruction n) := optimizeWith rules xs

/-- With the same family rules, another call returns exactly the same circuit. -/
theorem optimize_idempotent (xs : List (Instruction n))
    (rules : PairRules n := by collect_gate_family_laws) :
    optimize (optimize xs rules) rules = optimize xs rules :=
  StraightLine.stabilize_idempotent (pipeline rules) xs

private abbrev czPhaseBlock (r : Fin 2 ↪ Fin n) (c t : Fin 1 ↪ Fin n) :
    List (Instruction n) :=
  [.phaseGate .halfPi c, .phaseGate .halfPi t, .cnot r,
    .phaseGate .negHalfPi (targetWire r), .cnot r]

private abbrev czHadamardBlock (r : Fin 2 ↪ Fin n) : List (Instruction n) :=
  [.h (targetWire r), .cnot r, .h (targetWire r)]

private theorem contractCZ?_split {g : Instruction n} {xs ys : List (Instruction n)}
    (hit : contractCZ? g xs = some ys) :
    ∃ r c t tail,
      ((c = controlWire r ∧ t = targetWire r) ∨ (c = targetWire r ∧ t = controlWire r)) ∧
      g :: xs = czPhaseBlock r c t ++ tail ∧ ys = czHadamardBlock r ++ tail := by
  unfold contractCZ? at hit
  split at hit
  · split at hit
    · rename_i h
      obtain ⟨order, rfl, rfl⟩ := h
      exact ⟨_, _, _, _, order, rfl, (Option.some.inj hit).symm⟩
    · contradiction
  · contradiction

private theorem czPhaseBlock_perm (r : Fin 2 ↪ Fin n) {c t : Fin 1 ↪ Fin n}
    (order : (c = controlWire r ∧ t = targetWire r) ∨ (c = targetWire r ∧ t = controlWire r)) :
    (czPhaseBlock r (controlWire r) (targetWire r)).Perm (czPhaseBlock r c t) := by
  rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .rfl
  · exact .swap _ _ _

private theorem refinesCost_controlled_z_decompositions (r : Fin 2 ↪ Fin n)
    {c t : Fin 1 ↪ Fin n}
    (order : (c = controlWire r ∧ t = targetWire r) ∨ (c = targetWire r ∧ t = controlWire r)) :
    StraightLine.RefinesCost Instruction.program Instruction.isCnot
      (czHadamardBlock r) (czPhaseBlock r c t) := by
  have contraction : StraightLine.RefinesCost Instruction.program Instruction.isCnot
      (czHadamardBlock r) (czPhaseBlock r (controlWire r) (targetWire r)) :=
    ⟨denote_controlled_z_decompositions r, by simp, Nat.le_succ 1⟩
  have perm := czPhaseBlock_perm r order
  rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact contraction
  · have hd : (Instruction.phaseGate .halfPi (controlWire r)).Disjoint
        (.phaseGate .halfPi (targetWire r)) := by
      intro i j
      fin_cases i
      fin_cases j
      exact r.injective.ne (by decide : (0 : Fin 2) ≠ 1)
    exact contraction.trans (.of_perm perm
      (StraightLine.denote_swap_cons Instruction.program hd.commute _))

private theorem contractCZ?_spec (g : Instruction n) (xs ys : List (Instruction n))
    (hit : contractCZ? g xs = some ys) :
    StraightLine.RefinesCost Instruction.program Instruction.isCnot ys (g :: xs) := by
  obtain ⟨r, c, t, tail, order, hin, rfl⟩ := contractCZ?_split hit
  rw [hin]
  exact (refinesCost_controlled_z_decompositions r order).append (.refl tail)

/-- Any choice and order of certified rules preserves the operator, length bound and CNOT bound. -/
theorem optimizeWith_spec (rules : PairRules n) (xs : List (Instruction n)) :
    StraightLine.RefinesCost Instruction.program Instruction.isCnot (optimizeWith rules xs) xs := by
  refine StraightLine.stabilize_rel .refl (fun h k => h.trans k) ?_ xs
  intro input
  simp only [pipeline, StraightLine.RewriteRule.scanThen_apply]
  refine (resynthesizeEuler_spec _).trans ?_
  refine (CnotSynthesis.mapBlocks_spec _ _ emit_cnotWires Instruction.program (fun _ => rfl)
    Instruction.isCnot true (fun _ => rfl) _).trans ?_
  refine (PhasePolynomial.resynthesizeBlocks_spec _).trans ?_
  refine (StraightLine.RewriteRule.refinesCost_optimize template? ?_ _).trans ?_
  · refine template?_rel (R := StraightLine.RefinesCost Instruction.program Instruction.isCnot)
      ?_ (cnotBasis.rewrite_spec (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (pass := Instruction.canPass) Instruction.commute_of_canPass)
      (fun _ => StraightLine.RewriteRule.across_spec contractCZ?_spec
        (pass := Instruction.canPass) Instruction.commute_of_canPass)
      (StraightLine.RewriteRule.across_spec contractPhase?_spec
        (pass := Instruction.canPass) Instruction.commute_of_canPass)
    intro g tail h
    exact ⟨by rw [StraightLine.denote_cons, Instruction.toOperator_of_isFullTurn h, mul_one],
      by simp, by simp [List.countP_cons]⟩
  refine (StraightLine.RewriteRule.refinesCost_optimize (reduceHead? rules) ?_ _).trans
    (StraightLine.RewriteRule.refinesCost_optimize contractCZ? contractCZ?_spec input)
  exact StraightLine.RewriteRule.orElse_rel (right := fun g tail => fusePair? g tail rules)
    contractPhase?_spec (fun _ _ _ => StraightLine.PairRule.refinesCost_rewrite rules
      (fun _ _ => Instruction.commute_of_canPass))

/-- Optimization preserves the operator and bounds total length and CNOT count simultaneously. -/
theorem optimize_spec (xs : List (Instruction n))
    {rules : PairRules n} :
    StraightLine.RefinesCost Instruction.program Instruction.isCnot (optimize xs rules) xs :=
  optimizeWith_spec rules xs

/-- Optimization preserves the exact whole-register operator, including its global phase. -/
theorem denote_optimize (xs : List (Instruction n))
    {rules : PairRules n} :
    denote (optimize xs rules) = denote xs := (optimize_spec xs (rules := rules)).denote_eq

/-- Total gate count, including scalar instructions, never increases. -/
theorem length_optimize_le (xs : List (Instruction n))
    {rules : PairRules n} : (optimize xs rules).length ≤ xs.length :=
  (optimize_spec xs (rules := rules)).length_le

/-- Optimization never increases the number of CNOT gates. -/
theorem cnotCount_optimize_le (xs : List (Instruction n))
    {rules : PairRules n} :
    cnotCount (optimize xs rules) ≤ cnotCount xs := (optimize_spec xs (rules := rules)).countP_le

/-- A placement- and parameter-dependent price decreases weakly when respected by the pair and
CZ rules, target-Z contractions, and the mixed, CNOT and Euler block replacements. -/
theorem weightedCost_optimize_le (price : Instruction n → ℕ) (xs : List (Instruction n))
    {rules : PairRules n} (hpair : ∀ rule ∈ rules, rule.RespectsCost price)
    (hcz : ∀ r : Fin 2 ↪ Fin n,
      StraightLine.weightedCost price [.h (targetWire r), .cnot r, .h (targetWire r)] ≤
        StraightLine.weightedCost price
          [.phaseGate .halfPi (controlWire r), .phaseGate .halfPi (targetWire r), .cnot r,
            .phaseGate .negHalfPi (targetWire r), .cnot r])
    (htarget : ∀ (a : PhaseAngle) (r : Fin 2 ↪ Fin n), a.quarterTurns? = some 2 →
      price (.phaseGate a (controlWire r)) ≤ 2 * price (.cnot r))
    (hblocks : ∀ rs, StraightLine.weightedCost price ((CnotSynthesis.resynthesize rs).map .cnot) ≤
      StraightLine.weightedCost price (rs.map .cnot))
    (heuler : ∀ r (w : EulerWord), 6 < (w.emit r).length →
      StraightLine.weightedCost price (w.synthesize r) ≤
        StraightLine.weightedCost price (w.emit r))
    (hreverse : ∀ r, price (.cnot (reverseWires r)) ≤
      StraightLine.weightedCost price (cnotBasis.block r))
    (hpoly : ∀ gs, StraightLine.weightedCost price (PhasePolynomial.resynthesizeBlock gs) ≤
      StraightLine.weightedCost price gs) :
    StraightLine.weightedCost price (optimize xs rules) ≤ StraightLine.weightedCost price xs := by
  have phase : ∀ g xs ys, contractPhase? g xs = some ys →
      StraightLine.weightedCost price ys ≤ StraightLine.weightedCost price (g :: xs) := by
    intro g tail ys hit
    refine contractPhase?_rel (R := fun us vs =>
      StraightLine.weightedCost price us ≤ StraightLine.weightedCost price vs) ?_ ?_ g tail ys hit
    · intro a w suffix _
      simp [StraightLine.weightedCost_cons]
    · intro a r suffix ha
      simp only [StraightLine.weightedCost_cons]
      specialize htarget a r ha
      lia
  have cz : ∀ g xs ys, contractCZ? g xs = some ys →
      StraightLine.weightedCost price ys ≤ StraightLine.weightedCost price (g :: xs) := by
    intro g tail ys hit
    obtain ⟨r, c, t, suffix, order, hin, rfl⟩ := contractCZ?_split hit
    rw [hin]
    apply StraightLine.weightedCost_append_le
    rw [← StraightLine.weightedCost_eq_of_perm price (czPhaseBlock_perm r order)]
    exact hcz r
  refine StraightLine.stabilize_rel (R := fun ys xs =>
    StraightLine.weightedCost price ys ≤ StraightLine.weightedCost price xs)
    (fun _ => le_rfl) Nat.le_trans ?_ xs
  intro input
  simp only [pipeline, StraightLine.RewriteRule.scanThen_apply]
  refine (weightedCost_resynthesizeEuler_le price heuler _).trans ?_
  refine (CnotSynthesis.weightedCost_mapBlocks_le _ _ emit_cnotWires price hblocks _).trans ?_
  refine (PhasePolynomial.weightedCost_resynthesizeBlocks_le price hpoly _).trans ?_
  refine (StraightLine.RewriteRule.weightedCost_optimize_le template? price ?_ _).trans ?_
  · refine template?_rel (R := fun us vs =>
      StraightLine.weightedCost price us ≤ StraightLine.weightedCost price vs)
      ?_ (cnotBasis.rewrite_cost price hreverse)
      (fun _ => StraightLine.RewriteRule.weightedCost_across_le price cz)
      (StraightLine.RewriteRule.weightedCost_across_le price phase)
    intro g tail _
    simp [StraightLine.weightedCost_cons]
  refine (StraightLine.RewriteRule.weightedCost_optimize_le (reduceHead? rules) price ?_ _).trans
    (StraightLine.RewriteRule.weightedCost_optimize_le contractCZ? price ?_ input)
  · refine StraightLine.RewriteRule.orElse_rel (r := fun ys zs =>
      StraightLine.weightedCost price ys ≤ StraightLine.weightedCost price zs)
      (left := contractPhase?)
      (right := fun g tail => fusePair? g tail rules) ?_ ?_
    · exact phase
    · exact fun _ _ _ => StraightLine.PairRule.weightedCost_rewrite_le rules price hpair
  · exact cz

/-- The optimizer eliminates both CNOTs around an arbitrary phase on their control. -/
theorem optimize_cnot_control_phase_cnot (r : Fin 2 ↪ Fin n) (a : ℝ) :
    optimize [.cnot r, .phase a (controlWire r), .cnot r] = [.phase a (controlWire r)] := by
  let c := Instruction.cnot r
  let p := Instruction.phase a (controlWire r)
  let pair (g h : Instruction n) := g.fuse? h
  let scan (g : Instruction n) (tail : List (Instruction n)) :=
    contractPhase? g tail <|> StraightLine.fuseFirst? (pair g) g.canPass tail
  have pairHit : pair c c = some [] := by
    simp [pair, c, Instruction.fuse?, Instruction.reducePair?, StraightLine.PairRule.first?,
      List.findSome?, StraightLine.GateFamily.pairRule, Instruction.hadamardFamily,
      Instruction.cnotFamily, StraightLine.GateFamily.reduceAfter, Instruction.cnotProduct,
      StraightLine.GateFamily.Product.involution, StraightLine.PairReduction.cancel,
      StraightLine.ExactPairReduction.cancel, StraightLine.ExactPairReduction.withCost]
  have pass : c.canPass p = true := by simp [c, p, Instruction.phase, Instruction.canPass]
  have middle : scan p [c] = none := StraightLine.fuseFirst?_singleton (pair p) p.canPass c
  have head : scan c [p, c] = some [p] := by
    change StraightLine.fuseFirst? (pair c) c.canPass [p, c] = some [p]
    rw [StraightLine.fuseFirst?_cons_of_skip (show pair c p = none from rfl) pass,
      StraightLine.fuseFirst?_singleton, pairHit]
    rfl
  have empty : scan c [] = none := rfl
  have localPass : StraightLine.RewriteRule.optimize scan [c, p, c] = [p] := by
    simp only [StraightLine.RewriteRule.optimize, List.foldr_cons, List.foldr_nil,
      StraightLine.RewriteRule.step, empty, middle, head, Option.getD_none, Option.getD_some]
  let rules : PairRules n := by collect_gate_family_laws
  have reduced : pipeline rules [c, p, c] = [p] := by
    simp only [pipeline, StraightLine.RewriteRule.scanThen_apply]
    change resynthesizeEuler (CnotSynthesis.mapBlocks Instruction.cnotWires? .cnot
      (PhasePolynomial.resynthesizeBlocks (StraightLine.RewriteRule.optimize template?
        (StraightLine.RewriteRule.optimize scan [c, p, c])))) = [p]
    rw [localPass]
    rfl
  rw [optimize, optimizeWith, StraightLine.stabilize_eq]
  change StraightLine.repeatShortening (StraightLine.shorten (pipeline rules)) 3 [c, p, c] = [p]
  rw [StraightLine.repeatShortening, StraightLine.shorten, reduced]
  rfl

/-- The parameterized optimizer, with the family laws visible at the call site. -/
def optimizePass (rules : PairRules n := by collect_gate_family_laws) :
    Pass (List (Instruction n)) (StraightLine.RefinesCost Instruction.program Instruction.isCnot) :=
  ⟨fun xs => optimize xs rules, fun xs => optimize_spec xs⟩

end QuantumProgram.Parametric
