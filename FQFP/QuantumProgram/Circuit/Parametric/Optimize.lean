/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Parametric.MultiControl
public import FQFP.QuantumProgram.Circuit.StraightLine.GateFamilyAttribute

/-!
# Exact optimization of parameterized gate lists

The CZ pass replaces the two-CNOT phase decomposition by Hadamards around a single CNOT.
The next scan removes symbolic full turns, replaces a CNOT conjugation of target Z by Z on both
operands, and fuses phases modulo four when their angles are signed quarter turns. It cancels
pairs of Hadamards or CNOTs across disjoint gates. A phase can pass a CNOT on its control wire.
Two CNOTs can pass if neither changes the other's control.
Scalar phases have empty support. Matching uses the ordered operands.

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

/-- Select CNOT gates for resource accounting. -/
def Instruction.isCnot : Instruction n → Bool
  | .cnot _ => true
  | _ => false

/-- Number of CNOTs in a straight-line circuit. -/
abbrev cnotCount (xs : List (Instruction n)) : ℕ := xs.countP Instruction.isCnot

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

/-- Scalar phases have a single empty operand key. -/
abbrev Instruction.globalPhaseFamily : StraightLine.GateFamily (Instruction n) Unit ℝ :=
  ⟨fun a _ => .globalPhase a, fun | .globalPhase a => some ⟨(a, ()), rfl⟩ | _ => none⟩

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

/-- The residue modulo one turn of an angle built entirely from signed quarter turns. -/
def PhaseAngle.quarterTurns? : PhaseAngle → Option (Fin 4)
  | .radians _ => none
  | .halfPi => some 1
  | .negHalfPi => some 3
  | .sum a b => return (← a.quarterTurns?) + (← b.quarterTurns?)

private theorem s_pow_four : Qudit.Qubit.S ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two, pow_two, Qudit.Qubit.S_mul_self,
    Qudit.Qubit.pauliZ_mul_self]

/-- A recognized phase acts by the corresponding power of the quarter-turn gate. -/
theorem PhaseAngle.phaseShift_of_quarterTurns {a : PhaseAngle} {k : Fin 4}
    (h : a.quarterTurns? = some k) :
    Qudit.Qubit.phaseShift a.value = Qudit.Qubit.S ^ k.val := by
  induction a generalizing k with
  | radians => contradiction
  | halfPi =>
    obtain rfl := Option.some.inj h
    exact (pow_one _).symm
  | negHalfPi =>
    obtain rfl := Option.some.inj h
    apply left_inv_eq_right_inv (a := Qudit.Qubit.S)
    · rw [Qudit.Qubit.S, Qudit.Qubit.phaseShift_mul]
      simp [PhaseAngle.value, neg_div]
    · exact (pow_succ' Qudit.Qubit.S 3).symm.trans s_pow_four
  | sum a b ha hb =>
    obtain ⟨i, hi, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj hk
    rw [PhaseAngle.value, ← Qudit.Qubit.phaseShift_mul, ha hi, hb hj, ← pow_add]
    exact pow_eq_pow_mod _ s_pow_four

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

/-- Contract CZ decompositions, then reduce symbolic phases and pairs on the same scan. -/
def optimizeWith (rules : PairRules n) (xs : List (Instruction n)) : List (Instruction n) :=
  StraightLine.RewriteRule.optimize (reduceHead? rules)
    (StraightLine.RewriteRule.optimize contractCZ? xs)

/-- Contract CZ blocks and optimize symbolic phases with the declared pair rules. -/
def optimize (xs : List (Instruction n)) (rules : PairRules n := by collect_gate_family_laws) :
    List (Instruction n) := optimizeWith rules xs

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
  refine (StraightLine.RewriteRule.refinesCost_optimize (reduceHead? rules) ?_ _).trans
    (StraightLine.RewriteRule.refinesCost_optimize contractCZ? contractCZ?_spec xs)
  intro g tail ys hit
  rcases (Option.orElse_eq_some _ _ _).mp hit with h | ⟨_, h⟩
  · exact contractPhase?_spec g tail ys h
  · exact StraightLine.PairRule.refinesCost_rewrite rules
      (fun _ _ => Instruction.commute_of_canPass) h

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
CZ rules, and when the two removed CNOTs pay for the extra Z on the control. -/
theorem weightedCost_optimize_le (price : Instruction n → ℕ) (xs : List (Instruction n))
    {rules : PairRules n} (hpair : ∀ rule ∈ rules, rule.RespectsCost price)
    (hcz : ∀ r : Fin 2 ↪ Fin n,
      StraightLine.weightedCost price [.h (targetWire r), .cnot r, .h (targetWire r)] ≤
        StraightLine.weightedCost price
          [.phaseGate .halfPi (controlWire r), .phaseGate .halfPi (targetWire r), .cnot r,
            .phaseGate .negHalfPi (targetWire r), .cnot r])
    (htarget : ∀ (a : PhaseAngle) (r : Fin 2 ↪ Fin n), a.quarterTurns? = some 2 →
      price (.phaseGate a (controlWire r)) ≤ 2 * price (.cnot r)) :
    StraightLine.weightedCost price (optimize xs rules) ≤ StraightLine.weightedCost price xs := by
  refine (StraightLine.RewriteRule.weightedCost_optimize_le (reduceHead? rules) price ?_ _).trans
    (StraightLine.RewriteRule.weightedCost_optimize_le contractCZ? price ?_ _)
  · intro g tail ys hit
    rcases (Option.orElse_eq_some _ _ _).mp hit with h | ⟨_, h⟩
    · apply contractPhase?_rel (R := fun ys xs =>
        StraightLine.weightedCost price ys ≤ StraightLine.weightedCost price xs) _ _ g tail ys h
      · intro a w suffix _
        simp [StraightLine.weightedCost_cons]
      · intro a r suffix ha
        simp only [StraightLine.weightedCost_cons]
        specialize htarget a r ha
        lia
    · exact StraightLine.PairRule.weightedCost_rewrite_le rules price hpair h
  · intro g tail ys hit
    obtain ⟨r, c, t, suffix, order, hin, rfl⟩ := contractCZ?_split hit
    rw [hin]
    apply StraightLine.weightedCost_append_le
    rw [← StraightLine.weightedCost_eq_of_perm price (czPhaseBlock_perm r order)]
    exact hcz r

/-- The optimizer eliminates both CNOTs around an arbitrary phase on their control. -/
theorem optimize_cnot_control_phase_cnot (r : Fin 2 ↪ Fin n) (a : ℝ) :
    optimize [.cnot r, .phase a (controlWire r), .cnot r] = [.phase a (controlWire r)] := by
  let c := Instruction.cnot r
  let p := Instruction.phase a (controlWire r)
  let pair (g h : Instruction n) := g.fuse? h
  let scan (g : Instruction n) (tail : List (Instruction n)) :=
    contractPhase? g tail <|> StraightLine.fuseFirst? (pair g) g.canPass tail
  change StraightLine.RewriteRule.optimize scan [c, p, c] = [p]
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
  simp [StraightLine.RewriteRule.optimize, StraightLine.RewriteRule.step, empty, middle, head]

section

private abbrev edge : Fin 2 ↪ Fin 3 := Fin.castSuccEmb
private abbrev spare : Fin 1 ↪ Fin 3 := ⟨fun _ => 2, Function.injective_of_subsingleton _⟩

-- Real angles retain the same representation through a parameterized circuit builder.
private def realPhase (a : ℝ) : Instruction 3 := .phase a spare

-- A single symbolic full turn disappears and exposes the two surrounding Hadamards.
example :
    let zero := Instruction.phaseGate (.sum .halfPi .negHalfPi) spare
    optimize [zero] = [] ∧ optimize [.h spare, zero, .h spare] = [] := ⟨rfl, rfl⟩

-- Two target quarter turns first fuse into Z, exposing the conjugation in the same scan.
example :
    let s := Instruction.phaseGate .halfPi (targetWire edge)
    let z := Instruction.phaseGate (.sum .halfPi .halfPi)
    optimize [.cnot edge, s, s, .cnot edge] = [z (controlWire edge), z (targetWire edge)] := rfl

-- A negative half turn also gives Z; reversed CNOT operands block the contraction.
example :
    let z := Instruction.phaseGate (.sum .negHalfPi .negHalfPi)
    let t := z (targetWire edge)
    optimize [.cnot edge, t, .cnot edge] = [z (controlWire edge), t] ∧
      optimize [.cnot edge, t, .cnot (reverseWires edge)] =
        [.cnot edge, t, .cnot (reverseWires edge)] := ⟨rfl, rfl⟩

example : optimize [.phase (Real.pi / 2) spare, .phase (-Real.pi / 2) spare] =
    optimize [realPhase (Real.pi / 2), realPhase (-Real.pi / 2)] := rfl

example : (optimize [realPhase (Real.pi / 2), realPhase (-Real.pi / 2)]).length = 1 := rfl

-- Both signed orders cancel even with a commuting CNOT between them.
example :
    let p := Instruction.phaseGate .halfPi (controlWire edge)
    let q := Instruction.phaseGate .negHalfPi (controlWire edge)
    optimize [p, .cnot edge, q] = [.cnot edge] ∧ optimize [q, p] = [] := ⟨rfl, rfl⟩

-- Four quarter turns cancel. Nested signed sums normalize to the same representative.
example :
    let p := Instruction.phaseGate .halfPi spare
    let q := Instruction.phaseGate .negHalfPi spare
    let half := Instruction.phaseGate (.sum .halfPi .halfPi) spare
    optimize [p, p, p, p] = [] ∧ optimize [q, q, q] = [p] ∧
      optimize [half, half] = [] ∧ optimize [q, q] = [half] := ⟨rfl, rfl, rfl, rfl⟩

-- A real-valued leaf keeps the mixed expression exact, even inside a nested sum.
example (θ : ℝ) :
    let a := PhaseAngle.sum .halfPi (.radians θ)
    optimize [.phaseGate a spare, .phaseGate .negHalfPi spare] =
      [.phaseGate (.sum a .negHalfPi) spare] := rfl

-- The same angles on distinct wires do not cancel.
example :
    let xs := [Instruction.phaseGate .halfPi spare, .phaseGate .negHalfPi (controlWire edge)]
    optimize xs = xs := rfl

-- The intervening CNOT can share the control or the target, but cannot read the first target.
example :
    let a := Instruction.cnot edge
    let b := Instruction.cnot (cnotWires (0 : Fin 3) 2 (by decide))
    let c := Instruction.cnot (cnotWires (2 : Fin 3) 1 (by decide))
    let d := Instruction.cnot (cnotWires (1 : Fin 3) 2 (by decide))
    optimize [a, b, a] = [b] ∧ optimize [a, c, a] = [c] ∧
      optimize [a, d, a] = [a, d, a] ∧ optimize [d, a, d] = [d, a, d] :=
  ⟨rfl, rfl, rfl, rfl⟩

section

-- A local width-three law takes precedence only at that width and within this section.
@[local gate_family_law high] private def keepCnotPair :
    (Instruction.cnotFamily (n := 3)).Product Instruction.program Instruction.isCnot :=
  fun _ _ _ => ⟨_, .refl _⟩

example : optimize [.cnot edge, .cnot edge] = [.cnot edge, .cnot edge] := rfl

example (xs : List (Instruction 3)) : denote (optimize xs) = denote xs := denote_optimize xs

example : let r := Function.Embedding.refl (Fin 2)
    optimize [.cnot r, .cnot r] = [] := rfl

end

example : optimize [.cnot edge, .cnot edge] = [] := rfl

-- On overlapping rules, the first success decides whether this CNOT pair is kept or cancelled.
example :
    let keep : StraightLine.PairRule Instruction.program (Instruction.isCnot (n := 3)) :=
      fun g h => some ⟨[g, h], .refl _⟩
    let xs := [Instruction.cnot edge, .cnot edge]
    optimizeWith (keep :: Instruction.pairRules) xs = xs ∧
      optimizeWith (Instruction.pairRules ++ [keep]) xs = [] := ⟨rfl, rfl⟩

-- The scalar family also fuses on an empty register.
example (a b : ℝ) : optimize [Instruction.globalPhase (n := 0) a, .globalPhase b] =
    [.globalPhase (a + b)] := rfl

-- The CZ circuit shrinks from five gates to three and saves exactly one CNOT.
example :
    let xs : List (Instruction 3) :=
      [.phaseGate .halfPi (controlWire edge), .phaseGate .halfPi (targetWire edge),
        .cnot edge, .phaseGate .negHalfPi (targetWire edge), .cnot edge]
    optimize xs = [.h (targetWire edge), .cnot edge, .h (targetWire edge)] ∧
      (xs.length, cnotCount xs) = (5, 2) ∧
      ((optimize xs).length, cnotCount (optimize xs)) = (3, 1) :=
  ⟨rfl, rfl, rfl⟩

-- An arbitrary middle angle does not qualify as a negative quarter turn.
example (a : ℝ) :
    let xs := [Instruction.phaseGate .halfPi (controlWire edge),
      .phaseGate .halfPi (targetWire edge), .cnot edge, .phase a (targetWire edge), .cnot edge]
    optimize xs = xs := rfl

-- All three pair rules fire across a spectator wire. The two CNOTs keep their operand order.
example (a b c : ℝ) :
    optimize [.h (controlWire edge), .phase a spare, .h (controlWire edge), .cnot edge,
      .phase b spare, .cnot edge, .phase c spare] = [.phase (a + (b + c)) spare] := by
  rfl

-- The phase scan can also pass the CNOT in order to fuse two control phases.
example (a b : ℝ) :
    optimize [.phase a (controlWire edge), .cnot edge, .phase b (controlWire edge)] =
      [.cnot edge, .phase (a + b) (controlWire edge)] := by
  rfl

-- The shared target blocks the search, even though another identical CNOT follows it.
example (a : ℝ) :
    let xs := [Instruction.cnot edge, .phase a (targetWire edge), .cnot edge]
    optimize xs = xs := by
  rfl

example (a b : ℝ) :
    let xs := [Instruction.phase a (targetWire edge), .cnot edge, .phase b (targetWire edge)]
    optimize xs = xs := by
  rfl

example : optimize [.cnot edge, .cnot (reverseWires edge)] =
    [.cnot edge, .cnot (reverseWires edge)] := by
  rfl

end

end QuantumProgram.Parametric
