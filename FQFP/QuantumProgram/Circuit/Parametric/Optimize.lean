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
The next scan fuses phase angles and cancels pairs of Hadamards or CNOTs. It skips disjoint gates
and can move a phase through a CNOT on its control wire. Two CNOTs can pass if neither changes
the other's control. A phase on the target blocks the scan.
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

/-- CNOTs commute when neither one writes the control bit read by the other. -/
theorem commute_cnot_cnot (r s : Fin 2 ↪ Fin n) (hrs : r 0 ≠ s 1) (hsr : s 0 ≠ r 1) :
    Commute (Instruction.cnot r).program.toOperator (Instruction.cnot s).program.toOperator := by
  apply (registerBasis (Qudit.ZBasis 2) n).toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, cnot_apply_registerBasis]
  apply congrArg (registerBasis (Qudit.ZBasis 2) n)
  funext i
  by_cases ht : r 1 = s 1 <;> by_cases hi : i = r 1 <;> by_cases hj : i = s 1 <;>
    simp_all [Function.update_apply, add_left_comm]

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

/-- Cancel opposite signed quarter turns and add all other phase angles on the same wire. -/
@[gate_family_law] def Instruction.phaseProduct : (phaseFamily (n := n)).Product program isCnot
  | .halfPi, .negHalfPi, r => .cancel (phaseGate_mul_eq_one r _ _ (by simp [PhaseAngle.value,
      neg_div]))
  | .negHalfPi, .halfPi, r => .cancel (phaseGate_mul_eq_one r _ _ (by simp [PhaseAngle.value,
      neg_div]))
  | a, b, r => .fuse _ (phaseGate_mul a b r) (fun h => by contradiction)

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

/-- Insert an instruction, attempting a single rewrite in the already optimized suffix. -/
def insertGate (g : Instruction n) (xs : List (Instruction n))
    (rules : PairRules n := by collect_gate_family_laws) : List (Instruction n) :=
  StraightLine.RewriteRule.step (StraightLine.PairRule.rewrite rules Instruction.canPass) g xs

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

/-- Contract CZ decompositions, then fuse pairs using the supplied rules in priority order. -/
def optimizeWith (rules : PairRules n) (xs : List (Instruction n)) : List (Instruction n) :=
  StraightLine.RewriteRule.optimize (StraightLine.PairRule.rewrite rules Instruction.canPass)
    (StraightLine.RewriteRule.optimize contractCZ? xs)

/-- Contract contiguous CZ decompositions before scanning with the declared family laws. -/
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
  refine (StraightLine.RewriteRule.refinesCost_optimize _ ?_ _).trans
    (StraightLine.RewriteRule.refinesCost_optimize contractCZ? contractCZ?_spec xs)
  intro g tail ys hit
  exact StraightLine.PairRule.refinesCost_rewrite rules
    (fun _ _ => Instruction.commute_of_canPass) hit

/-- Both passes preserve the operator and bound total length and CNOT count simultaneously. -/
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

/-- Both passes together never increase the number of CNOT gates. -/
theorem cnotCount_optimize_le (xs : List (Instruction n))
    {rules : PairRules n} :
    cnotCount (optimize xs rules) ≤ cnotCount xs := (optimize_spec xs (rules := rules)).countP_le

/-- A placement- and parameter-dependent price decreases weakly if the pair rules and the
canonical CZ contraction each respect it. The two leading CZ phases can occur in either order. -/
theorem weightedCost_optimize_le (price : Instruction n → ℕ) (xs : List (Instruction n))
    {rules : PairRules n} (hpair : ∀ rule ∈ rules, rule.RespectsCost price)
    (hcz : ∀ r : Fin 2 ↪ Fin n,
      StraightLine.weightedCost price [.h (targetWire r), .cnot r, .h (targetWire r)] ≤
        StraightLine.weightedCost price
          [.phaseGate .halfPi (controlWire r), .phaseGate .halfPi (targetWire r), .cnot r,
            .phaseGate .negHalfPi (targetWire r), .cnot r]) :
    StraightLine.weightedCost price (optimize xs rules) ≤ StraightLine.weightedCost price xs := by
  refine (StraightLine.RewriteRule.weightedCost_optimize_le _ price
    (fun _ _ _ => StraightLine.PairRule.weightedCost_rewrite_le rules price hpair) _).trans ?_
  apply StraightLine.RewriteRule.weightedCost_optimize_le
  intro g tail ys hit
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
  let scan (g : Instruction n) := StraightLine.fuseFirst? (pair g) (g.canPass)
  change StraightLine.RewriteRule.optimize scan [c, p, c] = [p]
  have pairHit : pair c c = some [] := by
    simp [pair, c, Instruction.fuse?, Instruction.reducePair?, StraightLine.PairRule.first?,
      List.findSome?, StraightLine.GateFamily.pairRule, Instruction.hadamardFamily,
      Instruction.cnotFamily, StraightLine.GateFamily.reduceAfter, Instruction.cnotProduct,
      StraightLine.GateFamily.Product.involution, StraightLine.PairReduction.cancel]
  have pass : c.canPass p = true := by simp [c, p, Instruction.phase, Instruction.canPass]
  have middle : scan p [c] = none := StraightLine.fuseFirst?_singleton _ _ _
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

example : optimize [.phase (Real.pi / 2) spare, .phase (-Real.pi / 2) spare] =
    optimize [realPhase (Real.pi / 2), realPhase (-Real.pi / 2)] := rfl

example : (optimize [realPhase (Real.pi / 2), realPhase (-Real.pi / 2)]).length = 1 := rfl

-- Both signed orders cancel even with a commuting CNOT between them.
example :
    let p := Instruction.phaseGate .halfPi (controlWire edge)
    let q := Instruction.phaseGate .negHalfPi (controlWire edge)
    optimize [p, .cnot edge, q] = [.cnot edge] ∧ optimize [q, p] = [] := ⟨rfl, rfl⟩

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
