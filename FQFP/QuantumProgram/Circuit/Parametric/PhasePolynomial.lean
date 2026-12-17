/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CnotSynthesis
public import FQFP.QuantumProgram.Circuit.StraightLine.Search

/-!
# Exact resynthesis of CNOT–phase blocks

A mixed block acts on a basis word by a linear map over the bits and a sum of angles
conditioned on input parities. Collect angles with the same parity, synthesize each term
by computing and uncomputing that parity, then emit the residual linear map. Keep the
candidate only when it shortens the circuit without increasing the CNOT count.
-/

@[expose] public section

namespace QuantumProgram.Parametric

variable {n : ℕ}

/-- Recover the ordered pair of a parameterized CNOT instruction. -/
def Instruction.cnotWires? : Instruction n → Option (Fin 2 ↪ Fin n)
  | .cnot r => some r
  | _ => none

/-- Decoding a CNOT determines the original instruction. -/
theorem emit_cnotWires (g : Instruction n) (r : Fin 2 ↪ Fin n)
    (h : g.cnotWires? = some r) : Instruction.cnot r = g := by
  cases g <;> cases h
  rfl

namespace PhasePolynomial

open Qudit CnotSynthesis

/-- A symbolic angle conditioned on the parity of the selected input bits. -/
abbrev Term (n : ℕ) := BitVec n × PhaseAngle
private noncomputable abbrev ket (x : Fin n → Fin 2) := registerBasis (ZBasis 2) n x

private noncomputable def factor (a : PhaseAngle) (b : Fin 2) : ℂ :=
  if b = 0 then 1 else Complex.exp (a.value * Complex.I)

private theorem factor_fuse (a b : PhaseAngle) (v : Fin 2) :
    factor (a.fuse b) v = factor a v * factor b v := by
  by_cases h : v = 0 <;> simp [factor, h, PhaseAngle.value_fuse, add_mul, Complex.exp_add]

private theorem factor_full_turn {a : PhaseAngle} (h : a.quarterTurns? = some 0) (v : Fin 2) :
    factor a v = 1 := by
  have he : Qubit.phaseShift a.value = 1 := by simp [PhaseAngle.phaseShift_of_quarterTurns h]
  have hd := congrArg (fun u => endToMatrix 2 u 1 1) he
  simp [Qubit.phaseShift, endToMatrix_matrixToEnd] at hd
  simp [factor, hd]

private noncomputable def weight (x : Fin n → Fin 2) : List (Term n) → ℂ
  | [] => 1
  | (mask, a) :: ts => factor a (parity mask x) * weight x ts

/-- Accumulate a coefficient without comparing symbolic angles. -/
def insertTerm (mask : BitVec n) (a : PhaseAngle) : List (Term n) → List (Term n)
  | [] => [(mask, a)]
  | (m, b) :: ts =>
    if mask = m then (m, a.fuse b) :: ts else (m, b) :: insertTerm mask a ts

private theorem weight_insert (x : Fin n → Fin 2) (mask : BitVec n) (a : PhaseAngle)
    (ts : List (Term n)) :
    weight x (insertTerm mask a ts) = factor a (parity mask x) * weight x ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨m, b⟩ := t
    by_cases h : mask = m <;> simp [insertTerm, h, weight, factor_fuse, ih, mul_assoc,
      mul_left_comm]

/-- A phase polynomial followed by a reversible linear transformation. -/
structure Block (n : ℕ) where
  /-- Angles collected by input parity. -/
  terms : List (Term n)
  /-- CNOT witness for the output linear transformation. -/
  linear : List (Edge n)

/-- Extract parity masks in the current linear coordinates. -/
def analyze (rows : Rows n) : List (Instruction n) → Option (Block n)
  | [] => some ⟨[], []⟩
  | .cnot r :: gs => do
    let b ← analyze (addRow rows r) gs
    return { b with linear := r :: b.linear }
  | .phaseGate a w :: gs => do
    let b ← analyze rows gs
    return { b with terms := insertTerm rows[(w 0).val] a b.terms }
  | _ :: _ => none

private theorem analyze_sound (gs : List (Instruction n)) (rows : Rows n) (b : Block n)
    (h : analyze rows gs = some b) (x : Fin n → Fin 2) :
    denote gs (ket (applyRows rows x)) =
      weight x b.terms • ket (applyRows (b.linear.foldl addRow rows) x) := by
  induction gs generalizing rows b with
  | nil =>
    obtain rfl := Option.some.inj h
    simp [StraightLine.denote_nil, weight]
  | cons g gs ih =>
    cases g with
    | h | scalarGate => contradiction
    | cnot r =>
      obtain ⟨b, hb, he⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj he
      simpa only [StraightLine.denote_cons, mul_apply_eq_comp, cnot_apply_registerBasis,
        ← applyRows_add, List.foldl_cons, ket] using ih _ b hb
    | phaseGate a w =>
      obtain ⟨b, hb, he⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj he
      simp only [StraightLine.denote_cons, mul_apply_eq_comp, ket, phaseGate_apply_registerBasis,
        map_smul, ih _ b hb, weight_insert, mul_smul]
      rfl

/-- Compute a parity, phase its selected wire, then undo the computation. -/
def gadget (cs : List (Edge n)) (a : PhaseAngle) (w : Fin 1 ↪ Fin n) :=
  cs.map Instruction.cnot ++ .phaseGate a w :: cs.reverse.map .cnot

private theorem gadget_sound (cs : List (Edge n)) (a : PhaseAngle) (w : Fin 1 ↪ Fin n)
    (x : Fin n → Fin 2) :
    denote (gadget cs a w) (ket x) =
      factor a (parity (matrix cs)[(w 0).val] x) • ket x := by
  simp only [gadget, StraightLine.denote_append, StraightLine.denote_cons, mul_apply_eq_comp,
    ket, denote_apply_registerBasis cs, phaseGate_apply_registerBasis, map_smul]
  rw [matrix, denote_foldl, foldl_addRow_reverse, applyRows_identity]
  rfl

/-- Compute a parity into its first participating wire with a star of CNOTs. -/
def parityNetwork? (mask : BitVec n) : Option (Fin n × List (Edge n)) := do
  let wires := (List.finRange n).filter fun i => mask[i.val]
  let pivot :: rest := wires | none
  let cs := rest.filterMap fun i => if h : i ≠ pivot then some (cnotWires i pivot h) else none
  if (matrix cs)[pivot.val] = mask then some (pivot, cs) else none

private theorem parityNetwork?_row {mask : BitVec n} {p : Fin n × List (Edge n)}
    (h : parityNetwork? mask = some p) : (matrix p.2)[p.1.val] = mask := by
  unfold parityNetwork? at h
  dsimp only at h
  split at h
  · split at h
    · obtain rfl := Option.some.inj h
      assumption
    · contradiction
  · contradiction

/-- Implement one collected coefficient, omitting symbolic full turns. -/
def emitTerm : Term n → Option (List (Instruction n))
  | (mask, a) => if a.quarterTurns? = some 0 then some [] else
    (parityNetwork? mask).map fun (pivot, cs) =>
      gadget cs a ⟨fun _ => pivot, Function.injective_of_subsingleton _⟩

private theorem emitTerm_sound (t : Term n) {ys : List (Instruction n)}
    (h : emitTerm t = some ys) (x : Fin n → Fin 2) :
    denote ys (ket x) = factor t.2 (parity t.1 x) • ket x := by
  obtain ⟨mask, a⟩ := t
  simp only [emitTerm] at h
  split at h
  · rename_i hz
    obtain rfl := Option.some.inj h
    simp [StraightLine.denote_nil, factor_full_turn hz]
  · obtain ⟨⟨pivot, cs⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (gadget_sound _ _ _ x).trans (by rw [← parityNetwork?_row hp]; rfl)

private theorem emitTerms_sound (ts : List (Term n)) (pieces : List (List (Instruction n)))
    (h : ts.mapM emitTerm = some pieces) (x : Fin n → Fin 2) :
    denote pieces.flatten (ket x) = weight x ts • ket x := by
  induction ts generalizing pieces with
  | nil =>
    obtain rfl := Option.some.inj h
    simp [StraightLine.denote_nil, weight]
  | cons t ts ih =>
    rw [List.mapM_cons] at h
    obtain ⟨p, hp, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ps, hps, he⟩ := Option.bind_eq_some_iff.mp hs
    obtain rfl := Option.some.inj he
    simp only [List.flatten_cons, StraightLine.denote_append, mul_apply_eq_comp,
      emitTerm_sound t hp, map_smul, ih ps hps, weight, mul_smul]

/-- Cancel adjacent inverse row operations where two synthesized networks meet. -/
def cancelBoundary? : StraightLine.RewriteRule (Instruction n)
  | .cnot r, .cnot s :: tail => if r = s then some tail else none
  | _, _ => none

private theorem cancelBoundary_sound (g : Instruction n) (xs ys : List (Instruction n))
    (hit : cancelBoundary? g xs = some ys) : denote ys = denote (g :: xs) := by
  unfold cancelBoundary? at hit
  split at hit
  · split at hit
    · subst_vars
      obtain rfl := Option.some.inj hit
      simp [StraightLine.denote_cons, mul_assoc, cnot_mul_self]
    · contradiction
  · contradiction

private theorem weight_perm (x : Fin n → Fin 2) {ts us : List (Term n)} (h : ts.Perm us) :
    weight x ts = weight x us := by
  induction h with
  | nil => rfl
  | cons a _ ih => cases a; simp only [weight, ih]
  | swap a b => cases a; cases b; simp only [weight, mul_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

/-- Group gadgets by their accumulator wire and then by mask. -/
def grouped (ts : List (Term n)) : List (Term n) :=
  ts.insertionSort fun a b =>
    toLex (a.1.ctz.toNat, a.1.toNat) ≤ toLex (b.1.ctz.toNat, b.1.toNat)

/-- Emit collected phase gadgets followed by a synthesized residual CNOT circuit. -/
def candidateWith (order : List (Term n) → List (Term n))
    (gs : List (Instruction n)) : Option (List (Instruction n)) := do
  let b ← analyze (identityRows n) gs
  let pieces ← (order b.terms).mapM emitTerm
  return StraightLine.RewriteRule.optimize cancelBoundary?
    (pieces.flatten ++ (resynthesize b.linear).map .cnot)

theorem candidateWith_sound {order : List (Term n) → List (Term n)}
    (perm : ∀ ts, (order ts).Perm ts) {gs ys : List (Instruction n)}
    (h : candidateWith order gs = some ys) :
    denote ys = denote gs := by
  obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ps, hp, he⟩ := Option.bind_eq_some_iff.mp hs
  obtain rfl := Option.some.inj he
  refine (StraightLine.RewriteRule.denote_optimize _ _ cancelBoundary_sound _).trans ?_
  apply (registerBasis (ZBasis 2) n).toBasis.ext
  intro x
  have orig := analyze_sound gs _ b hb x
  rw [applyRows_identity] at orig
  simpa only [OrthonormalBasis.coe_toBasis, StraightLine.denote_append, mul_apply_eq_comp,
    emitTerms_sound _ _ hp, weight_perm x (perm _), map_smul,
    (resynthesize_spec b.linear).1, denote_apply_registerBasis, matrix, ket] using orig.symm

/-- Emit in collection order with adjacent cancellation. -/
def candidate (gs : List (Instruction n)) := candidateWith id gs

/-- Synthesize transitions between successive parities jointly. The linear map between
two phases toggles only the symmetric difference when both use the same accumulator. -/
def sharedCandidate (gs : List (Instruction n)) : Option (List (Instruction n)) :=
  (candidateWith grouped gs).map (mapBlocks Instruction.cnotWires? .cnot)

theorem sharedCandidate_sound {gs ys : List (Instruction n)}
    (h : sharedCandidate gs = some ys) : denote ys = denote gs := by
  obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (mapBlocks_spec _ _ emit_cnotWires Instruction.program (fun _ => rfl)
    Instruction.isCnot true (fun _ => rfl) zs).denote_eq.trans
      (candidateWith_sound (fun _ => List.perm_insertionSort _ _) hz)

/-- Retain the cheaper of the two orderings, subject to the original CNOT budget. -/
def accept (input best : List (Instruction n)) (proposal : Option (List (Instruction n))) :=
  match proposal with
  | none => best
  | some ys => if ys.length < best.length ∧ cnotCount ys ≤ cnotCount input then ys else best

private theorem accept_spec {xs best : List (Instruction n)}
    (hb : StraightLine.RefinesCost Instruction.program Instruction.isCnot best xs)
    {proposal : Option (List (Instruction n))}
    (hp : ∀ {ys}, proposal = some ys → denote ys = denote xs) :
    StraightLine.RefinesCost Instruction.program Instruction.isCnot
      (accept xs best proposal) xs := by
  cases proposal with
  | none => exact hb
  | some ys =>
    simp only [accept]
    split
    · rename_i h
      exact ⟨hp rfl, h.1.le.trans hb.length_le, h.2⟩
    · exact hb

/-- Two wires have only one nonsingleton input parity. Sharing requires at least
three distinct CNOT operands. Avoid analyzing the same small block twice. -/
def mayShare (gs : List (Instruction n)) : Bool :=
  match gs.findSome? Instruction.cnotWires? with
  | none => false
  | some r =>
    let outside (i : Fin n) := i != r 0 && i != r 1
    gs.any fun g => match g with
      | .cnot s => outside (s 0) || outside (s 1)
      | _ => false

/-- Resynthesize a mixed block, accepting a shorter candidate within the input CNOT budget. -/
def resynthesizeBlock (gs : List (Instruction n)) : List (Instruction n) := Id.run do
  unless gs.any Instruction.isCnot && gs.any (fun | .phaseGate .. => true | _ => false) do
    return gs
  let best := accept gs gs (candidate gs)
  return if mayShare gs then accept gs best (sharedCandidate gs) else best

theorem resynthesizeBlock_spec (gs : List (Instruction n)) :
    StraightLine.RefinesCost Instruction.program Instruction.isCnot (resynthesizeBlock gs) gs := by
  unfold resynthesizeBlock
  split
  · have hb := accept_spec (xs := gs) (proposal := candidate gs) (.refl _)
      (candidateWith_sound (fun _ => .refl _))
    dsimp only
    split
    · exact accept_spec hb sharedCandidate_sound
    · exact hb
  · exact .refl _

/-- Instructions admitted in a phase-polynomial block. -/
def inBlock : Instruction n → Bool
  | .cnot _ | .phaseGate .. => true
  | _ => false

/-- Resynthesize maximal CNOT–phase blocks between Hadamard or scalar instructions. -/
def resynthesizeBlocks (gs : List (Instruction n)) : List (Instruction n) :=
  StraightLine.mapRuns inBlock resynthesizeBlock gs

theorem resynthesizeBlocks_spec (gs : List (Instruction n)) :
    StraightLine.RefinesCost Instruction.program Instruction.isCnot (resynthesizeBlocks gs) gs :=
  StraightLine.mapRuns_rel inBlock resynthesizeBlock (.refl [])
    (fun h k => h.append k) resynthesizeBlock_spec gs

/-- An additive price respected on each mixed block is respected by the whole pass. -/
theorem weightedCost_resynthesizeBlocks_le (price : Instruction n → ℕ)
    (bound : ∀ gs, StraightLine.weightedCost price (resynthesizeBlock gs) ≤
      StraightLine.weightedCost price gs) (gs : List (Instruction n)) :
    StraightLine.weightedCost price (resynthesizeBlocks gs) ≤
      StraightLine.weightedCost price gs :=
  StraightLine.mapRuns_rel inBlock resynthesizeBlock (S := fun xs ys =>
    StraightLine.weightedCost price xs ≤ StraightLine.weightedCost price ys)
    le_rfl (StraightLine.weightedCost_append_le_append price) bound gs

end PhasePolynomial
end QuantumProgram.Parametric
