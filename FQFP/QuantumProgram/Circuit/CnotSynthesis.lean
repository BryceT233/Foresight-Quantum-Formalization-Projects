/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Parametric.MultiControl
public import FQFP.QuantumProgram.Circuit.StraightLine.Rewrite

/-!
# Exact resynthesis of CNOT blocks

Each row of the binary matrix records the input bits contributing to one output bit.
Gauss–Jordan elimination uses row additions alone. Reading those operations backwards
gives a candidate circuit. We accept it only if the residual matrix is the identity
and the circuit is strictly shorter. The elimination invariant saves replaying the candidate.
-/

@[expose] public section

namespace QuantumProgram.CnotSynthesis

open Qudit

variable {n : ℕ}

/-- Ordered, distinct control and target wires. -/
abbrev Edge (n : ℕ) := Fin 2 ↪ Fin n
/-- Binary matrix stored as packed output rows. -/
abbrev Rows (n : ℕ) := Vector (BitVec n) n

/-- Rows of the identity transformation. -/
def identityRows (n : ℕ) : Rows n := Vector.ofFn fun i => BitVec.twoPow n i

/-- Left-multiply a binary matrix by the elementary matrix of a CNOT. -/
def addRow (rows : Rows n) (r : Edge n) : Rows n :=
  rows.set (r 1) (rows[(r 0).val] ^^^ rows[(r 1).val])

/-- A CNOT undoes itself, even when the starting rows do not form a basis. -/
theorem addRow_addRow (rows : Rows n) (r : Edge n) : addRow (addRow rows r) r = rows := by
  have h : r 1 ≠ r 0 := r.injective.ne (by decide)
  simp only [addRow, Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne h), Vector.getElem_set_self,
    ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, Vector.set_set, Vector.set_getElem_self]

/-- Reversing the row operations restores any starting matrix. -/
theorem foldl_addRow_reverse (gs : List (Edge n)) (rows : Rows n) :
    gs.reverse.foldl addRow (gs.foldl addRow rows) = rows := by
  induction gs generalizing rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, ih, List.foldl_nil,
      addRow_addRow]

/-- Compute the binary transformation of a CNOT run in execution order. -/
def matrix (gs : List (Edge n)) := gs.foldl addRow (identityRows n)

/-- Value of a packed parity mask on a computational basis input. -/
def parity (row : BitVec n) (x : Fin n → Fin 2) : Fin 2 :=
  ∑ j : Fin n, if row[j.val] then x j else 0

private theorem parity_xor (a b : BitVec n) (x : Fin n → Fin 2) :
    parity (a ^^^ b) x = parity a x + parity b x := by
  unfold parity
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [BitVec.getElem_xor]
  generalize x j = v
  cases a[j.val] <;> cases b[j.val] <;> fin_cases v <;> decide

/-- Evaluate every output row on the supplied input bits. -/
def applyRows (rows : Rows n) (x : Fin n → Fin 2) (i : Fin n) :=
  parity rows[i.val] x

theorem applyRows_add (rows : Rows n) (x : Fin n → Fin 2) (r : Edge n) :
    applyRows (addRow rows r) x = Function.update (applyRows rows x) (r 1)
      (applyRows rows x (r 0) + applyRows rows x (r 1)) := by
  funext i
  by_cases h : i = r 1
  · subst i
    simp [applyRows, addRow, parity_xor]
  · simp [applyRows, addRow, Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne (Ne.symm h)),
      Function.update_of_ne h]

theorem applyRows_identity (x : Fin n → Fin 2) : applyRows (identityRows n) x = x := by
  funext i
  simp [applyRows, identityRows, parity, BitVec.getElem_twoPow, Fin.val_inj]

theorem denote_foldl (gs : List (Edge n)) (rows : Rows n) (x : Fin n → Fin 2) :
    Parametric.denote (gs.map .cnot) (registerBasis (ZBasis 2) n (applyRows rows x)) =
      registerBasis (ZBasis 2) n (applyRows (gs.foldl addRow rows) x) := by
  induction gs generalizing rows with
  | nil => simp [StraightLine.denote_nil]
  | cons r rs ih =>
    simp only [List.map_cons, StraightLine.denote_cons, mul_apply_eq_comp,
      Parametric.cnot_apply_registerBasis, ← applyRows_add, List.foldl_cons, ih]

/-- A CNOT block acts on basis words by its binary matrix. -/
theorem denote_apply_registerBasis (gs : List (Edge n)) (x : Fin n → Fin 2) :
    Parametric.denote (gs.map .cnot) (registerBasis (ZBasis 2) n x) =
      registerBasis (ZBasis 2) n (applyRows (matrix gs) x) := by
  simpa only [applyRows_identity, matrix] using denote_foldl gs (identityRows n) x

private theorem denote_of_matrix_eq {xs ys : List (Edge n)} (h : matrix xs = matrix ys) :
    Parametric.denote (xs.map .cnot) = Parametric.denote (ys.map .cnot) := by
  apply (registerBasis (ZBasis 2) n).toBasis.ext
  intro x
  change Parametric.denote _ (registerBasis (ZBasis 2) n x) =
    Parametric.denote _ (registerBasis (ZBasis 2) n x)
  rw [denote_apply_registerBasis, denote_apply_registerBasis, h]

/-- Current matrix and reversed sequence of row operations. -/
structure Elimination (n : ℕ) where
  /-- Matrix after the recorded eliminations. -/
  rows : Rows n
  /-- Row operations in reverse order. -/
  circuit : List (Edge n) := []

/-- Add a control row into a distinct target, recording the inverse operation. -/
def Elimination.add (s : Elimination n) (c t : Fin n) : Elimination n :=
  if h : c ≠ t then
    let r := Parametric.cnotWires c t h
    ⟨addRow s.rows r, r :: s.circuit⟩
  else s

/-- Pivot on each remaining column and clear it in every other active row. -/
def eliminate (wires : List (Fin n)) : List (Fin n) → Elimination n → Elimination n
  | [], s => s
  | p :: rest, s =>
    let pivot := if s.rows[p.val][p.val] then s else
      match rest.find? (fun i => s.rows[i.val][p.val]) with
      | some i => s.add i p
      | none => s
    let next := wires.foldl (fun (acc : Elimination n) i =>
      if i ≠ p ∧ acc.rows[i.val][p.val] then acc.add p i else acc) pivot
    eliminate wires rest next

/-- Replay the recorded operations to recover the matrix before elimination. -/
def Elimination.restore (s : Elimination n) : Rows n := s.circuit.foldl addRow s.rows

private theorem Elimination.restore_add (s : Elimination n) (c t : Fin n) :
    (s.add c t).restore = s.restore := by
  unfold Elimination.add
  split
  · simp only [restore, List.foldl_cons, addRow_addRow]
  · rfl

/-- Both pivot repairs and column clearing preserve the original matrix. -/
theorem restore_eliminate (wires pivots : List (Fin n)) (s : Elimination n) :
    (eliminate wires pivots s).restore = s.restore := by
  induction pivots generalizing s with
  | nil => rfl
  | cons p rest ih =>
    rw [eliminate, ih]
    refine List.foldlRecOn (motive := fun t : Elimination n => t.restore = s.restore) _ _ ?_ ?_
    · split
      · rfl
      · split
        · exact Elimination.restore_add _ _ _
        · rfl
    · intro acc h i _
      split
      · exact (Elimination.restore_add _ _ _).trans h
      · exact h

/-- Testing the residual rows for identity is equivalent to replaying the entire candidate. -/
theorem Elimination.rows_eq_identity_iff (s : Elimination n) :
    s.rows = identityRows n ↔ matrix s.circuit = s.restore := by
  constructor
  · intro h
    rw [restore, h, matrix]
  · intro h
    simpa only [matrix, restore, foldl_addRow_reverse] using
      congrArg (fun m => s.circuit.reverse.foldl addRow m) h.symm

/-- Resynthesize a CNOT run of at least three gates. Pair rules own the shorter runs. -/
def resynthesize (gs : List (Fin 2 ↪ Fin n)) : List (Fin 2 ↪ Fin n) :=
  match gs with
  | _ :: _ :: _ :: _ =>
    let wires := (gs.flatMap fun r => [r 0, r 1]).eraseDups
    let result := eliminate wires wires ⟨matrix gs, []⟩
    if result.circuit.length < gs.length ∧ result.rows = identityRows n then result.circuit else gs
  | _ => gs

/-- The selected circuit has the same binary matrix and is unchanged unless strictly shorter. -/
theorem resynthesize_matrix_spec (gs : List (Edge n)) :
    matrix (resynthesize gs) = matrix gs ∧
      (resynthesize gs = gs ∨ (resynthesize gs).length < gs.length) := by
  unfold resynthesize
  split
  · dsimp only
    split
    · rename_i h
      exact ⟨((Elimination.rows_eq_identity_iff _).mp h.2).trans (restore_eliminate _ _ _),
        .inr h.1⟩
    · exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inl rfl⟩

/-- The selected implementation preserves the exact register operator and the CNOT count bound. -/
theorem resynthesize_spec (gs : List (Edge n)) :
    Parametric.denote ((resynthesize gs).map .cnot) = Parametric.denote (gs.map .cnot) ∧
      (resynthesize gs).length ≤ gs.length := by
  obtain ⟨hm, hl⟩ := resynthesize_matrix_spec gs
  exact ⟨denote_of_matrix_eq hm, hl.elim (fun h => (congrArg List.length h).le) Nat.le_of_lt⟩

-- A swap requires a pivot repair. Keep tied implementations and shorten redundant ones.
example :
    let a := Parametric.cnotWires (0 : Fin 2) 1 (by decide)
    let b := Parametric.cnotWires (1 : Fin 2) 0 (by decide)
    resynthesize [a, b, a] = [a, b, a] ∧ (resynthesize [a, b, a, b, b]).length = 3 :=
  ⟨rfl, rfl⟩

variable {Gate : Type*}

/-- Resynthesize maximal CNOT runs. Both accumulators are in reverse execution order. -/
def mapBlocks (read : Gate → Option (Fin 2 ↪ Fin n)) (emit : (Fin 2 ↪ Fin n) → Gate)
    (gs : List Gate) : List Gate := go [] [] gs
where
  /-- Accumulate the closed prefix and the pending CNOTs, flushing at each boundary. -/
  go (closed : List Gate) (pending : List (Fin 2 ↪ Fin n)) : List Gate → List Gate
    | [] => closed.reverseAux ((resynthesize pending.reverse).map emit)
    | g :: gs =>
      match read g with
      | some r => go closed (r :: pending) gs
      | none => go (g :: ((resynthesize pending.reverse).map emit).reverseAux closed) [] gs

private theorem mapBlocks_rel (read : Gate → Option (Edge n)) (emit : Edge n → Gate)
    (decode : ∀ g r, read g = some r → emit r = g) {R : List Gate → List Gate → Prop}
    (refl : ∀ gs, R gs gs)
    (block : ∀ rs, R ((resynthesize rs).map emit) (rs.map emit))
    (append : ∀ {xs ys us vs}, R xs ys → R us vs → R (xs ++ us) (ys ++ vs)) (gs : List Gate) :
    R (mapBlocks read emit gs) gs := by
  suffices go : ∀ closed orig pending, R closed.reverse orig →
      R (mapBlocks.go read emit closed pending gs) (orig ++ pending.reverse.map emit ++ gs) by
    exact go [] [] [] (refl [])
  induction gs with
  | nil =>
    intro closed orig pending h
    simpa [mapBlocks.go, List.reverseAux_eq] using append h (block pending.reverse)
  | cons g gs ih =>
    intro closed orig pending h
    cases hit : read g with
    | some r =>
      simpa [mapBlocks.go, hit, decode g r hit, List.append_assoc] using
        ih closed orig (r :: pending) h
    | none =>
      have step := append (append h (block pending.reverse)) (refl [g])
      simpa [mapBlocks.go, hit, List.reverseAux_eq, List.append_assoc] using
        ih (g :: ((resynthesize pending.reverse).map emit).reverseAux closed)
          (orig ++ pending.reverse.map emit ++ [g]) [] (by
            simpa [List.reverseAux_eq, List.append_assoc] using step)

/-- Block synthesis preserves the operator and count bound for a uniform selection on CNOTs. -/
theorem mapBlocks_spec (read : Gate → Option (Fin 2 ↪ Fin n)) (emit : (Fin 2 ↪ Fin n) → Gate)
    (decode : ∀ g r, read g = some r → emit r = g) (act : Gate → UnitaryProgram (qubitMemory n))
    (hact : ∀ r, (act (emit r)).toOperator = (Parametric.Instruction.cnot r).program.toOperator)
    (counted : Gate → Bool) (b : Bool) (hc : ∀ r, counted (emit r) = b) (gs : List Gate) :
    StraightLine.RefinesCost act counted (mapBlocks read emit gs) gs := by
  apply mapBlocks_rel read emit decode (R := StraightLine.RefinesCost act counted) .refl _
    (fun h k => h.append k) gs
  intro rs
  obtain ⟨he, hl⟩ := resynthesize_spec rs
  have denote (es : List (Edge n)) :
      StraightLine.denote act (es.map emit) = Parametric.denote (es.map .cnot) := by
    simpa only [Parametric.denote, StraightLine.denote, StraightLine.program, List.map_map,
      MonoidHom.id_apply] using
      StraightLine.denote_map (Parametric.Instruction.program ∘ Parametric.Instruction.cnot)
        act emit (MonoidHom.id _) hact es
  refine ⟨(denote _).trans (he.trans (denote _).symm), by simpa using hl, ?_⟩
  cases b with
  | false => simp [List.countP_map, Function.comp_def, hc]
  | true => simpa [List.countP_map, Function.comp_def, hc] using hl

/-- A common CNOT price discharges the block cost hypothesis at any placement. -/
theorem weightedCost_resynthesize_le (emit : (Fin 2 ↪ Fin n) → Gate) (price : Gate → ℕ)
    (k : ℕ) (uniform : ∀ r, price (emit r) = k) (gs : List (Fin 2 ↪ Fin n)) :
    StraightLine.weightedCost price ((resynthesize gs).map emit) ≤
      StraightLine.weightedCost price (gs.map emit) := by
  simpa only [StraightLine.weightedCost, List.map_map, Function.comp_def, uniform,
    List.map_const', List.sum_replicate_nat] using Nat.mul_le_mul_right k (resynthesize_spec gs).2

/-- The block pass respects any pricing that pays for each resynthesized run. -/
theorem weightedCost_mapBlocks_le (read : Gate → Option (Fin 2 ↪ Fin n))
    (emit : (Fin 2 ↪ Fin n) → Gate) (decode : ∀ g r, read g = some r → emit r = g)
    (price : Gate → ℕ) (bound : ∀ rs, StraightLine.weightedCost price ((resynthesize rs).map emit) ≤
      StraightLine.weightedCost price (rs.map emit)) (gs : List Gate) :
    StraightLine.weightedCost price (mapBlocks read emit gs) ≤ StraightLine.weightedCost price gs :=
  mapBlocks_rel read emit decode (R := fun xs ys =>
    StraightLine.weightedCost price xs ≤ StraightLine.weightedCost price ys)
    (fun _ => le_rfl) bound (StraightLine.weightedCost_append_le_append price) gs

end QuantumProgram.CnotSynthesis
