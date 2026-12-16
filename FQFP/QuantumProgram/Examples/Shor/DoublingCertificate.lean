/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.Shor.ControlledModMul
public import FQFP.QuantumProgram.Examples.Shor.CycleSlice
public import FQFP.QuantumProgram.Examples.Shor.ModularDoubling
public import FQFP.QuantumProgram.Examples.Shor.NativeGate

/-!
# Gate-level certificates for controlled modular doubling

The checker compares the complete physical output word on both control branches for every
residue. Wire zero holds the control, the next wires hold the little-endian residue, and
all higher wires are initially zero. Equality of full words checks scratch cleanup as well.
-/

@[expose] public section

namespace QuantumProgram.Shor

namespace NativeGate

/-- Gate and ordered physical operands in the source IR. -/
def raw {n : ℕ} : NativeGate n → RawGate
  | .x t => ⟨"X", [t.val]⟩
  | .cnot c t _ => ⟨"CNOT", [c.val, t.val]⟩
  | .cswap c l r _ _ _ => ⟨"CSWAP", [c.val, l.val, r.val]⟩

/-- Decode one instruction, checking arity, physical bounds and disjoint operands. -/
def decode (n : ℕ) : RawGate → Option (NativeGate n)
  | ⟨"X", [t]⟩ => if h : t < n then some (.x ⟨t, h⟩) else none
  | ⟨"CNOT", [c, t]⟩ =>
    if h : c < n ∧ t < n ∧ c ≠ t then
      some (.cnot ⟨c, h.1⟩ ⟨t, h.2.1⟩ (Fin.ne_of_val_ne h.2.2))
    else none
  | ⟨"CSWAP", [c, l, r]⟩ =>
    if h : c < n ∧ l < n ∧ r < n ∧ c ≠ l ∧ c ≠ r ∧ l ≠ r then
      some (.cswap ⟨c, h.1⟩ ⟨l, h.2.1⟩ ⟨r, h.2.2.1⟩
        (Fin.ne_of_val_ne h.2.2.2.1) (Fin.ne_of_val_ne h.2.2.2.2.1)
        (Fin.ne_of_val_ne h.2.2.2.2.2))
    else none
  | _ => none

/-- Decode a compact gate list whose operand counts determine the native opcodes. -/
def decodeOperands (n : ℕ) (row : List (List Nat)) : Option (List (NativeGate n)) :=
  row.mapM fun qs =>
    let op := match qs.length with | 1 => "X" | 2 => "CNOT" | _ => "CSWAP"
    decode n ⟨op, qs⟩

theorem raw_of_decode {n : ℕ} {a : RawGate} {g : NativeGate n} (h : decode n a = some g) :
    g.raw = a := by
  unfold decode at h
  split at h <;> first | contradiction | split at h <;> cases h; rfl

theorem raw_of_decodeList {n : ℕ} {gs : List (NativeGate n)} {src : List RawGate}
    (h : src.mapM (decode n) = some gs) : gs.map raw = src := by
  induction src generalizing gs with
  | nil =>
    have he : [] = gs := Option.some.inj h
    simp [← he]
  | cons a src ih =>
    cases hg : decode n a <;> cases ht : src.mapM (decode n) <;>
      simp [List.mapM_cons, hg, ht] at h
    subst gs
    simp [raw_of_decode hg, ih ht]

end NativeGate

/-- Check every legal input, comparing output as an untruncated natural number. -/
def checksDouble {n : ℕ} (gs : List (NativeGate n)) (N : ℕ) : Bool :=
  (List.range N).all fun x => [false, true].all fun b =>
    let y := (controlledDouble N x b).1
    (NativeGate.run gs (residueWord n b x)).toNat == 2 * y + b.toNat

/-- The basis-word checker establishes the promised-input contract at any width. -/
theorem checksDouble_mapsWords {n N : ℕ} {gs : List (NativeGate n)} (h : checksDouble gs N)
    (hN : Odd N) (b : Bool) :
    NativeGate.MapsWords gs (fun x : Fin N => residueWord n b x.val)
      (fun x => residueWord n b (if b then 2 * x.val % N else x.val)) := by
  intro x
  have hx := List.all_eq_true.mp h x.val (List.mem_range.mpr x.isLt)
  have hb : b ∈ [false, true] := by cases b <;> simp
  have hout := beq_iff_eq.mp (List.all_eq_true.mp hx b hb)
  rw [controlledDouble_eq hN x.isLt] at hout
  simpa only [residueWord, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    congrArg (BitVec.ofNat n) hout

namespace CycleSlice

/-- On a validated layout, packing the control and a legal residue never truncates either. -/
theorem residueWord_toNat {r : CycleSlice} (h : r.validCycle) (b : Bool) (x : Fin r.N) :
    (residueWord r.numQubits b x.val).toNat = 2 * x.val + b.toNat := by
  obtain ⟨hN, _, _, _, hw, hq, _⟩ := of_decide_eq_true h
  have hfit : r.N < 2 ^ r.workWidth := by
    rw [hw]
    exact ((Nat.log2_eq_iff (by lia : r.N ≠ 0)).mp rfl).2
  have hcap : 2 ^ (r.workWidth + 1) ≤ 2 ^ r.numQubits := Nat.pow_le_pow_right (by decide) hq
  rw [pow_succ] at hcap
  exact residueWord_toNat_of_le (by lia) b x

/-- Check the layout and independently recompute the expected multiplier. -/
def isDoublingCycle (r : CycleSlice) : Bool :=
  r.validCycle && r.cycle.roundIndex != 0 && r.N % 2 == 1 &&
    roundMultiplier r.N r.a r.cycle.powerExponent == 2

/-- Recognize a noninitial modular-doubling cycle for the supplied base and round schedule. -/
def checkDoubling (r : CycleSlice) : Option (List (NativeGate r.numQubits)) := do
  guard r.isDoublingCycle
  let gs ← r.cycle.gates.mapM (NativeGate.decode r.numQubits)
  if checksDouble gs r.N then some gs else none

private theorem doubling_spec {r : CycleSlice} {gs : List (NativeGate r.numQubits)}
    (h : r.checkDoubling = some gs) :
    (r.validCycle = true ∧ r.cycle.roundIndex ≠ 0 ∧ Odd r.N ∧
      r.a ^ (2 ^ r.cycle.powerExponent) % r.N = 2) ∧
      r.cycle.gates.mapM (NativeGate.decode r.numQubits) = some gs ∧ checksDouble gs r.N := by
  cases hv : r.isDoublingCycle with
  | false => simp [checkDoubling, hv, guard] at h
  | true =>
    have hh := hv
    simp only [isDoublingCycle, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
      roundMultiplier_eq] at hh
    cases ht : r.cycle.gates.mapM (NativeGate.decode r.numQubits) with
    | none => simp [checkDoubling, hv, ht, guard] at h
    | some xs =>
      obtain ⟨hc, rfl⟩ : checksDouble xs r.N ∧ xs = gs := by
        simpa [checkDoubling, hv, ht, guard] using h
      exact ⟨⟨hh.1.1.1, hh.1.1.2, Nat.odd_iff.mpr hh.1.2, hh.2⟩, rfl, hc⟩

/-- Header evidence identifies the accepted cycle as a scheduled modular doubling. -/
theorem checkDoubling_schedule {r : CycleSlice} {gs : List (NativeGate r.numQubits)}
    (h : r.checkDoubling = some gs) :
    r.validCycle = true ∧ r.cycle.roundIndex ≠ 0 ∧ Odd r.N ∧
      r.a ^ (2 ^ r.cycle.powerExponent) % r.N = 2 := (doubling_spec h).1

/-- Every checked physical opcode and operand occurs in the decoded circuit in order. -/
theorem checkDoubling_gates {r : CycleSlice} {gs : List (NativeGate r.numQubits)}
    (h : r.checkDoubling = some gs) : gs.map NativeGate.raw = r.cycle.gates :=
  NativeGate.raw_of_decodeList (doubling_spec h).2.1

/-- Phase-exact controlled doubling, with the control preserved and all scratch returned to
zero. Linearity extends this identity to coherent combinations of both branches and all residues. -/
theorem checkDoubling_basis {r : CycleSlice} {gs : List (NativeGate r.numQubits)}
    (h : r.checkDoubling = some gs) (b : Bool) (x : Fin r.N) :
    NativeGate.unitary gs (NativeGate.wordBasis (residueWord r.numQubits b x.val)) =
      NativeGate.wordBasis (residueWord r.numQubits b (if b then 2 * x.val % r.N else x.val)) := by
  rw [NativeGate.unitary_basis, checksDouble_mapsWords (doubling_spec h).2.2
    (doubling_spec h).1.2.2.1 b x]

/-- Arbitrary complex amplitudes on the legal control/residue subspace retain their phases. -/
theorem checkDoubling_superposition {r : CycleSlice} {gs : List (NativeGate r.numQubits)}
    (h : r.checkDoubling = some gs) (amp : Bool × Fin r.N → ℂ) :
    NativeGate.unitary gs (∑ i, amp i • NativeGate.wordBasis (residueWord r.numQubits i.1 i.2)) =
      ∑ i, amp i • NativeGate.wordBasis
        (residueWord r.numQubits i.1 (if i.1 then 2 * i.2.val % r.N else i.2.val)) := by
  simp only [map_sum, map_smul, checkDoubling_basis h]

end CycleSlice
end QuantumProgram.Shor
