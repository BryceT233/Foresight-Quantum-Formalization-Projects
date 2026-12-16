/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.Shor.Optimization.Residues

/-!
# Kernel reduction for long native circuits

Place the k lanes of wire i in bits [ki, k(i+1)) of a single natural number.
This keeps long chains of vector updates out of the kernel's reduction stack.
Unpacking recovers exactly the column semantics, including all scratch.
-/

@[expose] public section

namespace QuantumProgram.Shor.NativeGate.Packed

variable {n k : ℕ}

/-- Read the block of lanes belonging to one physical wire. -/
def readCol (k : ℕ) (u : ℕ) (i : Fin n) : BitVec k :=
  BitVec.ofNat k (u >>> (k * i.val))

/-- Toggle exactly the indicated lanes within one block. -/
def updateCol (u : ℕ) (i : Fin n) (d : BitVec k) := u ^^^ (d.toNat <<< (k * i.val))

/-- A controlled swap toggles the same difference mask in both blocks. -/
def step (k : ℕ) (u : ℕ) (g : NativeGate n) : ℕ :=
  match g with
  | .x t => updateCol u t (~~~(0 : BitVec k))
  | .cnot c t _ => updateCol u t (readCol k u c)
  | .cswap c l r _ _ _ =>
    let d := readCol k u c &&& (readCol k u l ^^^ readCol k u r)
    updateCol (updateCol u l d) r d

/-- Lane j starts in the basis word numbered j. -/
def start (n k : ℕ) := (List.finRange n).foldl
  (fun u i => updateCol u i (inputColumns n k)[i.val]) 0

/-- Packed evaluation of k consecutive inputs for kernel-checked comparisons. -/
def execute (gs : List (NativeGate n)) (k : ℕ) := gs.foldl (step k) (start n k)

theorem readCol_bit (u : ℕ) (i : Fin n) (j : Fin k) :
    (readCol k u i).getLsbD j.val = u.testBit (k * i.val + j.val) := by
  simp [readCol, BitVec.getLsbD, j.isLt, Nat.testBit_shiftRight, Nat.add_comm]

theorem read_update (u : ℕ) (i j : Fin n) (d : BitVec k) :
    readCol k (updateCol u i d) j =
      if i = j then readCol k u j ^^^ d else readCol k u j := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have h := readCol_bit (updateCol u i d) j (⟨t, ht⟩ : Fin k)
  have h' := readCol_bit u j (⟨t, ht⟩ : Fin k)
  rw [h]
  rcases lt_trichotomy i.val j.val with hl | he | hg
  · have hb := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hl)
    rw [Nat.mul_succ] at hb
    have hz : d.toNat.testBit (k * j.val + t - k * i.val) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le d.isLt (Nat.pow_le_pow_right (by decide) (by lia)))
    simp [Fin.ext_iff, hl.ne, h', updateCol, Nat.testBit_shiftLeft, hz]
  · have : i = j := Fin.ext he
    subst i
    rw [ite_eq_left rfl, BitVec.getLsbD_xor, h']
    simp [updateCol, Nat.testBit_shiftLeft, BitVec.getLsbD]
  · have hb := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hg)
    rw [Nat.mul_succ] at hb
    have hz : ¬ k * i.val ≤ k * j.val + t := by lia
    simp [Fin.ext_iff, hg.ne', h', updateCol, Nat.testBit_shiftLeft, hz]

/-- Project the packed state onto all physical wire columns. -/
def unpack (n k u : ℕ) : Vector (BitVec k) n := Vector.ofFn (readCol k u)

theorem unpack_update (u : ℕ) (i : Fin n) (d : BitVec k) :
    unpack n k (updateCol u i d) =
      (unpack n k u).set i.val ((unpack n k u)[i.val] ^^^ d) := by
  ext j hj
  simp [unpack, read_update, Vector.getElem_set, Fin.ext_iff]
  split
  · subst j
    rfl
  · rfl

theorem unpack_step (u : ℕ) (g : NativeGate n) :
    unpack n k (step k u g) = evalColumns g (unpack n k u) := by
  cases g with
  | x t => simp [step, evalColumns, unpack_update]
  | cnot c t _ =>
    rw [step, evalColumns, unpack_update]
    simp [unpack]
  | cswap c l r _ _ hl =>
    simp only [step, evalColumns, unpack_update, Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hl)]
    simp [unpack]

theorem read_fold (l : List (Fin n)) (hl : l.Nodup) (u : ℕ) (j : Fin n) :
    readCol k (l.foldl (fun v i => updateCol v i (inputColumns n k)[i.val]) u) j =
      if j ∈ l then readCol k u j ^^^ (inputColumns n k)[j.val] else readCol k u j := by
  induction l generalizing u with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldl_cons, ih hl.2, read_update]
    by_cases h : i = j
    · subst i
      simp [hl.1]
    · simp [h, Ne.symm h]

theorem unpack_start (n k : ℕ) : unpack n k (start n k) = inputColumns n k := by
  ext i hi
  simp only [unpack, Vector.getElem_ofFn, start, read_fold _ (List.nodup_finRange _)]
  simp [readCol]

theorem unpack_execute (gs : List (NativeGate n)) (k : ℕ) :
    unpack n k (execute gs k) = outputs gs k := by
  unfold execute outputs
  rw [← unpack_start]
  generalize start n k = u
  induction gs generalizing u with
  | nil => rfl
  | cons g gs ih => rw [List.foldl_cons, ih, unpack_step, List.foldl_cons]

/-- Equality of packed tables gives an exact column equality for the residue checker. -/
theorem outputs_eq {gs hs : List (NativeGate n)} (h : execute gs k = execute hs k) :
    outputs gs k = outputs hs k := by
  rw [← unpack_execute, ← unpack_execute, h]

end QuantumProgram.Shor.NativeGate.Packed
