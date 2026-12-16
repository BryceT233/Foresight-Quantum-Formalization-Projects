/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.Shor.Optimization.Routing
public import FQFP.QuantumProgram.Examples.Shor.ParallelEvaluation

/-!
# Comparing native oracle circuits on all legal input words

Lane `2*x + b` represents control `b`, residue `x` and clean scratch. Generate the
striped input columns by doubling their period blocks. This avoids constructing a list
of thousands of basis words. Equality checks include every physical output bit.
-/

@[expose] public section

namespace QuantumProgram.Shor.NativeGate

variable {n : ℕ}

/-- Bit `i` of consecutive integers below `2^d`, packed least significant lane first. -/
def stripe (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 =>
    let k := 2 ^ d
    if i = d then (2 ^ k - 1) <<< k
    else
      let p := stripe i d
      p % 2 ^ k ||| (p <<< k)

theorem stripe_testBit (i d j : ℕ) (hj : j < 2 ^ d) :
    (stripe i d).testBit j = j.testBit i := by
  induction d generalizing j with
  | zero =>
    have : j = 0 := by lia
    simp [this, stripe]
  | succ d ih =>
    rw [pow_succ] at hj
    rw [stripe]
    by_cases h : j < 2 ^ d
    · by_cases hi : i = d
      · subst i
        simp [Nat.testBit_shiftLeft, Nat.testBit_lt_two_pow h, Nat.not_le_of_lt h]
      · simp [hi, h, ih j h, Nat.not_le_of_lt h]
    · have hle : j ≥ 2 ^ d := by lia
      have hsub : j - 2 ^ d < 2 ^ d := by lia
      have hsum : 2 ^ d + (j - 2 ^ d) = j := by lia
      rcases lt_trichotomy i d with hi | rfl | hi
      · have ht := Nat.testBit_two_pow_add_gt hi (j - 2 ^ d)
        rw [hsum] at ht
        simp [hi.ne, hle, h, ih _ hsub, ht]
      · have ht := Nat.testBit_two_pow_add_eq (j - 2 ^ i) i
        rw [hsum, Nat.testBit_lt_two_pow hsub] at ht
        simp [hle, hsub, ht]
      · have hj' : j < 2 ^ i :=
          lt_of_lt_of_le (by rw [pow_succ]; exact hj : j < 2 ^ (d + 1))
            (Nat.pow_le_pow_right (by decide) hi)
        simp [hi.ne', hle, h, ih _ hsub, Nat.testBit_lt_two_pow hj',
          Nat.testBit_lt_two_pow (by lia : j - 2 ^ d < 2 ^ i)]

/-- A truth table whose lane j starts in the physical word j. -/
def inputColumns (n k : ℕ) : Vector (BitVec k) n :=
  Vector.ofFn fun i => BitVec.ofNat k (stripe i.val (k.log2 + 1))

theorem inputColumns_matchesLane {k : ℕ} (j : Fin k) :
    MatchesLane (inputColumns n k) j (BitVec.ofNat n j.val) := by
  intro i
  have hj : j.val < 2 ^ (k.log2 + 1) :=
    j.isLt.trans ((Nat.log2_eq_iff (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))).mp rfl).2
  simp [inputColumns, wireBit, BitVec.getLsbD, j.isLt, i.isLt, stripe_testBit _ _ _ hj]

/-- Execute all k inputs together. -/
def outputs (gs : List (NativeGate n)) (k : ℕ) : Vector (BitVec k) n :=
  gs.foldl (fun v g => evalColumns g v) (inputColumns n k)

/-- Both controls, all legal residues, and all auxiliary wires are compared. -/
theorem run_eq_of_outputs {gs hs : List (NativeGate n)} {N : ℕ}
    (h : outputs gs (2 * N) = outputs hs (2 * N)) (b : Bool) (x : Fin N) :
    run gs (residueWord n b x) = run hs (residueWord n b x) := by
  let j : Fin (2 * N) := ⟨2 * x.val + b.toNat, by
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> lia⟩
  have hg := (inputColumns_matchesLane (n := n) j).run gs
  have hh := (inputColumns_matchesLane (n := n) j).run hs
  unfold outputs at h
  rw [h] at hg
  apply BitVec.eq_of_getLsbD_eq
  exact fun i hi => (hg ⟨i, hi⟩).symm.trans (hh ⟨i, hi⟩)

/-- A replacement preserves coherent control and arbitrary superpositions, including phases. -/
theorem unitary_eq_of_outputs {gs hs : List (NativeGate n)} {N : ℕ}
    (h : outputs gs (2 * N) = outputs hs (2 * N)) (amp : Bool × Fin N → ℂ) :
    unitary gs (∑ i, amp i • wordBasis (residueWord n i.1 i.2)) =
    unitary hs (∑ i, amp i • wordBasis (residueWord n i.1 i.2)) := by
  simp only [map_sum, map_smul, unitary_basis, run_eq_of_outputs h]

/-- Accept a whole-oracle rewrite only after an exact check on both branches of every residue. -/
def checkReplacement (N : ℕ) (candidate : List (NativeGate n) → List (NativeGate n)) :
    Pass (List (NativeGate n)) (fun ys xs => ∀ (b : Bool) (x : Fin N),
      run ys (residueWord n b x) = run xs (residueWord n b x)) where
  run gs :=
    let hs := candidate gs
    if outputs hs (2 * N) = outputs gs (2 * N) then hs else gs
  sound gs := by
    dsimp only
    split
    · exact run_eq_of_outputs (by assumption)
    · exact fun _ _ => rfl

end QuantumProgram.Shor.NativeGate
