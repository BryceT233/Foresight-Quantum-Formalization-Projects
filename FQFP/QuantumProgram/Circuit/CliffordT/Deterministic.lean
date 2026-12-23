/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Frame

/-! # Classifying a Pauli measurement by scanning a paired frame

A pivot gives a fair measurement. Otherwise, eliminate the measured word by
the stabilizers whose paired destabilizers anticommute with it. The residual
phase determines the outcome. The second component counts the calls to
`Row.anti` and `Row.mul` actually executed by this scan.
-/

@[expose] public section

open Qudit

namespace QuantumProgram.CliffordT.Tableau

open Exact

variable {n : ℕ}

/-- The observable has spectrum contained in the two signs. -/
theorem Check.observable_square (a : Check n) : a.observable.val * a.observable.val = 1 :=
  a.square false

/-- The projective instrument, with true denoting the negative eigenvalue. -/
noncomputable def Check.instrument (a : Check n) :
    Instrument (qubitMemory n) (qubitMemory n) Bool :=
  a.observable.signInstrument a.observable_square

namespace Frame

/-- A random pivot or the remaining signed row after elimination. -/
inductive Scan (n : ℕ) where
  | pivot (wire : Fin n)
  | residual (word : Row n)

/-- Stop at the first anticommuting stabilizer. Eliminate on the return path
only if no pivot was found. -/
def scan (t : Frame n) (p : Row n) : List (Fin n) → Scan n × ℕ
  | [] => (.residual p, 0)
  | i :: is =>
    if p.anti t.zs[i.val] then (.pivot i, 1)
    else match t.scan p is with
      | (.pivot j, k) => (.pivot j, k + 1)
      | (.residual q, k) =>
        if q.anti t.xs[i.val] then (.residual (q.mul t.zs[i.val]), k + 3)
        else (.residual q, k + 2)

variable {t : Frame n} {ρ : Density (qubitMemory n)} {p : Row n}

/-- At most two commutation tests and one multiplication per visited pair. -/
theorem scan_cost (t : Frame n) (p : Row n) (l : List (Fin n)) :
    (t.scan p l).2 ≤ 3 * l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons i l ih =>
    rw [scan, List.length_cons]
    split
    · simp; lia
    · split <;> rename_i h <;> rw [h] at ih
      · simp only at ih ⊢; lia
      · split <;> simp only at ih ⊢ <;> lia

private theorem anti_pair {H : Qudit} {A B C : Operator H}
    (ha : A * C = -(C * A)) (hb : B * C = -(C * B)) : Commute (A * B) C := by
  change A * B * C = C * (A * B)
  rw [mul_assoc, hb, mul_neg, ← mul_assoc, ha, neg_mul, neg_neg, mul_assoc]

private theorem scan_spec (h : t.Represents ρ) (p : Row n) (l : List (Fin n)) :
    match (t.scan p l).1 with
    | .pivot i => p.anti t.zs[i.val] = true
    | .residual q =>
      q.operator * ρ.op = p.operator * ρ.op ∧
      (∀ j : Fin n, Commute p.operator t.zs[j.val].operator →
        Commute q.operator t.zs[j.val].operator) ∧
      ∀ j ∈ l, Commute p.operator t.zs[j.val].operator ∧
        Commute q.operator t.xs[j.val].operator := by
  induction l with
  | nil => simp [scan]
  | cons i l ih =>
    rw [scan]
    split_ifs with hi
    · exact hi
    · have hz := (p.anti_false_iff _).mp (Bool.eq_false_iff.mpr hi)
      generalize he : t.scan p l = sk at *
      obtain ⟨s, k⟩ := sk
      cases s with
      | pivot j => exact ih
      | residual q =>
        change _ ∧ _ ∧ ∀ j ∈ l, _ at ih
        dsimp only
        split_ifs with ha
        · refine ⟨by rw [Row.operator_mul, mul_assoc, h.fixed, ih.1], ?_, ?_⟩
          · intro j hj
            rw [Row.operator_mul]
            exact (ih.2.1 j hj).mul_left (h.zz i j)
          intro j hj
          rw [Row.operator_mul]
          by_cases hij : i = j
          · subst j
            have heq : q.operator * t.xs[i.val].operator =
                -(t.xs[i.val].operator * q.operator) := by
              rw [q.exchange, ha, ite_eq_left rfl]
            exact ⟨hz, anti_pair heq (by rw [h.zx, ite_eq_left rfl])⟩
          · obtain ⟨hzj, hxj⟩ := ih.2.2 j ((List.mem_cons.mp hj).resolve_left (Ne.symm hij))
            exact ⟨hzj, hxj.mul_left (by
              change _ * _ = _ * _
              rw [h.zx, ite_eq_right hij])⟩
        · refine ⟨ih.1, ih.2.1, ?_⟩
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact ⟨hz, (q.anti_false_iff _).mp (Bool.eq_false_iff.mpr ha)⟩
          · exact ih.2.2 j hj

/-- A pivot found by the scan anticommutes with the measured observable. -/
theorem Represents.pivot (h : t.Represents ρ) {i : Fin n}
    (he : (t.scan p (List.finRange n)).1 = .pivot i) : p.anti t.zs[i.val] = true := by
  have hs := scan_spec h p (List.finRange n)
  rw [he] at hs
  exact hs

/-- Without a pivot, the residual phase recovers the exact eigenvalue. -/
theorem Represents.residual (h : t.Represents ρ) (a : Check n) {q : Row n}
    (he : (t.scan (a.row false) (List.finRange n)).1 = .residual q) :
    a.observable.val * ρ.op = (if q.phase == 2 then -1 else 1 : ℂ) • ρ.op := by
  have hs := scan_spec h (a.row false) (List.finRange n)
  rw [he] at hs
  have ht := h.total q (fun j => hs.2.1 j (hs.2.2 j (List.mem_finRange j)).1)
    (fun j => (hs.2.2 j (List.mem_finRange j)).2)
  have heig : (a.row false).operator * ρ.op = powI q.phase • ρ.op := by
    rw [← hs.1, ht, smul_mul_assoc, one_mul]
  have hc : powI q.phase * powI q.phase = 1 := by
    have hu := congrArg (· * ρ.op) (a.square false)
    rw [mul_assoc, heig, mul_smul_comm, heig, smul_smul, one_mul] at hu
    exact (ρ.trace_smul_op _).symm.trans ((congrArg Operator.trace hu).trans ρ.trace_one)
  change (a.row false).operator * _ = _
  rw [heig]
  congr 1
  generalize q.phase = k at *
  fin_cases k <;> norm_num [powI, Complex.ext_iff, pow_succ] at *

end Frame

end QuantumProgram.CliffordT.Tableau
