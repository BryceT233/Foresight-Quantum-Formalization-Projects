/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Basis
public import Mathlib.Data.List.FinRange

/-!
# State preparation by a common-control CNOT network

Wire zero holds the control. A target index in the tail denotes physical wire `i.succ`.
The operator identities retain relative phase and allow arbitrary spectator bits.
-/

@[expose] public section

open Qudit

namespace QuantumProgram.Shor

variable {n : ℕ}

/-- A CNOT from the head of the register to a wire in the tail. -/
def headCnot (t : Fin n) : CliffordT.Instruction (n + 1) :=
  ⟨.cnot, ⟨![0, t.succ], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm (Fin.succ_ne_zero t)]⟩⟩

/-- Computational basis with the control bit separated from the remaining wires. -/
noncomputable abbrev controlledBasis (b : Fin 2) (x : Fin n → Fin 2) :=
  registerBasis (ZBasis 2) (n + 1) (Fin.cons b x)

private theorem headCnot_basis (t : Fin n) (b : Fin 2) (x : Fin n → Fin 2) :
    (headCnot t).program.toOperator (controlledBasis b x) =
      controlledBasis b (Function.update x t (b + x t)) := by
  rw [headCnot, controlledBasis, CliffordT.cnot_basis]
  apply congrArg (registerBasis (ZBasis 2) (n + 1))
  change Function.update (Fin.cons b x : Fin (n + 1) → Fin 2) t.succ (b + x t) = _
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero t))]
  · by_cases h : j = t <;> simp [h, Function.update_of_ne]

/-- A distinct target is flipped precisely when the control is set. -/
theorem denote_headCnots_basis (ts : List (Fin n)) (hd : ts.Nodup) (b : Fin 2)
    (x : Fin n → Fin 2) :
    CliffordT.denote (ts.map headCnot) (controlledBasis b x) =
      controlledBasis b (fun i => if i ∈ ts then b + x i else x i) := by
  induction ts generalizing x with
  | nil => simp [CliffordT.denote_nil]
  | cons t ts ih =>
    obtain ⟨ht, hts⟩ := List.nodup_cons.mp hd
    simp only [List.map_cons, CliffordT.denote_cons, mul_apply_eq_comp, headCnot_basis, ih hts]
    apply congrArg (controlledBasis b)
    funext i
    by_cases h : i = t <;> simp [h, ht, Function.update_of_ne]

/-- Exact preparation on the promised input word, for any target order. -/
theorem prepare_basis (u v : Fin n → Fin 2) (ts : List (Fin n)) (hd : ts.Nodup)
    (hmask : ∀ i, i ∈ ts ↔ u i ≠ v i) (b : Fin 2) :
    CliffordT.denote (ts.map headCnot) (controlledBasis b u) =
      controlledBasis b (if b = 0 then u else v) := by
  rw [denote_headCnots_basis _ hd]
  apply congrArg (controlledBasis b)
  fin_cases b
  · simp
  · funext i
    change (if i ∈ ts then 1 + u i else u i) = v i
    simp only [hmask]
    generalize u i = a
    generalize v i = d
    fin_cases a <;> fin_cases d <;> decide

/-- Canonical CNOT targets taking the known word `u` to `v` in the active branch. -/
def preparationTargets (u v : Fin n → Fin 2) : List (Fin n) :=
  (List.finRange n).filter (fun i => u i != v i)

/-- The generated gate list maps both control branches to their specified words. -/
theorem preparationTargets_basis (u v : Fin n → Fin 2) (b : Fin 2) :
    CliffordT.denote ((preparationTargets u v).map headCnot) (controlledBasis b u) =
      controlledBasis b (if b = 0 then u else v) :=
  prepare_basis u v _ ((List.nodup_finRange n).filter _) (by simp) b

end QuantumProgram.Shor
