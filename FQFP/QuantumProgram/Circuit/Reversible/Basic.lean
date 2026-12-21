/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Embedding.Basic

/-!
# Execution of reversible gates on words of bits

A step consumes a word and returns the next word. The same list convention is used
for the quantum instructions implementing each step.
-/

@[expose] public section

namespace QuantumProgram.Reversible

variable {n : ℕ} {α : Type*}

/-- Execute the Boolean actions in list order. -/
def run (step : α → (Fin n → Fin 2) → Fin n → Fin 2) (gs : List α)
    (x : Fin n → Fin 2) : Fin n → Fin 2 :=
  gs.foldl (fun y g => step g y) x

theorem run_nil (step : α → (Fin n → Fin 2) → Fin n → Fin 2)
    (x : Fin n → Fin 2) : run step [] x = x := rfl

theorem run_cons (step : α → (Fin n → Fin 2) → Fin n → Fin 2)
    (g : α) (gs : List α) (x : Fin n → Fin 2) :
    run step (g :: gs) x = run step gs (step g x) := rfl

theorem run_append (step : α → (Fin n → Fin 2) → Fin n → Fin 2)
    (xs ys : List α) (x : Fin n → Fin 2) :
    run step (xs ++ ys) x = run step ys (run step xs x) :=
  List.foldl_append

/-- Boolean action of a Toffoli with the target last. -/
def toffoli (r : Fin 3 ↪ Fin n) (x : Fin n → Fin 2) : Fin n → Fin 2 :=
  Function.update x (r 2) (x (r 0) * x (r 1) + x (r 2))

end QuantumProgram.Reversible
