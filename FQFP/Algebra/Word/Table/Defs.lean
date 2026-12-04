/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Word.CoeffTable
public import Mathlib.Algebra.Module.Rat

/-!
# Integer word tables and their scaled evaluation

The operations specialize general coefficient tables to integers. Scaled
evaluation divides each coefficient by a power of the scale.

## Main definitions

* `FQFP.WordTable.Table` stores ordered words and their integer coefficients.
* `FQFP.WordTable.eval` divides each coefficient by the scale raised to its word length.
* `FQFP.WordTable.collapse` collects equal words in order of first occurrence.
-/

@[expose] public section

namespace FQFP.WordTable

/-- A finite integer coefficient table on the alphabet `α`. -/
abbrev Table (α : Type*) := CoeffWordTable.Table ℤ α

variable {α 𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸]

/-- Evaluate each word in order, weighted by its coefficient divided by the scale
raised to its length. -/
noncomputable def eval (scale : ℚ) (letters : α → 𝔸) (t : Table α) : 𝔸 :=
  (t.map fun p => ((p.2 : ℚ) / scale ^ p.1.length) • (p.1.map letters).prod).sum

/-- The identity table of the empty word. -/
def unit : Table α := CoeffWordTable.unit

/-- **Row-wise product of two tables**: cartesian product of the rows, word concatenation,
integer coefficient product. -/
def mul (s t : Table α) : Table α :=
  CoeffWordTable.mul s t

/-- Multiply every coefficient by an integer. -/
def smul (c : ℤ) (t : Table α) : Table α := CoeffWordTable.smul c t

/-- The `n`-fold product of a table with itself. -/
def pow (t : Table α) : ℕ → Table α
  | 0 => unit
  | n + 1 => mul (pow t n) t

/-- Insert a row, adding its coefficient to the first occurrence of the same word. -/
def addRow [DecidableEq α] (p : List α × ℤ) (t : Table α) : Table α :=
  CoeffWordTable.addRow p t

/-- Merge every row of a table into an accumulator, one row at a time. -/
def collapseAux [DecidableEq α] (t acc : Table α) : Table α :=
  CoeffWordTable.collapseAux t acc

/-- Collect the coefficients of equal words, retaining the order of first occurrence.

Zero coefficients are retained. Computation uses the supplied decidable equality on the
alphabet and integer addition; no comparison of rational coefficients is needed. -/
def collapse [DecidableEq α] (t : Table α) : Table α := CoeffWordTable.collapse t

end FQFP.WordTable
