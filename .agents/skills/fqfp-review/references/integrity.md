# Blocking criteria

Reserve `block` for confirmed defects in the four categories below. Use `request_changes`
for lesser defects that can be fixed locally. Report gaps in evidence separately.

## 1. Correctness

Restate the intended claim in plain language. Check Lean's quantifier order, implicit
arguments, typeclasses, unfolded definitions, implication direction, and both sides of
equalities. Look for conclusions hidden in structure fields or hypotheses, definitions
that collapse to truth, and premises that exclude all meaningful cases. Test relevant
boundaries such as zero weights, empty index types, singular operators, noncommuting
inputs, and inputs entangled with a reference system. A simple lemma can be entirely valid.

- Where an `audit/` entry exists, trace it to the library theorem and the original source.
  Check assumptions, normalization, units, and error norms. Two statements written in the
  same change can share the same mistake.
- In `FQFP/CQM/Qudit/Error/Alberti.lean`, `fidelity_sq_eq_sInf` uses squared fidelity.
  The example in `exists_sInf_lt_fidelity` distinguishes the two conventions. Use
  `audit/Alberti.lean` to verify the counterexample to the printed claim and the proof
  of the corrected claim separately.
- Block a confirmed substitution of a different claim, vacuous result, placeholder proof,
  or dependency on an extra axiom. Check dependencies with `#print axioms`. FQFP allows
  `propext`, `Classical.choice`, and `Quot.sound`. Judge an explicitly partial result
  with a documented gap according to its stated scope.

## 2. Reuse

Search from the repository root by operation, type, alternate terminology, and key proof
steps. For example, start a search for the rank characterization of pure states with

```sh
rg -n -g '*.lean' 'isPure_iff|rank_eq_one|finrank_range' FQFP .lake/packages/mathlib/Mathlib .lake/packages/TauCeti/TauCeti
```

Read full types at each match. Verify the revision, visibility, import direction, and
calling convention. Consider symmetric and dual statements, existing combinators, and
normalized goals. Exclude the new declaration itself. State any limits on the search
when a dependency is unavailable.

- Block only if a verified public declaration can directly replace the new one and the
  new declaration serves no distinct API purpose. Give the full name, location, and
  replacement call. For a characterization lemma, show how callers can achieve the goal
  without unfolding the implementation.
- When a lemma covers only an intermediate step, or several proofs share a construction,
  show the specific opportunity for reuse. Preserve useful specializations, normal-form
  lemmas, and theorems connecting different representations.

## 3. Scope

Trace new results to the user's goal through actual mathematical dependencies and module
responsibilities. Prerequisites, caller migrations, audits, and regressions across files
can form one coherent change. Block clear departures from the task or independent unrelated
work. Identify which files or declarations can be separated. If a real connection is poorly
explained, specify what needs clarification.

## 4. Attribution

Follow the [source audit procedure](../../fqfp-upstream-attribution/SKILL.md) to distinguish
ports, central proof ideas, mathematical references, and routine dependencies. Compare
declaration order, distinctive notation, proof steps, and local comments against the actual
source revision. Block when substantial use of an identifiable source is established and
required credit is clearly absent. Specify corrections for inaccurate paths, scope, or
revisions in existing credits. Shared subject matter or an inaccessible source alone cannot
establish missing credit.
