# Statement audits

These files are clients of the library. Each names the assumptions and conclusion
being checked independently of the library proof. A failed application means that
particular proof term no longer fits. Review the mathematics before changing a
statement, its comparison or its status.

* [ProductFormula.lean](ProductFormula.lean) covers the two commutator error
  branches, the Suzuki coefficients and the refined finite-step estimate.
* [Simulation.lean](Simulation.lean) covers mixing, qDRIFT and projected error
  accumulation. It checks channel signs and normalization conventions.
* [Carleman.lean](Carleman.lean) separates a conditional vector estimate
  from two scalar models. In the damped case it checks the solution, the
  geometric error, the sufficient order for a given tolerance and the exact
  range of uniform convergence.
* [Measurement.lean](Measurement.lean) checks total variation with the half
  trace norm and retains a uniform comparison budget in a normalized limit.
  It also checks the exact commuting cutoff formula and a single qudit
  approximation that works for every finite measurement of a normal state.
  The spectral simulation check uses one finite state and one family of
  evolutions for all times and measurements. The oscillator check compares
  the evolved finite system with the stationary infinite thermal state.
  The Carleman and measurement checks are outside TrotterZoo.

Run `python scripts/check.py` from the repository root. After `lake build FQFP`,
the statement checks alone take one command.

```sh
lake env python tools/trotterzoo/check.py
```

The driver compiles the files in a temporary directory, checks all audit
declarations for nonstandard axioms and traverses the proof terms. Adding an
audit file also requires importing it in [Verify.lean](../tools/trotterzoo/Verify.lean).
Name the audit theorems directly under `FQFP.Audit` for
[release replay](../tools/kernel/README.md). Nested helper lemmas are checked
through their uses. CI checks that every catalog witness is registered.
No website checkout or local regression files are needed for CI.

## Evidence for a paper claim

[claims.json](claims.json) associates a TrotterZoo result ID with the specific
scope reviewed. Let P be the independently written target and Q the statement
of the cited library theorem. Use a named Lean theorem as the witness.
A direct application, an equivalence or a proof using a sharper bound can all
establish P. A citation in a type alone does not count as using a proof.

| Relation | Evidence and interpretation |
| --- | --- |
| `exact` | Lean checks the full types of P and Q for definitional equality. |
| `equivalent` | Supply an `iff` theorem and use it to prove P. Lean compares both sides with Q and P, restoring any shared parameters. |
| `implies` | Prove P using Q, including any transformations or inequalities needed. This alone establishes coverage. |
| `reverse` | Prove Q with P as the final additional premise. Only P → Q is established. Leave coverage open. |
| `review` | Record the gap when neither implication has been established. |

For a Strengthened row, include a description and a separate theorem documenting
the improvement. Append the indicated suffix to the main witness name.

| Kind | Suffix | Evidence to review |
| --- | --- | --- |
| `constant` | `_strict` | Strict inequality of the numerical bounds under explicit nondegeneracy conditions |
| `assumptions` | `_weaker_assumptions` | Admissible data excluded by the paper's assumptions |
| `scope` | `_broader_scope` | Additional parameters or cases covered |
| `rate` | `_faster_rate` | An improved asymptotic comparison in the specified regime |

Lean checks the proofs and requires a strict comparison for a constant improvement.
The scope, the interpretation of each formula and the relevance of the improvement
still require review. In particular, changing a power inside a norm can change
cancellation. A type mismatch gives no ordering of the bounds.

## Refreshing TrotterZoo

Select a clean, built library revision and set the site's `commit` to its full
Git SHA. The site is a separate checkout. From FQFP, run

```sh
lake env python tools/trotterzoo/check.py --site /path/to/TrotterZoo
```

This updates the site's source links, signature and axiom report, independent
proof files and project declaration graph. It includes the type and body edges
of reachable private and generated declarations. External dependencies enter
the axiom audit but are omitted from the graph. The library SHA pins FQFP.
Separate digests identify the accompanying audit files and catalog. Review the
changes, then run `node --test evidence.test.mjs` and `node build.mjs` in the site.
