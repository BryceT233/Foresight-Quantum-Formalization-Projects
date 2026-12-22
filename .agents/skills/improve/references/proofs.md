# Simplify the structure of a proof

## Keep the main argument visible

- If branches differ only in the witness, use `suffices` to isolate the common conclusion
  or limit the case split to a local proof producing the witness. Before using `wlog`, check
  that exchanging the arguments preserves every hypothesis.
- Use `calc` to show the important transitions when each equality or inequality feeds the
  next. In a commutative ring expression, `ring` can rearrange factors before a separate
  rewrite under another operation. Preserve factor order in noncommutative operator products.
- When a construction recurs across proofs, check the existing API. Keep a one-off tensor
  calculation local and consider extracting an independently meaningful operator identity.

## Decide whether to inline a single-use fact

In `FQFP/CQM/Qudit/State/Pure.lean`, `finrank_range_pure` applies
`finrank_span_singleton v.ne_zero` after `rw [range_pure]`. The final term is a function
application. Switching to `rwa` would require a matching assumption in context. In the same
file, `eq_pure_of_range_le` names the left and right projection identities `hp` and `hq`.
Keeping both makes the adjoint argument easy to follow.

| Observation | Candidate | Check first |
| --- | --- | --- |
| Destructuring a conjunction or existential | `obtain ⟨h₁, h₂⟩ := h` | Does the proof still need the original object? |
| `have h := t` followed immediately by `exact h` | `exact t` | Does the expected type affect implicit argument inference? |
| Simplifying a temporary result and returning it | `simpa only […] using t` | Should both the source and goal simplify? |
| Consecutive `rw` calls | Combine the rewrite lists | Check the target, direction, location, and intermediate goals. |
| No explicit reference to a local fact | Try removing it and recheck the original context | Tactics such as `grind`, `lia`, and `linarith` may use it implicitly. |

Keep type annotations that guide inference. If inlining an equality into `rw` leaves
unresolved metavariables on the left, supply explicit arguments or retain a typed local
equality. Keep the clearer version when shortening obscures a key step.

## Choose tactics by goal

Use `lia` for linear arithmetic over natural numbers, finite indices, and integers, and
`linarith` over reals and rationals. For nonlinear inequalities, supply specific product
or square facts to `nlinarith`. Use `linear_combination` for an explicit linear combination
of known equalities. Check nonzero denominators and coercions before using `field_simp` or
`push_cast`. Inspect the actual subgoals produced by `gcongr`, `positivity`, and `fun_prop`
for monotonicity, positivity, and continuity. For performance issues, collect a profile
first as described in the root guide.
