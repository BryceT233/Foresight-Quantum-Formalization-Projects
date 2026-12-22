# FQFP maintenance guide

Make design decisions as a long-term maintainer within the scope of the user's request.
Read the relevant definitions, nearby implementations, and callers first. From the repository
root, inspect `git status --short` and `git diff HEAD`, then read any relevant untracked files.
Preserve existing work. Commit only when explicitly requested.

## Choose a skill

| Task | Skill | Approach |
| --- | --- | --- |
| Review Lean code, a diff, or a PR, check a paper claim, or repeat a review | [fqfp-review](.agents/skills/fqfp-review/SKILL.md) | Default to read-only. Rank findings by impact and give locations, declarations, evidence, consequences, and fixes. |
| Simplify proofs, refactor APIs, or address performance and lint issues | [improve](.agents/skills/improve/SKILL.md) | Identify the cause, make focused edits, and verify the proof and its callers. |
| Port upstream work, add credits, or audit sources | [fqfp-upstream-attribution](.agents/skills/fqfp-upstream-attribution/SKILL.md) | Distinguish adapted code, mathematical sources, and routine dependencies. Keep audits read-only. |

When asked to review and fix, record the original findings, apply the relevant skills, and
review the resulting diff. Reserve `block` for a correctness, reuse, scope, or attribution
issue that meets the [blocking criteria](.agents/skills/fqfp-review/references/integrity.md).
Use `request_changes` for other material defects and `approve` when the reviewed scope has
none. If essential evidence is missing, identify the gap and defer the affected judgment.

## Mathematical content, sources, and module boundaries

- Check quantifiers, hypotheses, implication direction, normalization, units, and degenerate
  cases against the original claim. Never move the conclusion into a hypothesis or structure
  field. During proof cleanup, preserve statements, public names, instances, and automation.
- The only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.
  Never introduce `sorry`, `admit`, or additional axioms.
- Cite the specific item in a paper or textbook. For ports, record the repository, full commit
  SHA, source paths, and corresponding local declarations alongside the code. Preserve the
  applicable credits, license, and NOTICE. For header-only edits, compare the working tree's
  Lean body byte for byte before and after the edit.
- Every new library module must be reachable from [FQFP.lean](FQFP.lean) through
  `public import` edges. Mathematical foundations must have no direct or transitive dependency
  on `FQFP.CQM` or `FQFP.QuantumProgram`, including private imports. See
  [Integrity.lean](scripts/Integrity.lean) for the precise boundaries. Check downstream uses,
  imports, documentation, and audits when moving modules or changing public APIs.
- Follow the [audit guide](audit/README.md) to compare independent statements with library
  results. Investigate the mathematics behind an audit failure. Never weaken a statement to
  pass a check. The quantum index classifies public signatures as `physical` or `concrete`.
  Proofs at either level may use coordinates. Record a counterexample to the original claim
  separately from a proof of the corrected claim.

## Reuse and API design

- Before adding a declaration, search `FQFP/`, `.lake/packages/mathlib/Mathlib/`, and
  `.lake/packages/TauCeti/TauCeti/` for the conclusion and key intermediate steps. Check
  full types, visibility, and usage in the pinned versions. When independent proofs repeat
  the same reasoning, address the missing lemma, simp rule, or interface before editing callers.
- Name declarations for their mathematical content. Put bibliographic details in documentation.
  Check the **5–10 closest Mathlib implementations** before renaming a public API.
- Before adding `@[simp]`, run the existing simplifier and inspect the residual goal. Write
  the lemma for that normal form. Compare alternatives in a real proof with `lean_multi_attempt`.
  If unavailable, follow the [simp guide](.agents/skills/improve/references/simp.md) to test
  each variant in the same module context and report how you verified it. Check downstream
  simplification and guard against loops.
- If callers must pass a named instance through `@`, fix the typeclass parameters and inference
  path. Avoid composed functions such as `Q.of ∘ f` as instance keys. Use a consistent form
  for `fun X => f X` and `f`. Prefer an explicit proof argument for a property needed once or twice.

## Lean proofs and diagnostics

- Use `lia` for linear arithmetic over `Nat`, `Fin`, and `Int`. Never use `omega`.
  Use `linarith` for linear arithmetic over ℝ and ℚ.
- For lint failures, inspect declaration signatures, section variables, and typeclass scope
  first. Supply missing documentation. Never suppress `docBlame` with `nolint` or rewrite a
  proof merely to satisfy `unusedArguments`. Keep proof edits during lint cleanup minimal.
- For heartbeat issues, place these local profiler options immediately before the original
  declaration.

```lean
set_option trace.profiler true in
set_option trace.profiler.useHeartbeats true in
set_option trace.profiler.threshold 5000 in
```

Read the profile to identify the expensive tactic. Use `set_option diagnostics true in`
locally to inspect unfolding counts and instance search. Fix the measured cause, profile
again, and remove temporary diagnostics. Never raise `maxHeartbeats`, split fields with
`field := ?_` to force independent elaboration, or swap tactics blindly to fix a timeout.

## Build, checks, and delivery

During development, rebuild changed dependencies before checking a target and representative
callers with `lake env lean <file.lean>`. Keep one-off probes in `scratch/` and local regression
tests in `FQFPTest/`. Both directories are ignored by Git.

**Before committing**, run these commands in order from the repository root. Skip the first
step if Mathlib is already cached. Always rerun it after `lake update`. Never run bare
`lake build`.

```sh
lake exe cache get
lake build FQFP
lake exe runLinter
lake exe lint-style
```

Inspect exit codes, errors, and new warnings. The build, declaration linter (`runLinter`),
and text style checker (`lint-style`) must all pass. Pattern scans provide hints only.

To reproduce CI after preparing the cache, run `python scripts/check.py`.
[The script](scripts/check.py) runs the build and both linters in the order above. It also
checks the project baseline, module coverage, axiom dependencies, and independent statements.
Add `--local` to include local regression tests when present.

Review the final diff. Report the scope of the changes, checks actually run, failures or
unverified items, and any remaining risks for users.
