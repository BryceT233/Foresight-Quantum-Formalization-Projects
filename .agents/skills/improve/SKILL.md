---
name: improve
description: Improve, shorten, or refactor FQFP Lean proofs and APIs. Use for proof cleanup, golfing, duplicate reasoning, simp failures, performance issues, lint fixes, or confirmed review findings. Use fqfp-review for review-only requests.
---

# Improve FQFP proofs

Stay within the requested mathematical goal and scope. When shortening a proof, preserve
its statement, public names, instances, and automation behavior. Before changing an API,
check that the task covers the change and identify its callers. The root `AGENTS.md`
defines the build, tactic, and API rules.

## Start with the callers

1. Inspect `git status --short`, `git diff HEAD`, and any relevant new files. Read the
   target declaration, neighboring proofs, and callers. Identify assumptions and conventions
   to preserve, and distinguish existing diagnostics from issues to address.
2. Look for existing theorems and combinators. Follow the
   [reuse checks](../fqfp-review/references/integrity.md) in FQFP and the pinned versions of
   Mathlib and TauCeti. Repeated rewrites or explicit instance arguments often reveal a missing
   lemma, normal form, or interface. Preserve intermediate results with independent meaning.
3. Choose the relevant guidance below. Change one checkable part of the argument at a time.
   Compare goals, diagnostics, and readability. Rebuild any changed imports before testing
   callers. With dependencies built, use Lean diagnostics or `lake env lean <file.lean>`.

| Situation | Approach |
| --- | --- |
| Long proofs, repeated branches, single-use `have` | [Simplify the argument](references/proofs.md) |
| A simp rule fails to match or a new attribute seems useful | [Trace the actual normal form](references/simp.md) |
| Repeated casts, explicit instances, overlapping abstractions | [Compare APIs and their effects on callers](references/abstraction.md) |
| Public API rename | [Find Mathlib precedents and migrate callers](references/naming.md) |
| High heartbeat counts or slow instance search | Profile the original declaration as described in `AGENTS.md`. Fix the measured cause, profile again, and remove diagnostics. Never raise heartbeat limits or split fields with placeholders. |
| Linter findings | Inspect signatures, section variables, and typeclass scope. Add missing docs. Never suppress `docBlame` or change a proof just to consume an unused argument. |

### Optional pattern scan

Run the read-only scanner from the repository root. For example,

```sh
python .agents/skills/improve/check_patterns.py FQFP/CQM/Qudit/State/Pure.lean
```

Use `-r` for recursive directory scans and filters such as `-p by-exact` for individual
patterns. Exit code 0 means no matches, 1 means suggestions, and 2 means invalid input or
a read error. The scanner recognizes only a subset of Lean syntax. Verify each candidate
in context and keep the original when it reads better.

## Verify and deliver

Inspect the final diff for unrelated changes. Revert only regressions you introduced.
For public API changes, check downstream callers, `FQFP.lean`, and related declarations
in `audit/`. Follow the [attribution guide](../fqfp-upstream-attribution/SKILL.md) for ports.

Before committing, run these commands in order from the repository root. Read the exit codes,
errors, and new warnings. Skip the first step if the cache is ready, but always refresh it
after `lake update`. Specify the build target explicitly.

```sh
lake exe cache get
lake build FQFP
lake exe runLinter
lake exe lint-style
```

To reproduce CI after preparing the cache, run `python scripts/check.py`. It includes the
build, both linters, baseline checks, and audits. Add `--local` when local regressions are
available. Report changes, key steps retained, and actual verification results. Commit only
when requested.
