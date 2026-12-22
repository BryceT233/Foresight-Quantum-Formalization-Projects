---
name: fqfp-upstream-attribution
description: Port third-party Lean definitions, proofs, or APIs into FQFP, add source credits, or audit existing ports. Use for code adaptations, borrowed proof ideas, mathematical references, copyright, licenses, and NOTICE files.
---

# Verify sources and attribution in FQFP

For an audit, report evidence and gaps without changing files. For a port, record the
source as you incorporate the code. When adding missing header credits, preserve the
existing Lean body in the working tree.

## Map local declarations to sources

For each local file and declaration, record the source, how it was used, and the supporting
evidence. Start with the root `README.md`, file headers, module documentation, `audit/`,
and migration history. Identify the upstream revision actually used. Read the source files,
copyright headers, README, LICENSE, and applicable NOTICE at that full commit SHA. The
current default branch cannot establish historical credits.

| Use | What to record |
| --- | --- |
| Copying, porting, closely adapting a formalization, or following an identifiable central construction or proof strategy | Give the repository, full commit SHA, source paths, key declarations, and local counterparts. Explain what was retained and changed. Check the original copyright and author text. |
| Independent formalization based on a paper, textbook, lecture notes, or discussion | Cite a specific section or item in module or declaration documentation. Explain any differences in conventions. Retain local code authorship when only the mathematics was borrowed. |
| Routine library calls, imports of credited local modules, or related work on the same topic | Keep local credits. A shared topic or citation alone does not establish a port. |

After a rename, file split, or change of operator representation, trace origins through
declaration order, distinctive notation, and key proof steps. Map each source separately.
Sources with identical credits may share a credit block. After a split, retain the relevant
credits in every file containing adapted material. When revisions are unclear, sources are
inaccessible, or evidence conflicts, report what is confirmed, what is missing, and how to
verify it. Never guess a name, year, or commit.

## Write the header

Use Lean block comments before `module` or the first import. Preserve the upstream copyright
line, license statement, and complete `Authors:` line verbatim, including order and punctuation.
Keep local contributors separate from upstream text. If upstream credits exist only at the
repository level, verify the collective name at the relevant revision.

Use the following FQFP copyright and collective author lines. Keep named authors and replace
only the project's collective credit.

```text
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
```

For files modified by the company in 2026, include this line once in the source comment.

```text
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
```

## Local examples

- **Physlib.** `FQFP/CQM/Qudit/State/Pure.lean` preserves separate credits for `MState.lean`
  and `Ensemble.lean`.
- **AxQMLib.** `FQFP/LinearAlgebra/Matrix/PauliString.lean` pairs each source path with its
  contribution. Also check the applicable upstream text in the root `NOTICE`.
- **Qedia.** `FQFP/QuantumProgram/Command/Measurement.lean` uses commit
  `3dfe80b893e2ab949a0428a2e18c06153b310bd0`. For Qhl ports from this revision, FQFP uses
  the header below. A separate source comment preserves `Copyright 2026 Qedia contributors.`,
  the repository, commit, source paths, and applicable modification notice. Verify other
  revisions independently.

```lean
/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/
```

## Verify the result

1. Check the license and NOTICE for each source. For Apache 2.0 ports, confirm that the
   distribution includes the full license and applicable notices. Check the coverage of
   the root `LICENSE` and `NOTICE`.
2. For header-only edits, read the original working tree bytes of every target before editing,
   including staged, unstaged, and untracked files. Identify the first byte to preserve and
   save the entire suffix from that point. After editing, locate the same body boundary and
   compare that suffix byte for byte, including line endings and trailing whitespace. Review
   the header diff as well. A comparison with HEAD alone misses local edits.
3. After header changes, run `lake exe lint-style`. When preparing a commit, follow the full
   sequence in the root `AGENTS.md`, which includes that check. Report verified sources,
   required corrections, open questions, and actual check results.
