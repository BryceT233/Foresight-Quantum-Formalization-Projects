# Replaying a paper's Lean proofs

Run **Replay paper proofs** from the Actions tab at the publication revision.
The [manual workflow](../../.github/workflows/kernel-audit.yml) builds FQFP
and attaches the verified bundle as `paper-proofs-<commit>` to that run.
Save a copy alongside the paper before the artifact expires. Routine CI keeps
running the [statement checks](../../audit/README.md) without a kernel replay.

## Local release

Use Python 3.11 or newer and the repository's Lean toolchain. Start from a
clean checkout with the Mathlib cache available. Choose a new output directory
outside the checkout or under an ignored directory such as `scratch/`.

```sh
lake env python -m tools.kernel.check scratch/paper-proofs
```

By default the targets are all theorems declared directly in `FQFP.Audit`.
The registry comes from the compiled Lean environment. To export selected
audits, supply one or more module names after the `audit.` prefix.

```sh
lake env python -m tools.kernel.check scratch/product-proofs --audit ProductFormula
```

For a second Lean build, add `--also-lean /path/to/other/lean-prefix`.
Use that installation's `lean --print-prefix` to locate the directory.
The second checker must accept the same export format. For a local experiment
with uncommitted changes, pass `--draft`. The report then identifies the base
commit only. A draft cannot certify the contents of that commit.

## Reading the bundle

* `report.json` is written only after every check succeeds. It records the
  commit, targets, versions, checker executable hashes, allowed axioms used
  and SHA-256 digests of the bundle files.
* `proofs.ndjson` is the [Lean export](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/LeanExport.lean)
  of the selected proofs and their dependencies, including Mathlib. The index
  in `declarations.json` counts inductive types, constructors and recursors
  individually. It rejects missing targets, duplicate names, unsafe and partial
  declarations and axioms outside `propext`, `Classical.choice` and `Quot.sound`.
* `lean.log` records a [fresh Lean kernel replay](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/LeanChecker.lean).
  `con-leche.log` and `con-ron.log` record independent checks of the same bytes
  by the toolchain's bundled checkers in verified mode. Each count must match
  `declarationRecords` in the report. A mutual inductive block occupies one
  export record, even when it contributes several names to `declarations.json`.
  `other.log` is present when an additional Lean version was selected.
* `valid/` and `invalid/` contain the controls. Both exports declare
  `trivial : True`. The second substitutes `True` for the proof `True.intro`.
  Each checker must accept the first and reject the second for the expected
  type error. A changed diagnostic needs review when upgrading the toolchain.

To recheck the published export, run these commands inside the extracted
bundle with the recorded toolchain's `bin` on your path.

```sh
leanchecker --from-export proofs.ndjson
con-leche --verified --jobs=4 proofs.ndjson
con-ron --verified --jobs=4 proofs.ndjson
```

These checks establish that the exported proof terms have the exported types.
The trusted checkout, build and exporter determine what gets checked. Review
the targets, assumptions and correspondence to the paper separately. This
workflow runs project code and is intended for trusted sources.
