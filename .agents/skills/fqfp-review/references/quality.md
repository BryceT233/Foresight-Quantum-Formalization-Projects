# API and proof quality

The strongest verdict here is `request_changes`. Show the impact through a concrete use,
failure case, or inaccurate documentation. Leave mechanical formatting to the repository
linters.

## API design

With minimal downstream imports, try constructing, applying, eliminating, and comparing
the new objects. If every caller must unfold an implementation, project fields manually,
or supply instances, identify the missing characterization lemma. Check whether unused
fields can distinguish objects that agree on every meaningful input. Keep proof-specific
steps private and put general results where other modules can reuse them. Consult the
[abstraction guide](../../improve/references/abstraction.md) before a major redesign.

## Generality

Compare similar declarations and actual calls. Try removing unused section variables,
typeclasses, or parameters. Propose a viable signature and give a use case that benefits.
If an extra hypothesis changes the promised claim, assess correctness. If an abstraction
cannot support the intended specialization, explain the specific obstruction.

## Placement and imports

- Read neighboring modules and trace imports. New library files must be reachable from
  `FQFP.lean` via public imports. Foundations must not depend on `CQM` or `QuantumProgram`
  through any chain of public or private imports. Report the path and suggest a suitable home.
- Distinguish the API exported through `public import` from dependencies used only in proofs.
  Before recommending removal, check public signatures, instances, notation, and downstream
  visibility. A migration must cover every user of the old path.
- For declarations in the quantum audit index, follow `audit/README.md` to check `physical`
  and `concrete` levels. Expand aliases in public signatures. Proofs may use coordinates at
  either level.

## Naming and notation

Check whether the conclusion supports the direction, equivalence, equality, or uniqueness
advertised by the name. Cite nearby precedents and check namespaces, dot notation, and the
scope of new notation. Read the [naming guide](../../improve/references/naming.md) when
proposing a rename.

## Documentation

Module documentation should give the purpose, main results, and necessary conventions.
Check public definitions, main theorems, non-obvious instances, and abbreviations. Read
qualifiers carefully. For example, `Qudit.Ensemble.mix_ofPure_eq_pure_iff` constrains only
components with nonzero weight. Saying “all components” would mislead callers. Check links
and sources after a migration. Correct overstatements in documentation. If the task itself
requires the stronger claim, revisit correctness.

## Proof quality

Look for accidental definitional equalities, automation sensitive to unrelated context,
repeated substantive arguments, and rewrite chains that are hard to follow. Identify a
specific replacement lemma or a mathematical step worth isolating. Proof length, a single
`change`, or a scanner hit warrants inspection only. Support performance claims with profiler
evidence. For edits, see the [proof improvement workflow](../../improve/SKILL.md).
