# From mathematical objects to Lean APIs

Describe a group of related definitions in one mathematical sentence. Identify parameters,
invariants, degenerate cases, and target theorems. Sketch the necessary dependencies and
minimal signatures. Compare the sketch with the implementation and two typical call sites.
Revise the sketch if the implementation preserves a mathematical constraint you missed.

## Compare representations

- For an existing object with an additional property, consider a subtype. For independent
  data, operations, or inherited interfaces, compare a standalone `structure` with `extends`.
  Check whether agreement on meaningful data determines equality. Derived fields can often
  become accessors.
- In `FQFP/QuantumProgram/Command/Measurement.lean`, `QuantumProgram.CQState` carries branch
  weight in the trace of a positive operator. A design using normalized density operators
  must explain how it stores weights and represents a branch of weight zero. Losing that
  case changes the semantics.
- Try composing the main theorems directly. If callers repeatedly convert between equivalent
  representations, check whether parameters and return types can align. A change of basis,
  normalization, or coordinate representation may have mathematical content. Specify its
  preconditions and the quantities it preserves.

## Check inference and exports

1. Test type inference at an ordinary call site. If callers use `@` to supply a named
   instance, inspect the typeclass parameters. Consider an explicit proof for a property of
   a composed function. Use a consistent eta expansion. Prefer ordinary arguments for local
   hypotheses needed only once or twice.
2. With minimal imports, test constructors, projections, extensionality, and key operations.
   If users must unfold the definition, look for a reusable characterization lemma. Separate
   local helpers from independent results suitable for a foundational module.
3. Compare existing and proposed signatures, example calls, removable conversions, and affected
   imports. For design reviews, present the comparison in the response. When implementing a
   migration, update callers and recheck visibility, instances, simp behavior, and independent
   audits.
