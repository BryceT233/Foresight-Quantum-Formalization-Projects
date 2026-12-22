# Diagnose simp matching failures

1. Record the goal and local hypotheses at the actual call site. Run the existing `simp` and
   inspect the remaining goal. Use `simp?` for a replayable suggestion. To see rewrite order,
   temporarily place `set_option trace.Meta.Tactic.simp.rewrite true in` before the declaration.
   Remove it when finished.
2. Compare the candidate lemma's left side with the goal **after existing simplification**.
   Check projections, coercions, implicit arguments, instances, and the association of products.
   Even if `rfl` succeeds, pattern matching may unfold fewer definitions.
3. If an earlier rule breaks a composite map into pointwise applications, later lemmas need
   to match that form. Try existing projection or application lemmas first. When a single
   caller needs the reverse direction, use a local `rw`. Avoid registering both directions
   as global rules.
4. Before adding a rule, compare default simplification, an explicit lemma, and `simp only`
   in a real proof with `lean_multi_attempt`. If unavailable, check each variant with Lean
   in the actual module context and report the method and missing tool. An isolated example
   cannot establish the effect on callers.
5. For recurring residual goals, choose a stable normalization direction. Confirm that plain
   `simp` uses the new rule at the original call site. Check nearby normalized expressions,
   downstream calls, loops, and linter output. Broaden the scope of an attribute only when
   callers demonstrably benefit.
