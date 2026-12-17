/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for expectations, terminal post-expectations and the two validity judgments.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/History/Correctness.lean
Qhl/Logic/Assertion.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Semantics.Output.FiniteDepth
public import FQFP.CQM.Qudit.Channel.Process.Dual
import FQFP.Analysis.InnerProductSpace.PositiveTrace
import FQFP.CQM.Qudit.Channel.Choi

/-!
# Post-expectations and semantic validity

Following `Qhl/History/Correctness.lean`, `Configuration.PostH` sums the real trace
pairings of terminal branches at each depth, then sums over depths in the extended
nonnegative reals. The two judgements of `Qhl/Logic/Assertion.lean` quantify over all
positive input operators. An assertion assigns an effect to each classical store.
-/

@[expose] public section

open CategoryTheory DaggerCategory Qudit
open scoped NNReal ENNReal ComplexOrder

namespace QuantumProgram

variable {Store Cell : Type*} {H : Qudit}

/-- The real trace pairing of an observable with the unnormalized quantum state. -/
noncomputable def CQState.expectation (s : CQState Store H) (A : Operator H) : ℝ :=
  (A * s.op).trace.re

/-- Cyclicity gives the order of factors used in the QHL⁺ formula `Re Tr(ρ A)`. -/
theorem CQState.expectation_eq_re_trace_mul (s : CQState Store H) (A : Operator H) :
    s.expectation A = (s.op * A).trace.re :=
  congrArg Complex.re (LinearMap.trace_mul_comm ℂ A s.op)

/-- A positive observable has nonnegative expectation on every weighted branch. -/
theorem CQState.expectation_nonneg (s : CQState Store H) {A : Operator H} (h : A.IsPositive) :
    0 ≤ s.expectation A := (Complex.nonneg_iff.mp (h.trace_mul_nonneg s.positive)).1

/-- The identity observable reads the whole branch mass. -/
theorem CQState.expectation_one (s : CQState Store H) : s.expectation 1 = s.mass := by
  rw [expectation, one_mul]
  rfl

/-- The identity observable reads the branch mass as an extended nonnegative real. -/
theorem CQState.ofReal_expectation_one (s : CQState Store H) :
    ENNReal.ofReal (s.expectation 1) = s.mass := by
  rw [s.expectation_one, ENNReal.ofReal_coe_nnreal]

/-- The zero observable contributes no expectation. -/
theorem CQState.expectation_zero (s : CQState Store H) : s.expectation 0 = 0 := by
  simp [expectation, Operator.trace]

/-- The real trace pairing is additive in the observable. -/
theorem CQState.expectation_add (s : CQState Store H) (A B : Operator H) :
    s.expectation (A + B) = s.expectation A + s.expectation B := by
  simp [expectation, add_mul, Operator.trace]

/-- Expectation respects the Löwner order on observables. -/
theorem CQState.expectation_mono (s : CQState Store H) {A B : Operator H} (h : A ≤ B) :
    s.expectation A ≤ s.expectation B := by
  simpa only [expectation, sub_mul, Operator.trace, map_sub, Complex.sub_re, sub_nonneg] using
    s.expectation_nonneg (LinearMap.le_def.mp h)

/-- An observable below the identity contributes at most the branch mass as a nonnegative weight. -/
theorem CQState.ofReal_expectation_le_mass (s : CQState Store H) {A : Operator H} (hA : A ≤ 1) :
    ENNReal.ofReal (s.expectation A) ≤ s.mass :=
  (ENNReal.ofReal_le_ofReal (s.expectation_mono hA)).trans_eq s.ofReal_expectation_one

/-- Pulling back the output effect gives its expectation in the evolved branch. -/
theorem CQState.expectation_pullbackEffect {K : Qudit} (s : CQState Store H)
    (Φ : QuantumChannel H K) (E : Set.Icc (0 : Operator K) 1) :
    s.expectation (Φ.pullbackEffect E) = (s.map Φ).expectation E :=
  congrArg Complex.re (Φ.toCPMap.trace_dual s.op E)

/-- Evolving both a branch and its rank-one test by an isometry preserves the expectation. -/
theorem CQState.expectation_outer_map {K : Qudit} (s : CQState Store H) (f : H ⟶ K)
    [IsIsometry f] (v : H.state) :
    (s.map (QuantumChannel.ofIsometry f)).expectation (Operator.outer (f v) (f v)) =
      s.expectation (Operator.outer v v) := by
  apply congrArg Complex.re
  change (Operator.outer (f.hom v) (f.hom v) * Superoperator.conjugate f.hom s.op).trace = _
  rw [← Superoperator.trace_conjugate_adjoint, Superoperator.conjugate_outer,
    hom_adjoint_apply_of_isIsometry]

/-- A QHL⁺ assertion is an effect on the whole memory for each classical store. -/
abbrev Assertion (Store : Type*) (H : Qudit) := Store → Set.Icc (0 : Operator H) 1

/-- An assertion is a positive observable at every store. -/
theorem Assertion.isPositive (A : Assertion Store H) (σ : Store) : (A σ : Operator H).IsPositive :=
  LinearMap.nonneg_iff_isPositive.mp (A σ).property.1

/-- A family of positive observables, allowing unbounded weights across classical stores. -/
abbrev PositiveObservable (Store : Type*) (H : Qudit) :=
  {A : Store → Operator H // ∀ σ, (A σ).IsPositive}

/-- Regard an effect family as a positive observable. -/
abbrev Assertion.toPositive (A : Assertion Store H) : PositiveObservable Store H :=
  ⟨fun σ => A σ, A.isPositive⟩

namespace Configuration

/-- The sum of the post-observable's expectations over all terminal occurrences at depth `n`. -/
noncomputable def postAt (c : Configuration Store Cell H) (n : ℕ) (A : Store → Operator H) : ℝ :=
  ((c.terminalHistories n).map (fun p => p.1.state.expectation (A p.1.state.store))).sum

/-- The filtered configuration frontier gives the same sum, including repeated endpoints. -/
theorem postAt_eq_sum_frontier (c : Configuration Store Cell H) (n : ℕ) (A : Store → Operator H) :
    c.postAt n A = (((c.frontier n).filter (·.control.isNone)).map
      (fun d => d.state.expectation (A d.state.store))).sum := by
  rw [← terminalHistories_map_fst, List.map_map]
  rfl

/-- At a fixed depth, post-expectation distributes over sums of arbitrary observables. -/
theorem postAt_add (c : Configuration Store Cell H) (n : ℕ) (A B : Store → Operator H) :
    c.postAt n (fun σ => A σ + B σ) = c.postAt n A + c.postAt n B := by
  simp only [postAt, CQState.expectation_add, List.sum_map_add]

/-- Positive post-observables contribute a nonnegative sum at each depth. -/
theorem postAt_nonneg (c : Configuration Store Cell H) (n : ℕ) {A : Store → Operator H}
    (hA : ∀ σ, (A σ).IsPositive) : 0 ≤ c.postAt n A := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact p.1.state.expectation_nonneg (hA _)

/-- Pointwise order on observables is preserved at each terminating depth. -/
theorem postAt_mono (c : Configuration Store Cell H) (n : ℕ) {A B : Store → Operator H}
    (h : ∀ σ, A σ ≤ B σ) : c.postAt n A ≤ c.postAt n B :=
  List.sum_le_sum fun p _ => p.1.state.expectation_mono (h _)

/-- The identity observable collects the mass of all histories terminating at exactly depth `n`. -/
theorem postAt_one (c : Configuration Store Cell H) (n : ℕ) :
    c.postAt n (fun _ => 1) = c.terminalMassAt n := by
  simp only [postAt, terminalMassAt_eq_sum_terminalHistories, NNReal.coe_list_sum,
    List.map_map, Function.comp_def, CQState.expectation_one]

/-- Post-observables bounded by the identity collect at most the mass terminating at this depth. -/
theorem postAt_le_terminalMassAt (c : Configuration Store Cell H) (n : ℕ) {A : Store → Operator H}
    (hA : ∀ σ, A σ ≤ 1) : c.postAt n A ≤ c.terminalMassAt n :=
  (c.postAt_mono n hA).trans_eq (c.postAt_one n)

/-- The post-expectation of a positive observable across all terminating depths of the run. -/
noncomputable def PostH (c : Configuration Store Cell H) (A : PositiveObservable Store H) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (c.postAt n A.val)

/-- The full post-expectation is additive on pointwise positive observables. -/
theorem PostH_add (c : Configuration Store Cell H) {A B : Store → Operator H}
    (hA : ∀ σ, (A σ).IsPositive) (hB : ∀ σ, (B σ).IsPositive) :
    c.PostH ⟨fun σ => A σ + B σ, fun σ => (hA σ).add (hB σ)⟩ =
      c.PostH ⟨A, hA⟩ + c.PostH ⟨B, hB⟩ := by
  simp only [PostH, postAt_add, ENNReal.ofReal_add (c.postAt_nonneg _ hA) (c.postAt_nonneg _ hB),
    tsum_add]

/-- Pointwise order of observables gives the same order of terminal post-expectations. -/
theorem PostH_mono (c : Configuration Store Cell H) {A B : PositiveObservable Store H}
    (h : ∀ σ, A.val σ ≤ B.val σ) : c.PostH A ≤ c.PostH B :=
  tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (c.postAt_mono n h)

/-- The identity post-observable collects exactly the terminating mass. -/
theorem PostH_one (c : Configuration Store Cell H) :
    c.PostH ⟨fun _ => 1, fun _ => LinearMap.isPositive_one⟩ = c.terminatingMass := by
  simp only [PostH, postAt_one, ENNReal.ofReal_coe_nnreal, terminatingMass]

/-- The post-expectation of an effect family is bounded by the total terminating trace. -/
theorem PostH_le_terminatingMass (c : Configuration Store Cell H) (A : Assertion Store H) :
    c.PostH A.toPositive ≤ c.terminatingMass :=
  (c.PostH_mono (fun σ => (A σ).property.2)).trans_eq c.PostH_one

/-- In particular the post-expectation of an effect is bounded by the initial mass. -/
theorem PostH_le_mass (c : Configuration Store Cell H) (A : Assertion Store H) :
    c.PostH A.toPositive ≤ c.state.mass :=
  (c.PostH_le_terminatingMass A).trans c.terminatingMass_le

/-- A singleton terminal frontier contributes its endpoint's expectation at that depth. -/
theorem ofReal_expectation_le_PostH_of_frontier {c : Configuration Store Cell H} {n : ℕ}
    {s : CQState Store H} (h : c.frontier n = [⟨none, s⟩]) (A : PositiveObservable Store H) :
    ENNReal.ofReal (s.expectation (A.val s.store)) ≤ c.PostH A := by
  have hn : c.postAt n A.val = s.expectation (A.val s.store) := by simp [postAt_eq_sum_frontier, h]
  rw [← hn]
  exact le_tsum (fun k => ENNReal.ofReal (c.postAt k A.val)) n

/-- A running command with one successor has the same post-expectation as that successor. -/
theorem PostH_singleton {p : Command Store Cell H} {s : CQState Store H}
    {d : Configuration Store Cell H} (h : (Configuration.mk (some p) s).next = [d])
    (A : PositiveObservable Store H) : (Configuration.mk (some p) s).PostH A = d.PostH A := by
  let c := Configuration.mk (some p) s
  have hz : c.postAt 0 A = 0 := by simp [c, postAt_eq_sum_frontier, frontier]
  change (∑' n, ENNReal.ofReal (c.postAt n A.val)) = _
  rw [tsum_eq_zero_add' CompleteLattice.summable, hz, ENNReal.ofReal_zero, zero_add]
  apply tsum_congr
  intro n
  simp only [postAt_eq_sum_frontier, c, frontier_succ_of_next_eq_singleton h]

/-- A terminated configuration evaluates the observable in its current state. -/
theorem PostH_terminal (s : CQState Store H) (A : PositiveObservable Store H) :
    (Configuration.mk (Cell := Cell) none s).PostH A =
      ENNReal.ofReal (s.expectation (A.val s.store)) := by
  rw [PostH, tsum_eq_zero_add' CompleteLattice.summable]
  have hz (n : ℕ) : (Configuration.mk (Cell := Cell) none s).postAt (n + 1) A = 0 := by
    simp [postAt_eq_sum_frontier, frontier_succ_terminal]
  simp [hz, postAt_eq_sum_frontier, frontier]

/-- A conditional's post-expectation is that of the selected branch. -/
theorem PostH_ite (b : Store → Bool) (p q : Command Store Cell H) (s : CQState Store H)
    (A : PositiveObservable Store H) :
    (Configuration.mk (some (.ite b p q)) s).PostH A =
      (Configuration.mk (some (if b s.store then p else q)) s).PostH A :=
  PostH_singleton (next_ite b p q s) A

/-- A conditional returns exactly the terminating trace of the selected branch. -/
theorem terminatingMass_ite (b : Store → Bool) (p q : Command Store Cell H) (s : CQState Store H) :
    (Configuration.mk (some (.ite b p q)) s).terminatingMass =
      (Configuration.mk (some (if b s.store then p else q)) s).terminatingMass := by
  simp only [← PostH_one, PostH_ite]

/-- A conditional leaves exactly the residual trace of the selected branch. -/
theorem nonterminatingMass_ite (b : Store → Bool) (p q : Command Store Cell H)
    (s : CQState Store H) :
    (Configuration.mk (some (.ite b p q)) s).nonterminatingMass =
      (Configuration.mk (some (if b s.store then p else q)) s).nonterminatingMass := by
  rw [nonterminatingMass, terminatingMass_ite]
  rfl

/-- If all one-step successors are terminal, only depth one contributes to the post-expectation. -/
theorem PostH_of_step_terminals {p : Command Store Cell H} {s : CQState Store H}
    {outputs : List (CQState Store H)} (h : p.step s = outputs.map (Configuration.mk none))
    (A : PositiveObservable Store H) :
    (Configuration.mk (some p) s).PostH A =
      ENNReal.ofReal ((outputs.map fun t => t.expectation (A.val t.store)).sum) := by
  let c := Configuration.mk (some p) s
  have h₁ : c.frontier 1 = outputs.map (Configuration.mk none) := by
    simpa [c, frontier, next] using h
  change (∑' k, ENNReal.ofReal (c.postAt k A.val)) = _
  rw [tsum_eq_single 1]
  · simp [postAt_eq_sum_frontier, h₁, List.filter_map, List.map_map, Function.comp_def]
  · rintro (_ | _ | k) hk
    · simp [c, postAt_eq_sum_frontier, frontier]
    · exact (hk rfl).elim
    · have hempty : c.frontier (k + 2) = [] := by
        rw [c.frontier_succ]
        simp [c, next, h, List.flatMap_map, List.flatMap_eq_nil_iff, frontier_succ_terminal]
      simp [postAt_eq_sum_frontier, hempty]

/-- A command that terminates in one step with a single output evaluates the observable there. -/
theorem PostH_of_step_terminal {p : Command Store Cell H} {s t : CQState Store H}
    (h : p.step s = [⟨none, t⟩]) (A : PositiveObservable Store H) :
    (Configuration.mk (some p) s).PostH A = ENNReal.ofReal (t.expectation (A.val t.store)) :=
  (PostH_singleton h A).trans (PostH_terminal t A)

/-- A measurement evaluates its postcondition after writing each outcome to the classical store.
The empty successor list of a blocked register contributes zero. -/
theorem PostH_measure {m k : ℕ} (r : Store → Fin k → Cell)
    (inst : ∀ σ, Function.Injective (r σ) → Instrument H H (Fin m))
    (upd : Fin m → Store → Store) (s : CQState Store H) (A : PositiveObservable Store H) :
    (Configuration.mk (some (Command.checkedGlobalMeasure r inst upd)) s).PostH A =
      ENNReal.ofReal (((measurementSuccessors r inst upd s).map
        (fun t => t.expectation (A.val t.store))).sum) :=
  PostH_of_step_terminals (Command.step_checkedGlobalMeasure r inst upd s) A

end Configuration

/-- The assertion collecting the entire trace at every classical store. -/
def Assertion.identity : Assertion Store H := fun _ =>
  ⟨1, LinearMap.nonneg_iff_isPositive.mpr LinearMap.isPositive_one, le_rfl⟩

/-- Restrict an effect to stores satisfying a classical predicate. -/
noncomputable def Assertion.mask (A : Assertion Store H) (φ : Store → Prop) : Assertion Store H :=
  open Classical in fun σ =>
    if φ σ then A σ else ⟨0, le_rfl, LinearMap.nonneg_iff_isPositive.mpr LinearMap.isPositive_one⟩

/-- The everywhere-zero quantum effect. -/
def Assertion.zero : Assertion Store H := fun _ =>
  ⟨0, le_rfl, LinearMap.nonneg_iff_isPositive.mpr LinearMap.isPositive_one⟩

/-- The zero effect is a lower bound for every assertion. -/
theorem Assertion.zero_le (A : Assertion Store H) : Assertion.zero ≤ A := fun σ => (A σ).property.1

/-- Every assertion is bounded above by the identity effect. -/
theorem Assertion.le_identity (A : Assertion Store H) : A ≤ Assertion.identity :=
  fun σ => (A σ).property.2

/-- Restricting the zero effect to classical support still gives the zero effect. -/
theorem Assertion.zero_mask (φ : Store → Prop) :
    (Assertion.zero (H := H)).mask φ = Assertion.zero := by
  funext σ
  by_cases h : φ σ <;> simp [Assertion.zero, Assertion.mask, h]

/-- The part of an assertion on which the Boolean guard holds. -/
noncomputable def Assertion.mand (A : Assertion Store H) (b : Store → Bool) : Assertion Store H :=
  A.mask fun σ => b σ = true

/-- The part of an assertion on which the Boolean guard fails. -/
noncomputable def Assertion.mandNot (A : Assertion Store H) (b : Store → Bool) :
    Assertion Store H := A.mask fun σ => b σ = false

/-- An assertion retains its effect at every store satisfying the mask. -/
theorem Assertion.mask_of_pos (A : Assertion Store H) {φ : Store → Prop} {σ : Store} (h : φ σ) :
    A.mask φ σ = A σ := by simp [mask, h]

/-- The effect vanishes at every store outside the mask. -/
theorem Assertion.mask_of_neg (A : Assertion Store H) {φ : Store → Prop} {σ : Store} (h : ¬ φ σ) :
    (A.mask φ σ : Operator H) = 0 := by simp [mask, h]

/-- Two successive restrictions retain the effect where both predicates hold. -/
theorem Assertion.mask_mask (A : Assertion Store H) (φ χ : Store → Prop) :
    (A.mask φ).mask χ = A.mask fun σ => φ σ ∧ χ σ := by
  funext σ
  by_cases hφ : φ σ <;> by_cases hχ : χ σ <;> simp [mask, hφ, hχ]

/-- Comparing a masked assertion only requires checking stores on its support. -/
theorem Assertion.mask_le_iff {A B : Assertion Store H} {φ : Store → Prop} :
    A.mask φ ≤ B ↔ ∀ σ, φ σ → A σ ≤ B σ := by
  refine ⟨fun h σ hσ => ?_, fun h σ => ?_⟩
  · simpa only [A.mask_of_pos hσ] using h σ
  · by_cases hσ : φ σ
    · simpa only [A.mask_of_pos hσ] using h σ hσ
    · change (A.mask φ σ : Operator H) ≤ _
      rw [A.mask_of_neg hσ]
      exact (B σ).property.1

/-- Masked order only requires the effect inequality on the antecedent support. -/
theorem Assertion.mask_mono_on {A B : Assertion Store H} {φ χ : Store → Prop}
    (hφ : ∀ σ, φ σ → χ σ) (hAB : ∀ σ, φ σ → A σ ≤ B σ) : A.mask φ ≤ B.mask χ := by
  apply Assertion.mask_le_iff.mpr
  intro σ hσ
  simpa only [B.mask_of_pos (hφ σ hσ)] using hAB σ hσ

/-- Masking is monotone both in the effect and in the classical predicate. -/
theorem Assertion.mask_mono {A B : Assertion Store H} {φ χ : Store → Prop}
    (hAB : A ≤ B) (hφ : ∀ σ, φ σ → χ σ) : A.mask φ ≤ B.mask χ :=
  Assertion.mask_mono_on hφ fun σ _ => hAB σ

/-- A true guard retains the invariant in the body precondition. -/
theorem Assertion.mand_of_true (A : Assertion Store H) {b : Store → Bool} {σ : Store}
    (h : b σ = true) : A.mand b σ = A σ := A.mask_of_pos (φ := fun s => b s = true) h

/-- A false guard gives the zero effect in the body precondition. -/
theorem Assertion.mand_of_false (A : Assertion Store H) {b : Store → Bool} {σ : Store}
    (h : b σ = false) : (A.mand b σ : Operator H) = 0 :=
  A.mask_of_neg (φ := fun s => b s = true) (by simp [h])

/-- A false guard retains the invariant in the exit postcondition. -/
theorem Assertion.mandNot_of_false (A : Assertion Store H) {b : Store → Bool} {σ : Store}
    (h : b σ = false) : A.mandNot b σ = A σ := A.mask_of_pos (φ := fun s => b s = false) h

/-- A true guard gives the zero effect in the exit postcondition. -/
theorem Assertion.mandNot_of_true (A : Assertion Store H) {b : Store → Bool} {σ : Store}
    (h : b σ = true) : (A.mandNot b σ : Operator H) = 0 :=
  A.mask_of_neg (φ := fun s => b s = false) (by simp [h])

/-- The rank-one projector onto a unit state as an effect between zero and one. -/
noncomputable def pureEffect (v : UnitState H) : Set.Icc (0 : Operator H) 1 :=
  let ρ := Density.pure v
  have hp : IsIdempotentElem ρ.op := Density.pure_mul_self v
  ⟨ρ.op, LinearMap.nonneg_iff_isPositive.mpr ρ.positive, LinearMap.le_def.mpr
    (LinearMap.IsSymmetricProjection.isPositive
      ⟨hp.one_sub, LinearMap.IsSymmetric.one.sub ρ.positive.isSymmetric⟩)⟩

/-- The projector onto a unit state, used as a store-independent sharp assertion. -/
noncomputable def Assertion.pure (v : UnitState H) : Assertion Store H := fun _ => pureEffect v

/-- A predicate and its complement partition the terminal contribution of any assertion. -/
theorem Configuration.PostH_mask_split (c : Configuration Store Cell H) (A : Assertion Store H)
    (φ : Store → Prop) : c.PostH (A.mask φ).toPositive +
      c.PostH (A.mask (fun τ => ¬ φ τ)).toPositive = c.PostH A.toPositive := by
  rw [← c.PostH_add (A.mask φ).isPositive (A.mask fun σ => ¬ φ σ).isPositive]
  apply congrArg c.PostH
  apply Subtype.ext
  funext σ
  by_cases h : φ σ <;> simp [Assertion.mask, h]

/-- If the identity effect on a predicate collects the entire input trace, every assertion
collects its full post-expectation on that predicate. -/
theorem Configuration.PostH_mask_eq_of_mass_le (c : Configuration Store Cell H)
    (A : Assertion Store H) {φ : Store → Prop}
    (h : (c.state.mass : ℝ≥0∞) ≤ c.PostH ((Assertion.identity (H := H)).mask φ).toPositive) :
    c.PostH (A.mask φ).toPositive = c.PostH A.toPositive := by
  let I : Assertion Store H := Assertion.identity
  let ψ := fun σ => ¬ φ σ
  have hzero : c.PostH (I.mask ψ).toPositive ≤ 0 := by
    apply (ENNReal.add_le_add_iff_left (a := (c.state.mass : ℝ≥0∞)) ENNReal.coe_ne_top).mp
    calc (c.state.mass : ℝ≥0∞) + c.PostH (I.mask ψ).toPositive
        ≤ c.PostH (I.mask φ).toPositive + c.PostH (I.mask ψ).toPositive := add_le_add h le_rfl
      _ = c.PostH I.toPositive := c.PostH_mask_split I φ
      _ ≤ c.state.mass + (0 : ℝ≥0∞) := by simpa using c.PostH_le_mass I
  have heq : c.PostH (A.mask ψ).toPositive = 0 := by
    apply le_antisymm _ zero_le
    exact (c.PostH_mono (Assertion.mask_mono (B := I) (χ := ψ)
      (fun σ => (A σ).property.2) (fun _ => id))).trans hzero
  have hsplit := c.PostH_mask_split A φ
  rwa [heq, add_zero] at hsplit

/-- Total validity compares the initial expectation with the accumulated terminal expectation. -/
def validTot (A : Assertion Store H) (p : Command Store Cell H) (B : Assertion Store H) : Prop :=
  ∀ s : CQState Store H, ENNReal.ofReal (s.expectation (A s.store)) ≤
    (Configuration.mk (some p) s).PostH B.toPositive

/-- A masked total precondition only requires checking inputs whose store satisfies the mask. -/
theorem validTot_mask_iff {A B : Assertion Store H} {p : Command Store Cell H} {φ : Store → Prop} :
    validTot (A.mask φ) p B ↔ ∀ s : CQState Store H, φ s.store →
      ENNReal.ofReal (s.expectation (A s.store)) ≤
        (Configuration.mk (some p) s).PostH B.toPositive := by
  refine ⟨fun h s hs => ?_, fun h s => ?_⟩
  · simpa only [A.mask_of_pos hs] using h s
  · by_cases hs : φ s.store
    · simpa only [A.mask_of_pos hs] using h s hs
    · simp only [A.mask_of_neg hs, CQState.expectation_zero, ENNReal.ofReal_zero, zero_le]

/-- A guarded total precondition only tests inputs for which the guard is true. -/
theorem validTot_mand_iff {A B : Assertion Store H} {p : Command Store Cell H} {b : Store → Bool} :
    validTot (A.mand b) p B ↔ ∀ s : CQState Store H, b s.store = true →
      ENNReal.ofReal (s.expectation (A s.store)) ≤
        (Configuration.mk (some p) s).PostH B.toPositive :=
  validTot_mask_iff

/-- Partial validity includes the residual mass of the run in the upper bound. -/
def validPar (A : Assertion Store H) (p : Command Store Cell H) (B : Assertion Store H) : Prop :=
  ∀ s : CQState Store H, ENNReal.ofReal (s.expectation (A s.store)) ≤
    (Configuration.mk (some p) s).PostH B.toPositive +
      (Configuration.mk (some p) s).nonterminatingMass

/-- Partial correctness that allows divergence and charges a failed address check as failure. -/
def validSafePar (A : Assertion Store H) (p : Command Store Cell H)
    (B : Assertion Store H) : Prop :=
  ∀ s : CQState Store H, ENNReal.ofReal (s.expectation (A s.store)) ≤
    (Configuration.mk (some p) s).PostH B.toPositive +
      (Configuration.mk (some p) s).divergingMass

/-- With the identity precondition and postcondition, safe partial correctness is exactly the
absence of positive mass on address faults. -/
theorem validSafePar_identity_iff (p : Command Store Cell H) :
    validSafePar Assertion.identity p Assertion.identity ↔
      ∀ s, (Configuration.mk (some p) s).addressFaultMass = 0 := by
  apply forall_congr'
  intro s
  let c := Configuration.mk (some p) s
  change ENNReal.ofReal (s.expectation 1) ≤
    c.PostH ⟨fun _ => 1, fun _ => LinearMap.isPositive_one⟩ + c.divergingMass ↔
      c.addressFaultMass = 0
  rw [s.ofReal_expectation_one, c.PostH_one]
  have he := c.terminatingMass_add_addressFaultMass_add_divergingMass
  rw [add_right_comm] at he
  have hfin : c.terminatingMass + c.divergingMass ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (le_self_add.trans he.le)
  constructor
  · intro h
    apply (ENNReal.add_right_inj hfin).mp
    rw [add_zero, he]
    exact le_antisymm h (le_self_add.trans he.le)
  · intro h
    simpa only [h, add_zero] using he.ge

/-- Total correctness implies partial correctness with failed address checks treated as errors. -/
theorem validTot.validSafePar {A B : Assertion Store H} {p : Command Store Cell H}
    (h : validTot A p B) : validSafePar A p B := fun s => (h s).trans le_self_add

/-- The two partial judgments agree for a program that never loses mass to an address fault. -/
theorem validSafePar_iff_validPar {A B : Assertion Store H} {p : Command Store Cell H}
    (h : ∀ s, (Configuration.mk (some p) s).addressFaultMass = 0) :
    validSafePar A p B ↔ validPar A p B := by
  simp only [validSafePar, validPar, Configuration.divergingMass, Configuration.nonterminatingMass,
    h, add_zero]

/-- Every totally valid triple is partially valid. -/
theorem validTot.validPar {A B : Assertion Store H} {p : Command Store Cell H}
    (h : validTot A p B) : validPar A p B := fun s => (h s).trans le_self_add

/-- Strengthen the precondition and weaken the postcondition of a totally valid triple. -/
theorem validTot_conseq {A A' B' B : Assertion Store H} {p : Command Store Cell H}
    (hA : A ≤ A') (h : validTot A' p B') (hB : B' ≤ B) : validTot A p B := fun s =>
  (ENNReal.ofReal_le_ofReal (s.expectation_mono (hA s.store))).trans <|
    (h s).trans ((Configuration.mk (some p) s).PostH_mono hB)

/-- Strengthen the precondition and weaken the postcondition of a partially valid triple. -/
theorem validPar_conseq {A A' B' B : Assertion Store H} {p : Command Store Cell H}
    (hA : A ≤ A') (h : validPar A' p B') (hB : B' ≤ B) : validPar A p B := fun s =>
  (ENNReal.ofReal_le_ofReal (s.expectation_mono (hA s.store))).trans <|
    (h s).trans (add_le_add ((Configuration.mk (some p) s).PostH_mono hB) le_rfl)

/-- Total validity of the identity triple means that all input mass terminates. -/
theorem validTot_identity_iff (p : Command Store Cell H) :
    validTot Assertion.identity p Assertion.identity ↔
      ∀ s : CQState Store H, (Configuration.mk (some p) s).terminatingMass = s.mass := by
  simp only [validTot, Assertion.toPositive, Assertion.identity, CQState.ofReal_expectation_one,
    Configuration.PostH_one]
  exact forall_congr' fun s => ⟨fun h => le_antisymm (Configuration.terminatingMass_le _) h,
    fun h => h.ge⟩

/-- Partial validity of the identity triple accounts for the whole input, including blocked mass. -/
theorem validPar_identity (p : Command Store Cell H) :
    validPar Assertion.identity p Assertion.identity := by
  intro s
  simpa only [Assertion.toPositive, Assertion.identity, CQState.ofReal_expectation_one,
    Configuration.PostH_one] using
    (Configuration.terminatingMass_add_nonterminatingMass (Configuration.mk (some p) s)).symm.le

end QuantumProgram
