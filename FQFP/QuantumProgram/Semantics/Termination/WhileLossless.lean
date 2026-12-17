/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

/-
google-deepmind/formal-quantum-computation @ 489edc7039aa4cdded53724b39ea90e33d2c88b4
QuantumComputation/QuantumHoareLogic/WP.lean: whileActiveWP.
QuantumComputation/QuantumHoareLogic/ResourceCounting/Loops.lean: activeIter, expectedIterations,
expect_whileActiveWP, antitone_trace_activeIter, expectedIterations_eq_sum,
trace_eq_whileRec_add_activeIter, trace_qWhile_of_tendsto_zero,
trace_qWhile_of_expectedIterations_ne_top and Lossless.qWhile.
Here the active trace is summed over terminal histories of each body invocation.

Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Logic/AlmostSure.lean: validTot_while_ast, specialized to the identity invariant.
Copyright 2026 Qedia contributors.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Semantics.Termination.Lossless
public import FQFP.QuantumProgram.Logic.Iteration.AlmostSure
public import FQFP.QuantumProgram.Semantics.Execution.While

/-!
# Losslessness of unbounded loops

`whileActiveMass b p n s` is the trace entering the body for the `(n + 1)`st time.
If the body returns the full trace on guarded inputs, this mass and the trace collected
in at most `n + 1` guard tests partition the input. The limiting active mass then measures
nontermination. A uniform one-step contraction also gives losslessness directly by the
almost-sure termination rule.
-/

@[expose] public section

open Filter Qudit
open scoped ENNReal NNReal Topology

namespace QuantumProgram

variable {Store Cell : Type*} {H : Qudit} (b : Store → Bool) (p : Command Store Cell H)

/-- Input mass entering the body for the `(n + 1)`st time, after `n` completed iterations. -/
noncomputable def whileActiveMass : ℕ → CQState Store H → ℝ≥0∞ :=
  whileEntryWeight b p fun t => t.mass

/-- The first entry carries all of the input trace if the guard is true. -/
theorem whileActiveMass_zero (s : CQState Store H) :
    whileActiveMass b p 0 s = if b s.store then (s.mass : ℝ≥0∞) else 0 := rfl

/-- A later entry is counted by pulling its mass back through one guarded body execution. -/
theorem whileActiveMass_succ (n : ℕ) (s : CQState Store H) :
    whileActiveMass b p (n + 1) s =
      if b s.store then p.outputWeight (whileActiveMass b p n) s else 0 := rfl

/-- Weighting the trace by a constant scales the mass entering a given iteration. -/
theorem whileEntryWeight_const_mul_mass (a : ℝ≥0∞) (n : ℕ) (s : CQState Store H) :
    whileEntryWeight b p (fun t => a * t.mass) n s = a * whileActiveMass b p n s :=
  whileEntryWeight_const_mul b p a (fun t => t.mass) n s

/-- Sum of body-entry masses, equal to the expected iteration count on a unit-trace input. -/
noncomputable def expectedIterations (s : CQState Store H) : ℝ≥0∞ :=
  whileTotalEntryWeight b p (fun t => t.mass) s

/-- A constant charge per unit of trace sums to that charge times the weighted iteration count. -/
theorem whileTotalEntryWeight_const_mul_mass (a : ℝ≥0∞) (s : CQState Store H) :
    whileTotalEntryWeight b p (fun t => a * t.mass) s = a * expectedIterations b p s :=
  whileTotalEntryWeight_const_mul b p a (fun t => t.mass) s

/-- The effect testing entry into iteration `n + 1`, pulled back to the initial store. -/
noncomputable def whileActivePre : ℕ → Assertion Store H
  | 0 => Assertion.identity.mand b
  | n + 1 => (wp p (whileActivePre n)).mand b

private theorem whileWpStep_zero (A : Assertion Store H) :
    whileWpStep b p Assertion.zero A = (wp p A).mand b := by
  funext σ
  cases h : b σ <;> simp [whileWpStep, Assertion.mand, Assertion.mask, Assertion.zero, h]

/-- Entry effects iterate the guard step with zero exit effect from the guarded identity. -/
theorem whileActivePre_eq_iterate (n : ℕ) :
    whileActivePre b p n =
      (whileWpStep b p Assertion.zero)^[n] (Assertion.identity.mand b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', whileWpStep_zero, ← ih, whileActivePre]

/-- Backward evaluation of the entry effect counts exactly the histories entering that iteration. -/
theorem expectation_whileActivePre (n : ℕ) (s : CQState Store H) :
    ENNReal.ofReal (s.expectation (whileActivePre b p n s.store)) = whileActiveMass b p n s := by
  induction n generalizing s with
  | zero =>
    cases hb : b s.store <;> simp [whileActivePre, whileActiveMass_zero, hb,
      Assertion.mand_of_true, Assertion.mand_of_false, Assertion.identity,
      CQState.expectation_one, CQState.expectation_zero]
  | succ n ih =>
    rw [whileActivePre, whileActiveMass_succ]
    cases hb : b s.store with
    | false => simp [Assertion.mand_of_false _ hb, CQState.expectation_zero]
    | true =>
      rw [Assertion.mand_of_true _ hb, expectation_wp,
        ← p.outputWeight_expectation s (whileActivePre b p n).isPositive]
      simp only [ite_true, ih]

/-- The trace reaching any single iteration is bounded by the input trace. -/
theorem whileActiveMass_le_mass (n : ℕ) (s : CQState Store H) :
    whileActiveMass b p n s ≤ s.mass := by
  rw [← expectation_whileActivePre]
  exact s.ofReal_expectation_le_mass ((whileActivePre b p n s.store).property.2)

/-- Entering a later iteration is a stronger test in the pointwise Löwner order. -/
theorem antitone_whileActivePre : Antitone (whileActivePre b p) := by
  rw [funext (whileActivePre_eq_iterate b p)]
  apply (whileWpStep b p Assertion.zero).monotone.antitone_iterate_of_map_le
  rw [whileWpStep_zero]
  exact Assertion.mask_mono (wp p (Assertion.identity.mand b)).le_identity (fun _ => id)

/-- The mass entering successive iterations decreases, including for bodies that lose trace. -/
theorem antitone_whileActiveMass (s : CQState Store H) :
    Antitone fun n => whileActiveMass b p n s := by
  intro i j hij
  simpa only [expectation_whileActivePre] using
    ENNReal.ofReal_le_ofReal (s.expectation_mono (antitone_whileActivePre b p hij s.store))

/-- If no mass enters iteration `k + 1`, the first `k` entries give the entire expected count. -/
theorem expectedIterations_eq_sum_of_whileActiveMass_eq_zero {s : CQState Store H} {k : ℕ}
    (h : whileActiveMass b p k s = 0) :
    expectedIterations b p s = ∑ i ∈ Finset.range k, whileActiveMass b p i s := by
  apply tsum_eq_sum
  intro n hn
  exact nonpos_iff_eq_zero.mp ((antitone_whileActiveMass b p s (by simpa using hn)).trans_eq h)

/-- Total validity for the guarded identity means full trace return on every guarded input. -/
theorem validTot_mand_identity_iff :
    validTot (Assertion.identity.mand b) p Assertion.identity ↔
      ∀ s : CQState Store H, b s.store = true →
        (Configuration.mk (some p) s).terminatingMass = s.mass := by
  simp only [validTot_mand_iff, Assertion.identity, CQState.ofReal_expectation_one,
    Assertion.toPositive, Configuration.PostH_one]
  exact forall_congr' fun s => forall_congr' fun _ =>
    ⟨fun h => le_antisymm (Configuration.terminatingMass_le _) h, fun h => h.ge⟩

variable {b p}

/-- A uniform contraction of the guarded trace suffices for losslessness when the body
returns all mass on inputs that enter it. -/
theorem lossless_whileDo_of_contraction {a : ℝ≥0} (ha : a < 1)
    (hbody : validTot (Assertion.identity.mand b) p Assertion.identity)
    (hc : LoopBodyContraction b p Assertion.identity a) : Lossless (.whileDo b p) :=
  (validTot_identity_iff _).mp <| validTot_conseq le_rfl
    (validTot_while_of_contraction ha hbody hc) (Assertion.identity.mandNot b).le_identity

/-- At each guard budget the trace already exited and the trace entering the next iteration
account for all input mass, provided each guarded body invocation is lossless. -/
theorem expectation_whileWpApprox_add_whileActiveMass
    (hbody : validTot (Assertion.identity.mand b) p Assertion.identity)
    (n : ℕ) (s : CQState Store H) :
    ENNReal.ofReal (s.expectation (whileWpApprox b p Assertion.identity (n + 1) s.store).val) +
      whileActiveMass b p n s = s.mass := by
  induction n generalizing s with
  | zero =>
    rw [whileWpApprox_succ_apply]
    cases hb : b s.store <;>
      simp [whileWpApprox, whileActiveMass_zero, hb, Assertion.zero,
        Assertion.identity, CQState.expectation_zero, CQState.expectation_one]
  | succ n ih =>
    rw [whileWpApprox_succ_apply, whileActiveMass_succ]
    cases hb : b s.store with
    | false => simp [Assertion.identity, CQState.expectation_one]
    | true =>
      let A := whileWpApprox b p Assertion.identity (n + 1)
      simp only [ite_true]
      rw [expectation_wp, ← p.outputWeight_expectation s A.isPositive, ← p.outputWeight_add,
        funext ih, p.outputWeight_mass]
      exact (validTot_mand_identity_iff b p).mp hbody s hb

/-- The mass entering later iterations converges to the residual mass of the loop. -/
theorem tendsto_whileActiveMass (hbody : validTot (Assertion.identity.mand b) p Assertion.identity)
    (s : CQState Store H) :
    Tendsto (fun n => whileActiveMass b p n s) atTop
      (𝓝 (Configuration.mk (some (.whileDo b p)) s).nonterminatingMass) := by
  have ht := (tendsto_expectation_whileWpApprox b p Assertion.identity s).comp
    (tendsto_add_atTop_nat 1)
  have he (n : ℕ) := ENNReal.sub_eq_of_eq_add_rev ENNReal.ofReal_ne_top
    (expectation_whileWpApprox_add_whileActiveMass hbody n s).symm
  simpa only [Function.comp_def, he, Assertion.toPositive, Assertion.identity,
    Configuration.PostH_one,
    Configuration.nonterminatingMass] using
    ENNReal.Tendsto.sub (tendsto_const_nhds (x := (s.mass : ℝ≥0∞))) ht (Or.inl ENNReal.coe_ne_top)

/-- For a single input, the loop returns its full trace exactly when the active tail vanishes. -/
theorem terminatingMass_whileDo_eq_iff
    (hbody : validTot (Assertion.identity.mand b) p Assertion.identity) (s : CQState Store H) :
    (Configuration.mk (some (.whileDo b p)) s).terminatingMass = s.mass ↔
      Tendsto (fun n => whileActiveMass b p n s) atTop (𝓝 0) := by
  rw [← Configuration.nonterminatingMass_eq_zero_iff]
  have ht := tendsto_whileActiveMass hbody s
  exact ⟨fun h => h ▸ ht, tendsto_nhds_unique ht⟩

/-- A loop is lossless exactly when its body preserves trace on guarded inputs and the
mass entering later iterations tends to zero on every input. -/
theorem lossless_whileDo_iff :
    Lossless (.whileDo b p) ↔ validTot (Assertion.identity.mand b) p Assertion.identity ∧
      ∀ s : CQState Store H, Tendsto (fun n => whileActiveMass b p n s) atTop (𝓝 0) := by
  constructor
  · intro h
    have hw := lossless_iff_wp_identity.mp h
    have hbody : validTot (Assertion.identity.mand b) p Assertion.identity :=
      validTot_iff_le_wp.mpr <| Assertion.mask_le_iff.mpr fun σ hb => by
        simpa only [hw, ite_eq_left hb] using (wp_whileDo b p Assertion.identity σ).le
    exact ⟨hbody, fun s => (terminatingMass_whileDo_eq_iff hbody s).mp (h s)⟩
  · exact fun ⟨hbody, ht⟩ s => (terminatingMass_whileDo_eq_iff hbody s).mpr (ht s)

/-- An input with finite expected entry count returns all its trace when guarded bodies do. -/
theorem terminatingMass_whileDo_eq_of_expectedIterations_ne_top
    (hbody : validTot (Assertion.identity.mand b) p Assertion.identity) {s : CQState Store H}
    (h : expectedIterations b p s ≠ ∞) :
    (Configuration.mk (some (.whileDo b p)) s).terminatingMass = s.mass :=
  (terminatingMass_whileDo_eq_iff hbody s).mpr (ENNReal.tendsto_atTop_zero_of_tsum_ne_top h)

/-- Finite expected iteration count on every input suffices for a loop to be lossless. -/
theorem lossless_whileDo_of_expectedIterations_ne_top
    (hbody : validTot (Assertion.identity.mand b) p Assertion.identity)
    (h : ∀ s : CQState Store H, expectedIterations b p s ≠ ∞) : Lossless (.whileDo b p) :=
  fun s => terminatingMass_whileDo_eq_of_expectedIterations_ne_top hbody (h s)

/-- A lossless body and finite expected iteration counts give a lossless loop. -/
theorem Lossless.whileDo (hp : Lossless p)
    (h : ∀ s : CQState Store H, expectedIterations b p s ≠ ∞) : Lossless (.whileDo b p) :=
  lossless_whileDo_of_expectedIterations_ne_top ((validTot_mand_identity_iff b p).mpr
    fun s _ => hp s) h

end QuantumProgram
