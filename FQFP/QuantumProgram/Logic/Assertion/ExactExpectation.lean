/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for exact post-expectations from complementary effects.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Logic/ExactExpectation.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Semantics.Approximation
public import FQFP.QuantumProgram.Logic.PrimitiveRules

/-!
# Exact expectations from complementary effects

An effect and its complement partition the trace at each terminal occurrence. Total triples
for both tests therefore determine the post-expectation on every weighted input.
-/

@[expose] public section

open Qudit
open scoped ENNReal

namespace QuantumProgram

variable {Store Cell : Type*} {H : Qudit}

/-- The effect complementary to an assertion at each store. -/
noncomputable def Assertion.compl (A : Assertion Store H) : Assertion Store H := fun σ =>
  ⟨1 - (A σ : Operator H), sub_nonneg.mpr (A σ).property.2, sub_le_self _ (A σ).property.1⟩

/-- Complementing twice recovers the original effect. -/
@[simp] theorem Assertion.compl_compl (A : Assertion Store H) : A.compl.compl = A :=
  funext fun σ => Subtype.ext (sub_sub_cancel 1 (A σ : Operator H))

/-- Complementation reverses the pointwise Löwner order. -/
theorem Assertion.antitone_compl : Antitone (Assertion.compl (Store := Store) (H := H)) :=
  fun _ _ h σ => sub_le_sub_left (show (_ : Operator H) ≤ _ from h σ) 1

/-- An effect and its complement sum to the identity at each store. -/
theorem Assertion.add_compl_apply (A : Assertion Store H) (σ : Store) :
    (A σ : Operator H) + (A.compl σ : Operator H) = 1 := by
  simp [Assertion.compl]

/-- The two complementary expectations sum to the input trace. -/
theorem CQState.expectation_add_compl (s : CQState Store H) (A : Assertion Store H) :
    s.expectation (A s.store) + s.expectation (A.compl s.store) = s.mass := by
  rw [← s.expectation_add, A.add_compl_apply, s.expectation_one]

/-- Complementary branch weights partition the trace in the extended nonnegative reals. -/
theorem CQState.ofReal_expectation_add_compl (s : CQState Store H) (A : Assertion Store H) :
    ENNReal.ofReal (s.expectation (A s.store)) + ENNReal.ofReal (s.expectation (A.compl s.store)) =
      s.mass := by
  rw [← ENNReal.ofReal_add (s.expectation_nonneg (A.isPositive _))
    (s.expectation_nonneg (A.compl.isPositive _)), s.expectation_add_compl,
    ENNReal.ofReal_coe_nnreal]

/-- Complementary post-expectations collect exactly the terminating trace. -/
theorem Configuration.PostH_add_PostH_compl (c : Configuration Store Cell H)
    (A : Assertion Store H) :
    c.PostH A.toPositive + c.PostH (A.compl).toPositive = c.terminatingMass := by
  simp only [← c.PostH_add A.isPositive A.compl.isPositive, A.add_compl_apply, c.PostH_one]

/-- Complementary total triples determine the post-expectation exactly. -/
theorem PostH_eq_of_complement {A B : Assertion Store H} {p : Command Store Cell H}
    (h : validTot A p B) (hc : validTot A.compl p B.compl) (s : CQState Store H) :
    (Configuration.mk (some p) s).PostH B.toPositive =
      ENNReal.ofReal (s.expectation (A s.store)) := by
  let c := Configuration.mk (some p) s
  apply le_antisymm _ (h s)
  have hfin := ENNReal.ofReal_ne_top (r := s.expectation (A.compl s.store))
  apply ENNReal.le_of_add_le_add_right hfin
  exact (add_le_add le_rfl (hc s)).trans <| (c.PostH_add_PostH_compl B).le.trans <|
    c.terminatingMass_le.trans_eq (s.ofReal_expectation_add_compl A).symm

/-- The Heisenberg precondition of a trace-preserving channel preserves complements. -/
theorem Assertion.channelPre_compl (A : Assertion Store H) (f : Store → QuantumChannel H H) :
    A.compl.channelPre f = (A.channelPre f).compl := by
  funext σ
  apply Subtype.ext
  change (f σ).toCPMap.dual.toSuperoperator (1 - (A σ : Operator H)) = 1 - _
  rw [map_sub, (f σ).dual_one]
  rfl

end QuantumProgram
