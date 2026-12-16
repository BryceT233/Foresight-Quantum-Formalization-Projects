/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

import FQFP.Algebra.Word.Compatibility
import FQFP.Analysis.Normed.Algebra.BCH.Commutator
import FQFP.Analysis.Normed.Algebra.ExponentialListSeries
import FQFP.Analysis.Normed.Algebra.ProductFormula.ErrorTypes
import FQFP.Analysis.Normed.Algebra.ProductFormula.StepSelection
import FQFP.CategoryTheory.Category.RelCat.Biproducts
import FQFP.CategoryTheory.Monoidal.Measurement
import FQFP.CQM.Qudit.Biproducts
import FQFP.CQM.Qudit.Channel.RandomUnitary
import FQFP.CQM.Qudit.HilbCat
import FQFP.CQM.RelCat.Teleportation
import FQFP.QuantumProgram.Circuit.CliffordT.Optimize
import FQFP.QuantumProgram.Circuit.Parametric.Optimize
import FQFP.QuantumProgram.Logic.Source.Initialization
import FQFP.QuantumProgram.Semantics.Cost.Oracle
import FQFP.QuantumProgram.Semantics.Output.Terminal

/-!
# Public interface regressions

These examples cover exponential and logarithmic series, product formulas, circuit rewrites,
source derivations, observations, queries and word collection.
-/

section ExponentialAndLogarithm

open NormedSpace

-- A scalar field beyond the rational and real specializations.
example : (logSeries ℂ ℂ).radius = 1 :=
  FQFP.logSeries_radius_eq_one_of_normedAlgebra

-- Positive-order tails, ordered products and the inverse identities work without NormOneClass.
variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]

example : 1 ≤ (logSeries ℚ A).radius := FQFP.one_le_logSeries_radius

-- Neither the scalar bound nor absolute summability requires completeness.
example (l : List A) {n : ℕ} (hn : 0 < n) :
    ‖FQFP.expListTerm l n‖ ≤ (l.map norm).sum ^ n / n.factorial :=
  FQFP.norm_expListTerm_le_of_pos l hn

example (l : List A) : Summable fun i => ‖FQFP.expListTerm l i‖ :=
  FQFP.summable_norm_expListTerm l

variable [CompleteSpace A]

example (x : A) (n : ℕ) (hn : 0 < n) :
    ‖exp x - ∑ i ∈ Finset.range n, (i.factorial : ℚ)⁻¹ • x ^ i‖ ≤
      Real.exp ‖x‖ - ∑ i ∈ Finset.range n, ‖x‖ ^ i / i.factorial :=
  FQFP.norm_exp_sub_sum_le_of_pos x hn

example (l : List A) : ‖(l.map exp).prod - 1‖ ≤ Real.exp (l.map norm).sum - 1 :=
  FQFP.norm_prod_exp_sub_one_le l

example (l : List A) : HasSum (FQFP.expListTerm l) (l.map exp).prod :=
  FQFP.hasSum_expListTerm l

example (l : List A) {n : ℕ} (hn : 0 < n) :
    ‖(l.map exp).prod - ∑ i ∈ Finset.range n, FQFP.expListTerm l i‖ ≤
      Real.exp (l.map norm).sum - ∑ i ∈ Finset.range n, (l.map norm).sum ^ i / i.factorial :=
  FQFP.norm_prod_exp_sub_sum_le_of_pos l hn

example (x : A) (hx : ‖x‖ < 1) : exp (log (1 + x)) = 1 + x :=
  FQFP.exp_log_one_add x hx

example (y : A) (hy : ‖y - 1‖ < 1) : exp (log y) = y :=
  FQFP.exp_log hy

example (x : A) (hx : ‖x‖ < Real.log 2) : log (exp x) = x :=
  FQFP.log_exp_of_norm_lt x hx

example (a b : A) (h : ‖a‖ + ‖b‖ < Real.log 2) :
    exp (FQFP.BCH.bch a b) = exp a * exp b :=
  FQFP.BCH.exp_bch a b h

example (a b : A) (h : ‖a‖ + ‖b‖ < Real.log 2) :
    ‖FQFP.BCH.bch a b - (a + b) - (2 : ℚ)⁻¹ • (a * b - b * a)‖ ≤
      10 * (‖a‖ + ‖b‖) ^ 3 / (2 - Real.exp (‖a‖ + ‖b‖)) :=
  FQFP.BCH.norm_bch_sub_add_sub_bracket_le a b h

end ExponentialAndLogarithm

namespace QuantumProgram.CliffordT

example {n : ℕ} (gs : List (Instruction n)) : optimize (optimize gs) = optimize gs :=
  optimize_idempotent gs

example {n : ℕ} (gs : List (Instruction n)) :
    StraightLine.RefinesCost Instruction.program (Instruction.isGate .t) (optimize gs) gs :=
  optimize_spec gs

end QuantumProgram.CliffordT

namespace QuantumProgram.Parametric

-- A full Hamiltonian turn retains its minus sign even after optimization.
example (r : Fin 1 ↪ Fin n) : denote (optimize (rotationZ r (2 * Real.pi))) = -1 := by
  have hp : (Instruction.phase (2 * Real.pi) r).program.toOperator = 1 := by
    change StraightLine.singleSiteLift (fun _ => Qudit.Qubit) r
      (Qudit.Qubit.phaseShift (2 * Real.pi)) = 1
    rw [two_mul, ← Qudit.Qubit.phaseShift_mul, Qudit.Qubit.phaseShift_pi,
      Qudit.Qubit.pauliZ_mul_self, map_one]
  rw [denote_optimize]
  simp [rotationZ, denote, StraightLine.denote_pair, hp, toOperator_globalPhase,
    show 2 * Real.pi / 2 = Real.pi by ring, neg_mul, Complex.exp_neg]

example {n : ℕ} (rules : PairRules n) (xs : List (Instruction n)) :
    optimize (optimize xs rules) rules = optimize xs rules := optimize_idempotent xs rules

example {n : ℕ} (rules : PairRules n) (xs : List (Instruction n)) :
    StraightLine.RefinesCost Instruction.program Instruction.isCnot (optimize xs rules) xs :=
  optimize_spec xs

-- A module client can use the optimizer without unfolding its search or sorting procedure.
example {n : ℕ} (xs : List (Instruction n)) :
    denote (optimize xs) = denote xs ∧ (optimize xs).length ≤ xs.length ∧
      cnotCount (optimize xs) ≤ cnotCount xs :=
  ⟨denote_optimize xs, length_optimize_le xs, cnotCount_optimize_le xs⟩

end QuantumProgram.Parametric

open CategoryTheory MonoidalCategory Qudit QuantumProgram
open scoped ENNReal

section SourceInitialization

variable {S Cell : Type*} {H : Qudit} {n : ℕ} {D : Fin n → Qudit}

-- Only the visited branch needs to preserve the parameter, even when visited twice.
example (body : Bool → Command S Cell H) (read : S → ℕ) :
    (Command.forList [true, true] body).PreservesParameters read ↔
      (body true).PreservesParameters read := by
  rw [Command.forList_preservesParameters_iff]
  simp

-- A repeated visit resets a selected site just once in the block precondition.
example (τ : (j : Fin n) → Density (D j)) (A : SourceAssertion S (tensorMemory D))
    (s : S → Finset (Fin n)) (i : Fin n) :
    let B := A.initializePre τ (fun σ => s σ ∩ {i})
    let p := Command.initializeSelected τ s [i, i]
    validPar B.toAssn p A.toAssn ∧ validTot B.toAssn p A.toAssn := by
  obtain ⟨hp, ht⟩ := initializeSelected_derivations τ A s [i, i]
  simpa [SourceAssertion.toAssn] using And.intro hp.sound ht.sound

end SourceInitialization

section Dagger

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C] {H S : C}

-- A register chosen before the compatibility instance uses the same tensor and dagger.
example (r : Register H S) [MonoidalDaggerCategory C] (f : S ⟶ S) :
    (r.liftHom f)† = r.liftHom f† := r.dagger_liftHom f

-- Normalization needs no chosen biproduct, even for outcomes in a larger universe.
example [Preadditive C] {ι : Type*} [Fintype ι] (x : ι → Effect H)
    (hc : Effect.Complete x) (hd : Effect.Disjoint x) (a : State H)
    [DaggerCategory.IsIsometry a] : ∑ i, probability a (x i) = 1 :=
  Effect.sum_probability_eq_one_of_complete_disjoint x hc hd a

end Dagger

section RelationalMeasurement

open CategoryTheory.RelCat

-- Each input enables exactly one Bell outcome.
example (a b : bit) : ∃! i, (a, b) ∈ effectSet (bitBellEffects i) := by
  simp only [mem_bitBellEffects_iff]
  exact ⟨_, rfl, fun _ h ↦ h.symm⟩

-- Even two identical full effects normalize in the Boolean scalar model.
example {X : Type*} (a : State (C := RelCat) X) [DaggerCategory.IsIsometry a] :
    ∑ _ : Fin 2, probability a (effectEquivSet.symm Set.univ) = 1 := by
  refine sum_probability_eq_one_of_cover (fun _ : Fin 2 ↦ effectEquivSet.symm Set.univ) ?_ a
  exact (complete_iff_cover _).mpr fun _ ↦ ⟨0, Set.mem_univ _⟩

end RelationalMeasurement

section HilbertSpaces

variable {H K : Qudit}

-- A continuous map between the embedded spaces has a unique linear representative.
example (g : toHilbCat.obj H ⟶ toHilbCat.obj K) : ∃! f : H ⟶ K, toHilbCat.map f = g :=
  ⟨toHilbCat.preimage g, toHilbCat.map_preimage g,
    fun _ h ↦ toHilbCat.map_injective (h.trans (toHilbCat.map_preimage g).symm)⟩

example (f : H ⟶ K) (y : K.state) : (toHilbCat.map f)† y = f† y := by
  rw [← toHilbCat_map_dagger, toHilbCat_map_apply]

example (H : Qudit) : toHilbCat.essImage (toHilbCat.obj H) :=
  (toHilbCat_essImage_iff _).2 inferInstance

end HilbertSpaces

section Biproducts

open CategoryTheory.Limits

example : HasZeroObject Qudit := inferInstance
example : HasZeroObject RelCat.{1} := inferInstance
example : HasBinaryBiproducts Qudit := inferInstance
example : HasBinaryBiproducts RelCat.{1} := inferInstance

end Biproducts

section Processes

variable {H K L : Qudit} {ι : Type*} [Fintype ι]

example (I : Instrument H K ι) (Φ : ι → QuantumChannel K L) (i : ι) :
    (I.postprocess Φ).operation i = (Φ i).toCPMap.comp (I.operation i) := rfl

example (p : Convexity.StdSimplex ℝ ι) (U : ι → unitary (Operator H)) :
    QuantumChannel.randomUnitary p.weights p.weights_nonneg p.total_of_fintype U =
      QuantumChannel.randomUnitaryOfDistribution p U := rfl

end Processes

section ProductFormula

open TrotterError

-- A real Banach algebra does not need an additional rational algebra instance.
example {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {s n : ℕ} (P : ProductFormulaData s n) (H : Fin n → A) :
    Continuous (fun t => P.eval H t) := TrotterError.continuous_eval P H

example {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (H : ℝ → A) (hc : Continuous H) (a b : ℝ) :
    HasDerivAt (timeOrderedExp H a) (H b * timeOrderedExp H a b) b :=
  timeOrderedExp_hasDerivAt H hc a b

open scoped RealScalar in
example {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
    {s n : ℕ} (P : ProductFormulaData s n) (H : Fin n → A) (t : ℝ) :
    HasDerivAt (P.eval H) (evalDeriv P H t) t := eval_hasDerivAt P H t

-- Both the reversed stages and the within-stage permutation matter for these distinct weights.
private def schedule : ProductFormulaData 2 2 where
  coeff i := 2 * (i.1.val : ℝ) + i.2.val
  perm i := if i = 0 then Equiv.refl _ else Fin.revPerm

example : schedule.labeledFactors = [(0, 3), (1, 2), (1, 1), (0, 0)] := by
  norm_num [ProductFormulaData.labeledFactors, ProductFormulaData.evalIndexList,
    List.finRange_succ, List.product, schedule, Fin.revPerm]

-- Rounding gives the least positive step count even when the time or coefficient is zero.
example {x u ε : ℝ} {p r : ℕ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hε : 0 < ε) (hp : 0 < p) :
    max 1 ⌈x * rootRate u ε p⌉₊ ≤ r ↔ 0 < r ∧ x ^ p * u / (r : ℝ) ^ p ≤ ε := by
  rw [max_le_iff, Nat.ceil_le]
  exact and_congr_right fun hr ↦ mul_rootRate_le_iff hx hu hε (Nat.cast_pos.mpr hr) hp

end ProductFormula

section Observation

variable {Store Cell : Type*} {H : Qudit}

example (c : Configuration Store Cell H) (B : Assertion Store H) :
    c.PostH B.toPositive ≤ c.state.mass := by
  fail_if_success have _ := c.PostH (fun _ => -(1 : Operator H))
  exact c.PostH_le_mass B

end Observation

section Queries

variable {Store : Type*} {S : Qudit} {n k : ℕ} (r : Fin k ↪ Fin n)
  (U : UnitaryProgram (tensorCopies S k))
  {Measurement : {w : ℕ} → (Fin w ↪ Fin n) → ℕ → Type*}
  (readout : ∀ {w m : ℕ} (wires : Fin w ↪ Fin n), Measurement wires m →
    RegisterReadout Store (fun _ => S) wires m)

-- Both instructions apply exactly U to the same wires. Only the tagged call increments the counter.
private def sameGate : OracleAlgorithm Store Unit S k (fun _ => ⟨k, r⟩) Measurement where
  localGate _ := U
  readout := readout
  circuit := .ofList [.inl (), .inr r]

example (B : Assertion (Store × ℕ) (tensorCopies S n)) (σ : Store) (i : ℕ) :
    let a := sameGate r U readout
    wp (a.compile U) B (σ, i) =
      wp (a.circuit.compile (D := fun _ => S) (a.interpretGate U) a.readout)
        (fun τ => B (τ, i + 1)) σ :=
  (sameGate r U readout).wp_compile_ofList U [.inl (), .inr r] rfl B σ i

example :
    let a := sameGate r U readout
    (a.compile U).AvoidsRegister (fun _ => S) (fun _ => {i | i ∉ a.circuit.support}) :=
  (sameGate r U readout).compileRegister U |>.avoidsOutsideSupport

end Queries

open FQFP

example : WordTable.collapse ([([true], 1), ([false], 2), ([true], -1)] :
    WordTable.Table Bool) = [([true], 0), ([false], 2)] := by decide
