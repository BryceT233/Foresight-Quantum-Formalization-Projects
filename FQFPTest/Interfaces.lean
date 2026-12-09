/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.Algebra.Word.Compatibility
import FQFP.Analysis.Normed.Algebra.ProductFormula.Data
import FQFP.CQM.Qudit.Channel.RandomUnitary
import FQFP.QuantumProgram.Circuit.CliffordT.Optimize
import FQFP.QuantumProgram.Circuit.Parametric.Optimize
import FQFP.QuantumProgram.Semantics.Cost.Oracle
import FQFP.QuantumProgram.Semantics.Output.Terminal

/-!
# Public interface regressions for circuit rewrites, observations, queries and word collection
-/

section CircuitRewrite

-- Expand X in the window [X, H] as H-Z-H, then cancel across both decomposition boundaries.
open QuantumProgram QuantumProgram.CliffordT

private abbrev H := Instruction.onWire .h (0 : Fin 1)
private abbrev X := Instruction.onWire .x (0 : Fin 1)
private abbrev Z := Instruction.onWire .z (0 : Fin 1)

private def expandX : StraightLine.ExactPairRule (Instruction.program (n := 1)) := fun g h =>
  if hit : g = X ∧ h = H then
    some ⟨[H, Z, H, H], by
      obtain ⟨rfl, rfl⟩ := hit
      have hx : denote [H, Z, H] = denote [X] := (denote_optimize [H, Z, H]).symm
      exact StraightLine.denote_replace Instruction.program hx [] [H]⟩
  else none

private def fuseSquares : StraightLine.ExactPairRule (Instruction.program (n := 1)) := fun g h =>
  if same : g = h then
    some ⟨g.squareReduction.val, by simpa only [← same] using g.squareReduction.property⟩
  else none

private def run (rule : StraightLine.ExactPairRule (Instruction.program (n := 1))) :=
  StraightLine.rewritePairs [rule] (fun _ _ => false)

private theorem denote_run (rule : StraightLine.ExactPairRule (Instruction.program (n := 1)))
    (xs : List (Instruction 1)) : denote (run rule xs) = denote xs :=
  StraightLine.denote_rewritePairs [rule] (by simp) xs

example (xs : List (Instruction 1)) : denote (run fuseSquares (run expandX xs)) = denote xs :=
  (denote_run _ _).trans (denote_run _ _)

example :
    let xs := [H, X, H]
    let expanded := run expandX xs
    let fused := run fuseSquares expanded
    expanded = [H, H, Z, H, H] ∧ fused = [Z] ∧
      (xs.length, expanded.length, fused.length) = (3, 5, 1) := ⟨rfl, rfl, rfl⟩

private abbrev cx : Instruction 2 := ⟨.cnot, Function.Embedding.refl _⟩
private abbrev controlGate (g : Gate 1) := Instruction.onWire g (0 : Fin 2)
private abbrev targetGate (g : Gate 1) := Instruction.onWire g (1 : Fin 2)

-- A control phase exposes the CNOT square. The same phase on the target blocks it.
example (g : Gate 1) (hg : g ∈ [.z, .s, .t]) :
    optimize [cx, controlGate g, cx] = [controlGate g] ∧
      optimize [cx, targetGate g, cx] = [cx, targetGate g, cx] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

example : optimize [cx, controlGate .x, cx] = [cx, controlGate .x, cx] := rfl

example :
    let reversed : Instruction 2 := ⟨.cnot, (Equiv.swap 0 1).toEmbedding⟩
    let t₀ := controlGate .t
    let t₁ := targetGate .t
    optimize [t₀, reversed, t₀] = [t₀, reversed, t₀] ∧
      optimize [t₁, reversed, t₁] = [reversed, targetGate .s] := ⟨rfl, rfl⟩

-- The four T gates fuse across the CNOT, and the two resulting S gates fuse to Z.
example :
    let t := controlGate .t
    let s := controlGate .s
    let source := [t, cx] ++ [s] ++ [t]
    let expanded := [t, cx] ++ [t, t] ++ [t]
    let result := optimize expanded
    denote result = denote source ∧ result = [cx, controlGate .z] ∧
      (source.countP (Instruction.isGate .t), result.countP (Instruction.isGate .t)) = (2, 0) := by
  dsimp only
  refine ⟨(denote_optimize _).trans (denote_replace ?_ _ _), rfl, rfl⟩
  exact (controlGate .t).squareReduction.property.symm

-- A semantic family product and a cost-certified backend rule share the same matcher.
namespace QuantumProgram.Parametric

example :
    let r := Function.Embedding.refl (Fin 1)
    let rules : List (StraightLine.ExactPairRule (Instruction.program (n := 1))) :=
      [Instruction.phaseFamily.pairRule Instruction.exactPhaseProduct,
       StraightLine.PairRule.toExact
         (Instruction.hadamardFamily.pairRule Instruction.hadamardProduct)]
    StraightLine.rewritePairs rules Instruction.canPass
      [.h r, .phaseGate .halfPi r, .phaseGate .negHalfPi r, .h r] = [] := rfl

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

end QuantumProgram.Parametric

end CircuitRewrite

open CategoryTheory MonoidalCategory Qudit QuantumProgram
open scoped ENNReal

section Dagger

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C] {H S : C}

-- A register chosen before the compatibility instance uses the same tensor and dagger.
example (r : Register H S) [MonoidalDaggerCategory C] (f : S ⟶ S) :
    (r.liftHom f)† = r.liftHom f† := r.dagger_liftHom f

end Dagger

section Processes

variable {H K L : Qudit} {ι : Type*} [Fintype ι]

example (I : Instrument H K ι) (Φ : ι → QuantumChannel K L) (i : ι) :
    (I.postprocess Φ).operation i = (Φ i).toCPMap.comp (I.operation i) := rfl

example (p : Convexity.StdSimplex ℝ ι) (U : ι → unitary (Operator H)) :
    QuantumChannel.randomUnitary p.weights p.weights_nonneg p.total_of_fintype U =
      QuantumChannel.randomUnitaryOfDistribution p U := rfl

end Processes

section Order

open TrotterError

-- Both the reversed stages and the within-stage permutation matter for these distinct weights.
private def schedule : ProductFormulaData 2 2 where
  coeff i := 2 * (i.1.val : ℝ) + i.2.val
  perm i := if i = 0 then Equiv.refl _ else Fin.revPerm

example : schedule.labeledFactors = [(0, 3), (1, 2), (1, 1), (0, 0)] := by
  norm_num [ProductFormulaData.labeledFactors, ProductFormulaData.evalIndexList,
    List.finRange_succ, List.product, schedule, Fin.revPerm]

end Order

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
        (fun τ => B (τ, i + 1)) σ := by
  exact (sameGate r U readout).wp_compile_ofList U [.inl (), .inr r] rfl B σ i

example :
    let a := sameGate r U readout
    (a.compile U).AvoidsRegister (fun _ => S) (fun _ => {i | i ∉ a.circuit.support}) :=
  (sameGate r U readout).compileRegister U |>.avoidsOutsideSupport

end Queries

open FQFP

example : WordTable.collapse ([([true], 1), ([false], 2), ([true], -1)] :
    WordTable.Table Bool) = [([true], 0), ([false], 2)] := by decide
