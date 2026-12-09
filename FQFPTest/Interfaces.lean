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

-- All three diagonal gates commute on the control.
example (g : Gate 1) (hg : g ∈ [.z, .s, .t]) :
    optimize [cx, controlGate g, cx] = [controlGate g] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> rfl

-- On the target, Z spreads to the control, while S and T block the CNOT search.
private theorem pair_eq_onWire {n : ℕ} (p : Gate 1) (r : Fin 2 ↪ Fin n) :
    [Instruction.mk p (Parametric.controlWire r), Instruction.mk p (Parametric.targetWire r)] =
      [Instruction.onWire p (r 0), Instruction.onWire p (r 1)] := by
  have place (w : Fin 1 ↪ Fin n) : Instruction.mk p w = Instruction.onWire p (w 0) := by
    apply congrArg (Instruction.mk p)
    ext i
    fin_cases i
    rfl
  rw [place (Parametric.controlWire r), place (Parametric.targetWire r)]
  rfl

example : optimize [cx, targetGate .z, cx] = [controlGate .z, targetGate .z] := by
  exact pair_eq_onWire .z cx.wires

example (g : Gate 1) (hg : g ∈ [.s, .t]) :
    optimize [cx, targetGate g, cx] = [cx, targetGate g, cx] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> rfl

example :
    let rev : Instruction 2 := ⟨.cnot, (Equiv.swap 0 1).toEmbedding⟩
    optimize [rev, controlGate .z, rev] = [targetGate .z, controlGate .z] ∧
      optimize [cx, targetGate .z, rev] = [cx, targetGate .z, rev] := by
  refine ⟨?_, rfl⟩
  exact pair_eq_onWire .z (Equiv.swap 0 1).toEmbedding

-- Square fusion exposes a triple for the next round within the same call.
example : optimize [cx, targetGate .s, targetGate .s, cx] =
    [controlGate .z, targetGate .z] := by
  exact pair_eq_onWire .z cx.wires

example :
    let y := Instruction.onWire .y (0 : Fin 1)
    optimize [H, X, y, y, H] = [Z] := rfl

example : optimize [cx, controlGate .x, cx] = [controlGate .x, targetGate .x] :=
  pair_eq_onWire .x cx.wires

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

-- Seven instructions reduce to six, including the scalar phase, for every real parameter.
private abbrev leftWire : Fin 1 ↪ Fin 2 := Fin.castSuccEmb
private abbrev rightWire : Fin 1 ↪ Fin 2 := Fin.succEmb 1

private def eulerInput (r : Fin 1 ↪ Fin 2) (θ : ℝ) : List (Instruction 2) :=
  [.h r, .phase θ r, .h r, .phaseGate .halfPi r, .h r, .phaseGate .negHalfPi r]

example (φ θ : ℝ) :
    let start := (EulerWord.nil.scalar (.radians φ)).hadamard.phase (.radians θ)
    let w := (start.hadamard.phase .halfPi).hadamard.phase .negHalfPi
    optimize (.globalPhase φ :: eulerInput leftWire θ) = w.synthesize leftWire := rfl

-- The three zero-angle phases are ordinary real parameters. The Euler output still acts as −I.
example :
    let h := Instruction.h leftWire
    let p := Instruction.phase 0 leftWire
    let xs := [Instruction.globalPhase Real.pi, h, p, h, p, h, p, h]
    (optimize xs).length = 6 ∧ denote (optimize xs) = -1 := by
  refine ⟨rfl, ?_⟩
  rw [denote_optimize]
  have zero : (Instruction.phase 0 leftWire).program.toOperator = 1 := by
    change StraightLine.singleSiteLift (fun _ => Qudit.Qubit) leftWire (Qudit.Qubit.phaseShift 0) = 1
    rw [Qudit.Qubit.phaseShift_zero, map_one]
  simp only [StraightLine.denote_cons, StraightLine.denote_nil, one_mul, mul_one, zero,
    hadamard_mul_self, toOperator_globalPhase, Complex.exp_pi_mul_I, neg_one_smul]

-- Even inside a longer circuit, a six-gate tie keeps its original angles and instruction order.
example (θ : ℝ) :
    let xs := eulerInput leftWire θ ++ [.h rightWire]
    resynthesizeEuler xs = xs := rfl

-- A CNOT closes the pending run. Both neighboring runs are reduced independently.
example (φ θ : ℝ) :
    let xs := .globalPhase φ :: eulerInput leftWire θ
    let ys := .globalPhase φ :: eulerInput rightWire θ
    let cx := Instruction.cnot (Function.Embedding.refl (Fin 2))
    resynthesizeEuler (xs ++ cx :: ys) = resynthesizeEuler xs ++ cx :: resynthesizeEuler ys := rfl

end QuantumProgram.Parametric

end CircuitRewrite

namespace QuantumProgram.Parametric

private abbrev edge : Fin 2 ↪ Fin 3 := Fin.castSuccEmb
private abbrev spare : Fin 1 ↪ Fin 3 := ⟨fun _ => 2, Function.injective_of_subsingleton _⟩

-- Real angles retain the same representation through a parameterized circuit builder.
private def realPhase (a : ℝ) : Instruction 3 := .phase a spare

-- A single symbolic full turn disappears and exposes the two surrounding Hadamards.
example :
    let zero := Instruction.phaseGate (.sum .halfPi .negHalfPi) spare
    optimize [zero] = [] ∧ optimize [.h spare, zero, .h spare] = [] := ⟨rfl, rfl⟩

-- Two target quarter turns first fuse into Z, exposing the conjugation in the same scan.
example :
    let s := Instruction.phaseGate .halfPi (targetWire edge)
    let z := Instruction.phaseGate (.sum .halfPi .halfPi)
    optimize [.cnot edge, s, s, .cnot edge] = [z (controlWire edge), z (targetWire edge)] := rfl

-- A negative half turn also gives Z; reversed CNOT operands block the contraction.
example :
    let z := Instruction.phaseGate (.sum .negHalfPi .negHalfPi)
    let t := z (targetWire edge)
    optimize [.cnot edge, t, .cnot edge] = [z (controlWire edge), t] ∧
      optimize [.cnot edge, t, .cnot (reverseWires edge)] =
        [.cnot edge, t, .cnot (reverseWires edge)] := ⟨rfl, rfl⟩

example : optimize [.phase (Real.pi / 2) spare, .phase (-Real.pi / 2) spare] =
    optimize [realPhase (Real.pi / 2), realPhase (-Real.pi / 2)] := rfl

example : (optimize [realPhase (Real.pi / 2), realPhase (-Real.pi / 2)]).length = 1 := rfl

-- Both signed orders cancel even with a commuting CNOT between them.
example :
    let p := Instruction.phaseGate .halfPi (controlWire edge)
    let q := Instruction.phaseGate .negHalfPi (controlWire edge)
    optimize [p, .cnot edge, q] = [.cnot edge] ∧ optimize [q, p] = [] := ⟨rfl, rfl⟩

-- Four quarter turns cancel. Nested signed sums normalize to the same representative.
example :
    let p := Instruction.phaseGate .halfPi spare
    let q := Instruction.phaseGate .negHalfPi spare
    let half := Instruction.phaseGate (.sum .halfPi .halfPi) spare
    optimize [p, p, p, p] = [] ∧ optimize [q, q, q] = [p] ∧
      optimize [half, half] = [] ∧ optimize [q, q] = [half] := ⟨rfl, rfl, rfl, rfl⟩

-- A real-valued leaf keeps the mixed expression exact, even inside a nested sum.
example (θ : ℝ) :
    let a := PhaseAngle.sum .halfPi (.radians θ)
    optimize [.phaseGate a spare, .phaseGate .negHalfPi spare] =
      [.phaseGate (.sum a .negHalfPi) spare] := rfl

-- The same angles on distinct wires do not cancel.
example :
    let xs := [Instruction.phaseGate .halfPi spare, .phaseGate .negHalfPi (controlWire edge)]
    optimize xs = xs := rfl

-- Commuting pairs cancel; elimination also shortens conjugations along a three-wire chain.
example :
    let a := Instruction.cnot edge
    let b := Instruction.cnot (cnotWires (0 : Fin 3) 2 (by decide))
    let c := Instruction.cnot (cnotWires (2 : Fin 3) 1 (by decide))
    let d := Instruction.cnot (cnotWires (1 : Fin 3) 2 (by decide))
    optimize [a, b, a] = [b] ∧ optimize [a, c, a] = [c] ∧
      optimize [a, d, a] = [d, b] ∧ optimize [d, a, d] = [b, a] := by
  have he : edge = cnotWires 0 1 (by decide) := by ext i; fin_cases i <;> rfl
  rw [he]
  exact ⟨rfl, rfl, rfl, rfl⟩

-- Opposite CNOT directions compute the same input parity on different wires.
private def parityPair (a b : PhaseAngle) : List (Instruction 3) :=
  let forward := Instruction.cnot edge
  let backward := Instruction.cnot (reverseWires edge)
  [forward, .phaseGate a (targetWire edge), forward,
    backward, .phaseGate b (controlWire edge), backward]

example (a b : ℝ) :
    let xs := parityPair (.radians a) (.radians b)
    let backward := Instruction.cnot (cnotWires (1 : Fin 3) 0 (by decide))
    let pivot : Fin 1 ↪ Fin 3 := ⟨fun _ => 0, Function.injective_of_subsingleton _⟩
    optimize xs = [backward, .phase (a + b) pivot, backward] ∧
      (xs.length, cnotCount xs) = (6, 4) ∧
      ((optimize xs).length, cnotCount (optimize xs)) = (3, 2) := by
  dsimp only
  exact ⟨by rfl', rfl, by rfl'⟩

-- A zero coefficient erases its entire gadget, leaving the nonidentity output map.
example :
    let cx := Instruction.cnot (cnotWires (2 : Fin 3) 1 (by decide))
    optimize (parityPair .halfPi .negHalfPi ++ [cx]) = [cx] := rfl

-- Both mixed blocks disappear independently around a Hadamard and a scalar.
example (a : ℝ) :
    let xs := parityPair .halfPi .negHalfPi
    let middle := [Instruction.h spare, .globalPhase a]
    PhasePolynomial.resynthesizeBlocks (xs ++ middle ++ xs) = middle := rfl

-- A shorter synthesis that would spend three CNOTs in place of one is rejected.
example (a : ℝ) :
    let p := Instruction.phase a (targetWire edge)
    let xs := [Instruction.cnot edge, p, p, p, p]
    (PhasePolynomial.candidate xs).map (fun ys => (ys.length, cnotCount ys)) = some (4, 3) ∧
      PhasePolynomial.resynthesizeBlock xs = xs := ⟨by rfl', by rfl'⟩

-- A noncommuting commutator on a three-wire chain is a single remote CNOT.
example :
    let a := Instruction.cnot (cnotWires (0 : Fin 3) 1 (by decide))
    let b := Instruction.cnot (cnotWires (1 : Fin 3) 2 (by decide))
    let c := Instruction.cnot (cnotWires (0 : Fin 3) 2 (by decide))
    optimize [a, b, a, b] = [c] := rfl

section

-- A local width-three law takes precedence only at that width and within this section.
@[local gate_family_law high] private def keepCnotPair :
    (Instruction.cnotFamily (n := 3)).Product Instruction.program Instruction.isCnot :=
  fun _ _ _ => ⟨_, .refl _⟩

example : optimize [.cnot edge, .cnot edge] = [.cnot edge, .cnot edge] := rfl

example (xs : List (Instruction 3)) : denote (optimize xs) = denote xs := denote_optimize xs

example : let r := Function.Embedding.refl (Fin 2)
    optimize [.cnot r, .cnot r] = [] := rfl

end

example : optimize [.cnot edge, .cnot edge] = [] := rfl

-- On overlapping rules, the first success decides whether this CNOT pair is kept or cancelled.
example :
    let keep : StraightLine.PairRule Instruction.program (Instruction.isCnot (n := 3)) :=
      fun g h => some ⟨[g, h], .refl _⟩
    let xs := [Instruction.cnot edge, .cnot edge]
    optimizeWith (keep :: Instruction.pairRules) xs = xs ∧
      optimizeWith (Instruction.pairRules ++ [keep]) xs = [] := ⟨rfl, rfl⟩

-- The scalar family also fuses on an empty register.
example (a b : ℝ) : optimize [Instruction.globalPhase (n := 0) a, .globalPhase b] =
    [.globalPhase (a + b)] := rfl

-- The CZ circuit shrinks from five gates to three and saves exactly one CNOT.
example :
    let xs : List (Instruction 3) :=
      [.phaseGate .halfPi (controlWire edge), .phaseGate .halfPi (targetWire edge),
        .cnot edge, .phaseGate .negHalfPi (targetWire edge), .cnot edge]
    optimize xs = [.h (targetWire edge), .cnot edge, .h (targetWire edge)] ∧
      (xs.length, cnotCount xs) = (5, 2) ∧
      ((optimize xs).length, cnotCount (optimize xs)) = (3, 1) :=
  ⟨rfl, rfl, rfl⟩

-- An arbitrary middle angle does not qualify as a negative quarter turn.
example (a : ℝ) :
    let xs := [Instruction.phaseGate .halfPi (controlWire edge),
      .phaseGate .halfPi (targetWire edge), .cnot edge, .phase a (targetWire edge), .cnot edge]
    optimize xs = xs := rfl

-- All three pair rules fire across a spectator wire. The two CNOTs keep their operand order.
example (a b c : ℝ) :
    optimize [.h (controlWire edge), .phase a spare, .h (controlWire edge), .cnot edge,
      .phase b spare, .cnot edge, .phase c spare] = [.phase (a + (b + c)) spare] := by
  rfl

-- The phase scan can also pass the CNOT in order to fuse two control phases.
example (a b : ℝ) :
    optimize [.phase a (controlWire edge), .cnot edge, .phase b (controlWire edge)] =
      [.cnot edge, .phase (a + b) (controlWire edge)] := by
  rfl

-- The shared target blocks the search, even though another identical CNOT follows it.
example (a : ℝ) :
    let xs := [Instruction.cnot edge, .phase a (targetWire edge), .cnot edge]
    optimize xs = xs := by
  rfl

example (a b : ℝ) :
    let xs := [Instruction.phase a (targetWire edge), .cnot edge, .phase b (targetWire edge)]
    optimize xs = xs := by
  rfl

example : optimize [.cnot edge, .cnot (reverseWires edge)] =
    [.cnot edge, .cnot (reverseWires edge)] := by
  rfl

end QuantumProgram.Parametric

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
