/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP

/-! # Cross-module regressions for measurement, optimization and order finding -/

open CategoryTheory MonoidalCategory Qudit QuantumProgram QuantumProgram.FourierIteration

variable {H K : Qudit} {ι : Type} [Fintype ι]

-- A channel with a reference contracts even off-diagonal, unnormalized outer products.
example (Φ : QuantumChannel H K) (R : Qudit) (u v : (H ⊗ R).state) :
    LinearMap.traceNorm (Φ.toSuperoperator.amplify R (Operator.outer u v)) ≤ ‖u‖ * ‖v‖ :=
  (Φ.traceNorm_amplify_le R _).trans_eq (Operator.traceNorm_outer u v)

-- A density witnesses norm one without a separate dimension hypothesis.
example (Φ : QuantumChannel H K) (ρ : Density H) :
    LinearMap.traceNorm (Φ.toSuperoperator ρ.op) = Φ.toSuperoperator.diamondNorm := by
  have := ρ.nontrivialState
  rw [Φ.diamondNorm_eq_one, ← QuantumChannel.op_map, Density.traceNorm_op]

-- The identity on a zero-dimensional input is the zero superoperator.
example : (QuantumChannel.id (std 0)).toSuperoperator.diamondNorm = 0 :=
  (QuantumChannel.id (std 0)).diamondNorm_eq_zero_of_subsingleton

-- A concrete Schmidt witness determines the rank, including repeated coefficients.
example [Nonempty ι] (b : OrthonormalBasis ι ℂ H.state) :
    (UnitState.maximallyEntangled b).schmidtRank = Fintype.card ι :=
  (UnitState.isSchmidtDecomposition_maximallyEntangled b).schmidtRank_eq

-- The minimum over decompositions detects entanglement even for mixed states.
example (ρ : Density (H ⊗ K)) (h : ρ.IsEntangled) : 0 < ρ.entanglementOfFormation :=
  lt_of_le_of_ne bot_le fun he => h (ρ.entanglementOfFormation_eq_zero_iff.mp he.symm)

-- Compare the two swap-free readouts without assuming a product input.
example {n : ℕ} [NeZero n] (ρ : Density (Memory n)) (y : Fin n → Fin 2) :
    (semiclassicalReadout n).probability ρ y =
      (POVM.ofBasis (registerBasis (ZBasis 2) n)).probability
        (ρ.map (stagesProgram n).denoteHom) (y ∘ Fin.rev) :=
  (probability_semiclassical ρ y).symm.trans (probability_qftGate_eq_stages n ρ y)

-- A single bounded pure ensemble dominates every measurement of the given ensemble.
example [Nontrivial H.state] (Φ : QuantumChannel H K) (e : Ensemble H ι) :
    ∃ (α : Type) (_ : Fintype α) (a : Ensemble H α),
      Fintype.card α ≤ Module.finrank ℂ H.state ^ 2 ∧
        ∀ M : POVM K ι, (e.map Φ).measuredMutualInfo M ≤ (a.map Φ).holevoChi := by
  obtain ⟨α, _, w, v, hc, he⟩ := Φ.exists_holevoChi_eq
  exact ⟨α, inferInstance, Ensemble.ofPure w v, hc, fun M =>
    (Φ.measuredMutualInfo_le e M).trans_eq he.symm⟩

-- Joint decoding with an explicit failure outcome respects the single-use optimum.
example (Φ : QuantumChannel H K) (c : ProductStateCode H K 2 ι)
    (w : Convexity.StdSimplex ℝ ι) :
    let e := Ensemble.mk w (fun i => Density.product (c.encode i))
    (e.map (Φ.tensorCopies 2)).measuredMutualInfo c.decode ≤ 2 * Φ.holevoChi := by
  simpa only [Nat.cast_ofNat] using c.information_le_mul_holevoChi Φ w

-- The gcd postprocessor succeeds on at least half the units modulo 21.
open Classical in
example : 6 ≤ (Finset.univ.filter (fun a : (ZMod 21)ˣ =>
    QuantumProgram.Shor.Factors a (orderOf a))).card := by
  rw [← ZMod.card_good_units_twentyOne]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨_, he, hm⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    QuantumProgram.Shor.factors_orderOf (by decide) a he hm⟩
