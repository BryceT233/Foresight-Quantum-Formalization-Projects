/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

/-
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
-/

/-
google-deepmind/formal-quantum-computation @ a88de8ff65d78af564b2373088ca369dc95f6547
QuantumComputationDiscoveries/Algorithms/StoppingPower.lean
(gqsp_HorizonCertTable11, coTCoinSched, stoppingPowerAncillas, stoppingPowerConstCost).
QuantumComputationDiscoveries/Algorithms/StoppingPower/Solution/WindowedCsaStageA.lean
(wSegSingleCatExt48_TwoRot_T).
QuantumComputationDiscoveries/Algorithms/StoppingPower/Solution/FermKrylovSegBrg.lean
(slot3InnerGenSpacetime_CustomSegGen).
QuantumComputationDiscoveries/Algorithms/StoppingPower/Solution/PosPrep80BhmtCert.lean
(posPostBhmtDynTBound, count_t_dLeafHeadShell64Fwd_le).
Upstream files have no Authors line.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Examples.StoppingPower.Resources

/-!
# Dependency and resource audit of the pinned live endpoint

The implementation path, as distinct from the much larger import graph, is:

* `StoppingPower.lean`: `stoppingPowerProgram` -> `spLiveTierSpec` -> `spCombinedPos512Opt`.
* `Slot1Pwu24Stitch.lean`: `mkSlimChiralBhmtPwu24GenBetaSelAndPertSpecOfEps2AndN`
  selects `prepBundleOfPostCertAndCoin pos80BhmtPostPrepCert`.
* `PosPrep80BhmtCert.lean`: `pos80BhmtPostPrepCert` -> `dPosPostBhmtDyn` ->
  `dOpenMuxBhmtFwd` -> `dFlags2MuxBhmtFwd` -> `dInnerMuxBhmtFwd` ->
  `dLeafHeadShell64Fwd` -> `dHsDepth0Fwd` through `dHsDepth5Fwd`.
* Those six depth wrappers call `cHsSplit_0` through `cHsSplit_5`, hence `cTeleMux`.
  Its native layers are `ZeroAncUspGates.cMuxWord` / `cMuxLayer`.
  The inverse path uses the corresponding six inverse circuits.

Selection: the six multiplexors contribute exactly 226 T to the 274 T head-shell bound
and exactly one fifth of the 1130 T position-post-PREP bound. SELECT is a larger global
T contributor; this trial targets a substantial, independently replaceable PREP component.
The existing Pauli/phase encodings and 128-wire addresses are retained, so equivalence is
on the full state space and requires no new one-hot or clean-ancilla assumptions.

Important parameter distinction: `OneAngleExtHkHorizonCertTable 135598 135867 11` uses
degree `M = 135867`; `11` is the idle parameter, not the number of SELECT applications.
The segment formula gives two controlled SELECTs, M catalytic SELECTs, M+1 guards,
and M+2 occurrences EACH of PREP and its inverse. Each PREP costs `coin + 1130` T.
The protocol has 50 samples at horizons 1 through 10, hence 2750 weighted segments.

The formulas here project verified *local* costs through those source multiplicities.
They are not a new correctness/resource theorem for the unported full StoppingPower program.
The original Q*T cap is 229357900876653900; this CNOT-only optimization leaves that metric
unchanged. No workspace saving, circuit-depth saving or hardware-routing saving is claimed.
The six splits are separated by unary-fork wrappers: `bankCost` is an accounting sum,
not an executable replacement for the entire head-shell preparation.

For scale, even the fixed 17260 + 724 + 47493 part of each catalytic SELECT contributes
8896163559 T per segment, versus at most 333150788 T for all PREP calls. These are
components of the source cost certificate, not measured hardware costs. This explains
why the present result is a native-CNOT improvement and why SELECT remains the larger
target for subsequent T-count work.
-/

@[expose] public section

namespace QuantumProgram.StoppingPower

open CliffordT

/-- Source segment T bound, with independent prices for its substantial contributors. -/
def segmentT (degree prep ctrl cat guard rotations : ℕ) : ℕ :=
  2 * (2 * prep + ctrl) + degree * (2 * prep + cat) +
    (degree + 1) * guard + 2 * rotations + 48

/-- Separate invocation multiplicities from the prices of the called subprograms. -/
theorem segmentT_contributions (degree prep ctrl cat guard rotations : ℕ) :
    segmentT degree prep ctrl cat guard rotations =
      (2 * (degree + 2)) * prep + 2 * ctrl + degree * cat +
        (degree + 1) * guard + 2 * rotations + 48 := by
  unfold segmentT
  ring

/-- Polynomial degree of the pinned live endpoint. -/
def endpointDegree : ℕ := 135867

/-- Coin synthesis prices of the ten live horizon instances. -/
def coinT : Fin 10 → ℕ := ![79, 79, 88, 90, 90, 84, 96, 90, 90, 96]

/-- Source PREP price, including the 1130 T position-post preparation bound. -/
def prepT (j : Fin 10) : ℕ := coinT j + 1130

/-- Uniform upper bound for the production PREP prices. -/
theorem prepT_le (j : Fin 10) : prepT j ≤ 1226 := by fin_cases j <;> decide

/-- The fixed folded-SELECT part alone is over 26 times the maximal PREP contribution. -/
theorem select_scale :
    endpointDegree * (17260 + 724 + 47493) = 8896163559 ∧
    (2 * (endpointDegree + 2)) * 1226 = 333150788 ∧
    26 * ((2 * (endpointDegree + 2)) * 1226) <
      endpointDegree * (17260 + 724 + 47493) := by
  norm_num [endpointDegree]

/-- Number of repetitions at the ten physical time horizons. -/
def horizonSteps (j : Fin 10) : ℕ := j.val + 1

/-- Number of weighted segments across the 50-sample protocol. -/
def protocolSegments : ℕ := 50 * ∑ j : Fin 10, horizonSteps j

/-- The horizon schedule contributes 2750 segments, not a gate-list length. -/
theorem protocolSegments_eq : protocolSegments = 2750 := by decide

/-- The protocol's PREP contribution to the source T-count bound. -/
theorem protocol_prep_contribution :
    50 * (∑ j : Fin 10, horizonSteps j * (2 * (endpointDegree + 2)) * prepT j) =
      912047836300 := by
  norm_num [horizonSteps, endpointDegree, prepT, coinT, Fin.sum_univ_succ]

/-- Contribution of the six splits for one occurrence of PREP and its inverse. -/
def bankPairCnots (optimized : Bool) : ℕ :=
  bankCost optimized (Instruction.isGate .cnot) +
    ∑ i : Fin 6, (inverseMultiplexor i).count optimized (Instruction.isGate .cnot)

/-- A forward/inverse PREP pair saves 588 native CNOTs. -/
theorem bankPairCnots_saving : bankPairCnots false = bankPairCnots true + 588 := by
  rw [bankPairCnots, bankPairCnots, bank_comparison.2.2.1, bank_comparison.2.2.2.1,
    inverse_bank_comparison.2.2.1, inverse_bank_comparison.2.2.2.1]

/-- Project the local costs through the source segment's forward/inverse call multiplicities. -/
def projectedCnots (optimized : Bool) (degree segments : ℕ) : ℕ :=
  segments * ((degree + 2) * bankPairCnots optimized)

/-- The projected saving scales algebraically without expanding any repeated instructions. -/
theorem projected_saving (degree segments : ℕ) :
    projectedCnots false degree segments =
      projectedCnots true degree segments + segments * ((degree + 2) * 588) := by
  simp only [projectedCnots, bankPairCnots_saving, Nat.mul_add]

/-- At the pinned endpoint multiplicities, the local replacements save this many CNOTs. -/
theorem endpoint_projected_saving :
    projectedCnots false endpointDegree protocolSegments =
      projectedCnots true endpointDegree protocolSegments + 219700173000 := by
  have h : protocolSegments * ((endpointDegree + 2) * 588) = 219700173000 := by
    norm_num only [protocolSegments_eq, endpointDegree]
  exact (projected_saving endpointDegree protocolSegments).trans
    (congrArg (projectedCnots true endpointDegree protocolSegments + ·) h)

/-- The six native split circuits account for one fifth of the post-PREP T bound. -/
theorem postPrep_contribution : 5 * bankCost false (Instruction.isGate .t) = 1130 := by
  rw [bank_comparison.2.2.2.2.1]

end QuantumProgram.StoppingPower
