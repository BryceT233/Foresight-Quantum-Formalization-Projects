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
QuantumComputationDiscoveries/Algorithms/StoppingPower.lean (live horizon schedules).
QuantumComputationDiscoveries/Algorithms/StoppingPower/Solution/StageBOneWireOpen.lean
(kOneWire, stageBOneWireKBoothOptAnchorT, foldedCircuitSpec_Bell18OpenQft_OneWire_mWork_ofStageA).
Solution paths below have the same QuantumComputationDiscoveries/Algorithms/StoppingPower prefix:
Solution/FusedSlot4Slot0.lean (load57GuardBaseT, kick57_4TierBaseT, midK6GuardBaseT).
Solution/XorForestStageA128.lean (cert12BoothOptBaseT, cert13Opt0BoothOptBaseT).
Solution/Slot1Pwu24Stitch.lean (tSelSlot3Inner_HeldTw_S1).
Solution/CanonQftHad128.lean (Norm1sTier.tCoreWide).
Solution/AsymTwistShell.lean (tMidKickHeldU54BkOpt).
Solution/WideTwist54Bridge.lean (tLeaf3Held210).
Solution/Slot3BoothPartner.lean (n1sTotOptSaveS3).
Solution/SharedBank114Tw.lean (tTw114ZeroUnc54).
Solution/Slot2ZeroMux28To35.lean (tZeroMuxSkip).
Solution/Bell18StageABrg.lean (dStr218_3AxisBorrow_136_counts, dStrBell18Gen_counts).
Upstream files have no Authors line.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Examples.StoppingPower.ResourceAnalysis

/-!
# SELECT contribution audit at the pinned 210-work-wire endpoint

These are components of the upstream resource certificate, not measured gate counts.
The two call modes differ in Stage-B work allocation. Stage-A is the largest component
in every horizon and both modes. Within Stage-A, the 218-electron stream pair contributes
31248 T before the 312 T held-slot correction, versus 15933 T for the remainder.

The implementation chain is `spLiveTierSpec` -> `composableTierPkg` ->
`foldedCircuitSpec_Bell18OpenQft_OneWire_mWork_ofStageA stageABell18Witness` ->
`dStageARawOpenQftBell18Gen` -> `dStrAddBell18Gen` / `dStrInvBell18Gen` ->
`dStrAdd218_3AxisBorrow_auto` / `dStrInv218_3AxisBorrow_auto` ->
`dStrAdd3AxisBorrow` / `dStrInv3AxisBorrow` with tiers 164, 146, 128.

The auto wrapper always chooses those three tiers even when more workspace is available.
At the actual endpoint its stream workspace is 149, not the minimum 136. This leaves
room for the 146-wire tier on the last axis. See `StreamSchedule` for the selection proof.
-/

@[expose] public section

namespace QuantumProgram.StoppingPower.SelectAudit

/-- Bit widths of the ten Stage-B instances in the live endpoint. -/
def widthB : Fin 10 → ℕ := ![24, 25, 25, 26, 26, 26, 26, 27, 27, 27]

/-- Width of the shared-bank twist in each horizon. -/
def widthW : Fin 10 → ℕ := ![29, 30, 31, 31, 31, 32, 32, 32, 32, 33]

/-- Subtraction widths of the slot-1 branch. -/
def widthSub : Fin 10 → ℕ := ![18, 21, 24, 23, 23, 23, 24, 23, 23, 23]

/-- Slot-3 kick widths. -/
def widthKick : Fin 10 → ℕ := ![32, 33, 33, 34, 35, 35, 35, 36, 36, 36]

/-- Instantiated `Norm1sTier.tCoreWide` prices, in horizon order. -/
def normCore : Fin 10 → ℕ :=
  ![11048, 11192, 11348, 11348, 11516, 11516, 11672, 11516, 11672, 11516]

/-- Instantiated Stage-2/6 savings; dCut is 18 or 17 in this endpoint. -/
def normSaving : Fin 10 → ℕ := ![76, 64, 64, 64, 76, 76, 76, 76, 76, 76]

/-- Guarded load cost before its width-dependent `260 * B` term. -/
def loadBase (b work : ℕ) : ℕ :=
  let available := (30 - b) + (work - 117) + 7
  if 67 ≤ available then 1888 else if 66 ≤ available then 1904
  else if 65 ≤ available then 1968 else if 36 ≤ available then 1998
  else if 35 ≤ available then 2014 else if 34 ≤ available then 2078
  else if 21 ≤ available then 2182 else if 20 ≤ available then 2198 else 2262

/-- Four-tier kick selection used by the source Stage-B callback. -/
def kickBase (b work : ℕ) : ℕ :=
  if 85 + 2 * b ≤ work then 104 else if 77 + 2 * b ≤ work then 136
  else if b + 13 ≤ (30 - b) + (work - 95) + 7 then 172 else 188

/-- Inner guarded-kick base price. -/
def midBase (b work : ℕ) : ℕ := loadBase b work + kickBase b work + 1080

/-- Endpoint specialization: 138 inner wires in controlled mode, 139 in catalytic mode.
The source's 14-wire branch requires at least 140 and is therefore unavailable here. -/
def stageB (catalytic : Bool) (j : Fin 10) : ℕ :=
  let held := if catalytic then 18 else 16
  let inner := if catalytic then 139 else 138
  let packed12 := 1400 + midBase (widthB j) (inner - 12)
  let packed := if catalytic then min packed12 (1376 + midBase (widthB j) (inner - 13))
    else packed12
  (24860 - 444 * held + 436 + 874) + packed + 260 * widthB j

/-- Slot-1 SELECT contribution. -/
def slot1 (j : Fin 10) : ℕ := 4 * (widthSub j + 51)

/-- Slot-3 SELECT contribution; both modes meet the 200-wire adaptive PREP threshold. -/
def slot3 (j : Fin 10) : ℕ :=
  let k := widthKick j
  2458 + (normCore j + min (112 * k + 48 * ((k + 1) / 2) - 216)
    (120 * k + 36 * ((k + 1) / 2) - 224) - 5352 - normSaving j)

/-- Native zero-mux price for the truncated shared-bank twist. -/
def zeroMux (skip : ℕ) : ℕ :=
  (4 * (46 - skip) + 2) + ∑ i : Fin 13, (4 * (45 - skip - i.val) + 2)

/-- Forward/inverse twist contribution. -/
def twist (j : Fin 10) : ℕ :=
  2 * (558 + (266 + 3 * (4 * widthW j + 60 + zeroMux (48 - widthW j))))

/-- Certificate components, without double-counting the enclosing folded SELECT. -/
def contributions (catalytic : Bool) (j : Fin 10) : Fin 7 → ℕ :=
  ![17260, 724, 47493, stageB catalytic j, slot1 j, slot3 j, twist j]

/-- Complete source SELECT price at one horizon and call mode. -/
def selectT (catalytic : Bool) (j : Fin 10) : ℕ := ∑ i, contributions catalytic j i

/-- Stage-A is strictly largest among the seven disjoint SELECT certificate components. -/
theorem stageA_largest (catalytic : Bool) (j : Fin 10) (i : Fin 7) (hi : i ≠ 2) :
    contributions catalytic j i < contributions catalytic j 2 := by
  cases catalytic <;> fin_cases j <;> fin_cases i <;> first | contradiction | decide +kernel

/-- The stream is the largest identified Stage-A subprogram even after all endpoint fusions. -/
theorem stream_dominates_stageA :
    31560 + 15933 = 47493 ∧ 31248 + 312 = 31560 ∧ 15933 < 31248 := by decide

/-- Stream work after reserving anchor, held slot and inner workspace, then borrowing idle wires. -/
def streamWork (work idle : ℕ) : ℕ := ((work - 18) - 18 - 36) + idle

/-- Endpoint allocations: 149 stream work wires and axis budgets 177, 163, 149. -/
theorem endpoint_workspace :
    streamWork 210 11 = 149 ∧ 28 + streamWork 210 11 = 177 ∧
      14 + streamWork 210 11 = 163 := by decide

end QuantumProgram.StoppingPower.SelectAudit
