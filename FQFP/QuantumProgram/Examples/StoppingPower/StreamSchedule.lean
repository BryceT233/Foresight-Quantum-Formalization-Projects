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
QuantumComputationDiscoveries/Algorithms/StoppingPower/Solution/Bell18StageABrg.lean
(axSpec218_128, axSpec218_146, axSpec218_164, dStrAdd3AxisBorrow, dStrInv3AxisBorrow,
dStrAdd218_3AxisBorrow_136, dStrInv218_3AxisBorrow_136, dStrAdd218_3AxisBorrow_auto).
QuantumComputationDiscoveries/Algorithms/StoppingPower/Solution/HybridStream168.lean
(dCleanHybridStream164_counts).
Upstream files have no Authors line.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Examples.StoppingPower.SelectResources

/-!
# Workspace-aware selection for the real Stage-A stream variants

The source auto wrapper always chooses 164/146/128. We choose the cheapest available
certified variant independently for each axis, respecting the source's borrowed-sum
lifetime: forward axes 0,1,2; inverse axes 2,1,0. A repeat remains one syntax node.

The call prices are source T-count bounds. For semantic replacement, a backend supplies the
sets of admissible states before and after each axis and proves equality on those inputs.
The body preserves the fully computed workspace and the inverse calls restore the input
invariant, including across repetitions. The numeric savings below concern the source budget.
-/

@[expose] public section

namespace QuantumProgram.StoppingPower.StreamSchedule

/-- The three actual upstream clean-workspace implementations of the 218-electron axis sum. -/
inductive Variant where
  | work128
  | work146
  | work164
  deriving DecidableEq, Repr

/-- Required clean workspace of one source axis implementation. -/
def Variant.work : Variant → ℕ
  | .work128 => 128
  | .work146 => 146
  | .work164 => 164

/-- Source-certified one-way T upper bound, including its CSA and modular-addition steps. -/
def Variant.tBound : Variant → ℕ
  | .work128 => 5212
  | .work146 => 5208
  | .work164 => 5204

/-- Cheapest available source implementation; absent below the minimum supported workspace. -/
def choose (available : ℕ) : Option Variant :=
  if 164 ≤ available then some .work164 else if 146 ≤ available then some .work146
  else if 128 ≤ available then some .work128 else none

/-- Selection never schedules a kernel outside its clean-workspace budget. -/
theorem choose_feasible {available : ℕ} {v : Variant} (h : choose available = some v) :
    v.work ≤ available := by
  unfold choose at h
  split_ifs at h <;> cases v <;> simp_all [Variant.work]

/-- The chosen kernel minimizes the certified T bound among the three available variants. -/
theorem choose_optimal {available : ℕ} {v : Variant} (h : choose available = some v)
    (other : Variant) (ho : other.work ≤ available) : v.tBound ≤ other.tBound := by
  unfold choose at h
  split_ifs at h <;> cases other <;> simp_all [Variant.work, Variant.tBound] <;> lia

/-- The source has a supported kernel whenever at least 128 work wires are available. -/
theorem choose_exists {available : ℕ} (h : 128 ≤ available) : ∃ v, choose available = some v := by
  unfold choose
  split_ifs <;> simp_all

/-- Uncomputed output slices can temporarily supply 28, 14 and 0 work wires. -/
def borrowed : Fin 3 → ℕ := ![28, 14, 0]

/-- Fixed three-tier schedule used by the pinned source auto wrapper. -/
def reference : Fin 3 → Variant := ![.work164, .work146, .work128]

/-- Select a source implementation with a proof that it fits; no fallback silently exceeds work. -/
def selected (work : ℕ) (hw : 136 ≤ work) (axis : Fin 3) : Variant :=
  (choose (borrowed axis + work)).get (by
    obtain ⟨v, hv⟩ := choose_exists (show 128 ≤ borrowed axis + work by lia)
    simp [hv])

/-- The selected implementation is the one returned by the checked dispatcher. -/
theorem choose_selected (work : ℕ) (hw : 136 ≤ work) (axis : Fin 3) :
    choose (borrowed axis + work) = some (selected work hw axis) :=
  (Option.some_get _).symm

/-- Every selected axis fits its own borrowed-work lifetime. -/
theorem selected_feasible (work : ℕ) (hw : 136 ≤ work) (axis : Fin 3) :
    (selected work hw axis).work ≤ borrowed axis + work :=
  choose_feasible (choose_selected work hw axis)

/-- The reference tiers fit at the original 136-wire minimum. -/
theorem reference_feasible (work : ℕ) (hw : 136 ≤ work) (axis : Fin 3) :
    (reference axis).work ≤ borrowed axis + work := by
  fin_cases axis <;> simp [reference, borrowed, Variant.work] <;> lia

/-- Selection never increases the per-axis source bound. -/
theorem selected_le_reference (work : ℕ) (hw : 136 ≤ work) (axis : Fin 3) :
    (selected work hw axis).tBound ≤ (reference axis).tBound :=
  choose_optimal (choose_selected work hw axis) _ (reference_feasible work hw axis)

/-- Source callback identity, retaining axis, direction and actual implementation choice. -/
structure Call where
  /-- Physical coordinate axis. -/
  axis : Fin 3
  /-- False computes the sum; true reverses it. -/
  inverse : Bool
  /-- Selected source implementation. -/
  variant : Variant
  deriving DecidableEq, Repr

/-- One complete three-axis compute/uncompute schedule around an external body. -/
def schedule (tiers : Fin 3 → Variant) (body : StructuredCircuit Call) : StructuredCircuit Call :=
  let call := fun a inv => StructuredCircuit.gate (Call.mk a inv (tiers a))
  .seq (call 0 false) (.seq (call 1 false) (.seq (call 2 false)
    (.seq body (.seq (call 2 true) (.seq (call 1 true) (call 0 true))))))

/-- Three source call prices per direction; the intervening body's price is separate. -/
def pairBound (tiers : Fin 3 → Variant) : ℕ := 2 * ∑ a, (tiers a).tBound

/-- The bound is derived compositionally from the actual call schedule. -/
theorem schedule_cost (tiers : Fin 3 → Variant) (body : StructuredCircuit Call) :
    (schedule tiers body).weightedCost (fun c => c.variant.tBound) =
      pairBound tiers + body.weightedCost (fun c => c.variant.tBound) := by
  simp [schedule, StructuredCircuit.weightedCost, pairBound, Fin.sum_univ_succ]
  lia

/-- Six calls plus an enclosing repeat keep representation size independent of repetitions. -/
theorem repeated_schedule_size (tiers : Fin 3 → Variant) (repetitions : ℕ) :
    (StructuredCircuit.repeat repetitions (schedule tiers .skip)).nodeCount = 14 := by rfl

/-- Two implementations agree on admissible inputs and produce admissible outputs. -/
structure AgreesOn {X : Type*} (f g : Function.End X) (s t : Set X) : Prop where
  /-- The output states agree for every input in the promised set. -/
  eqOn : s.EqOn f g
  /-- The output satisfies the promise of the next operation. -/
  mapsTo : s.MapsTo f t

private theorem AgreesOn.comp {X : Type*} {f f' g g' : Function.End X} {s t u : Set X}
    (hg : AgreesOn g g' t u) (hf : AgreesOn f f' s t) : AgreesOn (g * f) (g' * f') s u where
  eqOn _ hx := (hg.eqOn (hf.mapsTo hx)).trans (congrArg g' (hf.eqOn hx))
  mapsTo := hg.mapsTo.comp hf.mapsTo

/-- Each forward call establishes the next workspace promise. The body preserves the third
computed sum and each inverse call restores the preceding promise. -/
theorem denote_schedule_eq {X : Type*} (eval : Call → Function.End X)
    (left right : Fin 3 → Variant) (body : StructuredCircuit Call) (ready : Fin 4 → Set X)
    (forward : ∀ a : Fin 3, AgreesOn (eval ⟨a, false, left a⟩) (eval ⟨a, false, right a⟩)
      (ready a.castSucc) (ready a.succ))
    (inverse : ∀ a : Fin 3, AgreesOn (eval ⟨a, true, left a⟩) (eval ⟨a, true, right a⟩)
      (ready a.succ) (ready a.castSucc))
    (preserves : (ready 3).MapsTo (body.denote (M := Function.End X) eval) (ready 3)) :
    AgreesOn ((schedule left body).denote eval) ((schedule right body).denote eval)
      (ready 0) (ready 0) := by
  have middle : AgreesOn (body.denote eval) (body.denote eval) (ready 3) (ready 3) :=
    ⟨fun _ _ => rfl, preserves⟩
  exact ((((((inverse 0).comp (inverse 1)).comp (inverse 2)).comp middle).comp
    (forward 2)).comp (forward 1)).comp (forward 0)

/-- A certified schedule can be repeated because each run restores the initial promise. -/
theorem denote_repeat_eq {X : Type*} {eval : Call → Function.End X}
    {left right : Fin 3 → Variant} {body : StructuredCircuit Call} {clean : Set X}
    (h : AgreesOn ((schedule left body).denote eval) ((schedule right body).denote eval)
      clean clean) (repetitions : ℕ) :
    AgreesOn ((StructuredCircuit.repeat repetitions (schedule left body)).denote eval)
      ((StructuredCircuit.repeat repetitions (schedule right body)).denote eval) clean clean := by
  change AgreesOn (_ ^ repetitions) (_ ^ repetitions) clean clean
  induction repetitions with
  | zero => exact ⟨fun _ _ => rfl, fun _ hx => hx⟩
  | succ n ih => simpa only [pow_succ] using ih.comp h

/-- Bound nonincrease for every supported workspace budget. -/
theorem pairBound_nonincrease (work : ℕ) (hw : 136 ≤ work) :
    pairBound (selected work hw) ≤ pairBound reference := by
  exact Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun a _ => selected_le_reference work hw a)

/-- The actual endpoint can use the 146-wire variant on the last axis without extra qubits. -/
theorem endpoint_selection :
    selected 149 (by decide) = ![.work164, .work146, .work146] := by
  funext a
  fin_cases a <;> decide

/-- Forward/inverse stream bound decreases by 8 T at the same endpoint workspace. -/
theorem endpoint_comparison :
    pairBound reference = 31248 ∧ pairBound (selected 149 (by decide)) = 31240 := by
  constructor <;> decide

/-- Projected decrease in the source certificate, conditional on installing the verified backend. -/
theorem projected_bound_saving :
    protocolSegments * ((endpointDegree + 2) * pairBound reference) =
      protocolSegments * ((endpointDegree + 2) * pairBound (selected 149 (by decide))) +
        2989118000 := by
  rw [endpoint_comparison.1, endpoint_comparison.2, protocolSegments_eq]
  norm_num [endpointDegree]

end QuantumProgram.StoppingPower.StreamSchedule
