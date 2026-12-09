/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Semantics.Cost.Bounds

/-!
# Comparing prices and computing exact sequential costs

Raising primitive prices pointwise can only raise the expected cost. In a sequence, the
exact price of the second command is weighted by the trace that reaches it. For a lossless
finite sequence, the exact prices add, counting each occurrence.
-/

@[expose] public section

open Qudit
open scoped NNReal ENNReal

namespace QuantumProgram

variable {H : Qudit} {Store Cell : Type*}

/-- Models are ordered pointwise on the prices for each kind of primitive operation. -/
instance : PartialOrder (CostModel H) :=
  PartialOrder.lift
    (fun m => (m.assignmentCost, m.channelCost, m.unitaryCost, fun n => @m.measurementCost n))
    (by
      rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
      simpa only [Prod.mk.injEq, CostModel.mk.injEq] using h)

open Classical in
private theorem checkedCost_mono {k : ℕ} {r : Fin k → Cell}
    {price price' : Function.Injective r → ℕ} (h : ∀ hr, price hr ≤ price' hr) (mass : ℝ≥0∞) :
    (if hr : Function.Injective r then price hr * mass else 0) ≤
      (if hr : Function.Injective r then price' hr * mass else 0) := by
  split
  · exact mul_le_mul_left (Nat.cast_le.mpr (h _)) _
  · exact le_rfl

/-- Raising primitive prices can only increase the expected cost, including on diverging runs. -/
theorem expectedCost_mono {x y : CostModel H} (h : x ≤ y) (p : Command Store Cell H) :
    expectedCost x p ≤ expectedCost y p := by
  obtain ⟨ha, hc, hu, hm⟩ := h
  induction p with
  | skip => exact le_rfl
  | assign f => exact fun _ => mul_le_mul_left (Nat.cast_le.mpr ha) _
  | channel f => exact fun s => mul_le_mul_left (Nat.cast_le.mpr (hc (f s.store))) _
  | checkedGlobalUnitary r U =>
    exact fun s => checkedCost_mono (fun hr => hu (U s.store hr)) s.mass
  | checkedGlobalMeasure r I upd =>
    exact fun s => checkedCost_mono (fun hr => hm _ (I s.store hr)) s.mass
  | seq p q hp hq => exact fun s => add_le_add (hp s) (p.outputWeight_mono hq s)
  | ite b p q hp hq =>
    intro s
    cases hb : b s.store <;> simp [expectedCost_ite, hb, hp s, hq s]
  | whileDo b p hp => exact whileTotalEntryWeight_mono b p (fun t _ => hp t)

/-- A budget remains valid if the prices charged to the same program are reduced. -/
theorem CostBound.of_model_le {x y : CostModel H} {p : Command Store Cell H} {a : ℝ≥0}
    (hp : CostBound y p a) (h : x ≤ y) : CostBound x p a :=
  fun s => (expectedCost_mono h p s).trans (hp s)

/-- An exact continuation price applies only to trace returned by the first command. -/
theorem expectedCost_seq_of_eq_mul_mass (model : CostModel H) (p : Command Store Cell H)
    {q : Command Store Cell H} {a : ℝ≥0∞}
    (hq : ∀ t : CQState Store H, expectedCost model q t = a * t.mass) (s : CQState Store H) :
    expectedCost model (p.seq q) s = expectedCost model p s +
      a * (Configuration.mk (some p) s).terminatingMass :=
  expectedCost_seq_eq_add_mul_terminatingMass model p s (fun _ t _ => hq t)

/-- A list of lossless commands charges the sum of their exact prices on the full input trace. -/
theorem expectedCost_forList_eq_sum {ι : Type*} (model : CostModel H) (l : List ι)
    (body : ι → Command Store Cell H) (price : ι → ℝ≥0∞)
    (hl : ∀ i ∈ l, Lossless (body i))
    (hc : ∀ i ∈ l, ∀ t : CQState Store H, expectedCost model (body i) t = price i * t.mass)
    (s : CQState Store H) :
    expectedCost model (.forList l body) s = (l.map price).sum * s.mass := by
  refine Command.forList_sum_rel (r := fun p a => ∀ t, expectedCost model p t = a * t.mass)
    l ?_ ?_ s
  · intro t
    simp [expectedCost]
  · intro i hi _ _ hrest t
    rw [expectedCost_seq_of_eq_mul_mass model _ hrest, hl i hi t, hc i hi t, add_mul]

/-- A lossless finite iteration charges a fixed price once per list occurrence. -/
theorem expectedCost_forList_eq_length_mul {ι : Type*} (model : CostModel H) (l : List ι)
    (body : ι → Command Store Cell H) (a : ℝ≥0∞) (hl : ∀ i ∈ l, Lossless (body i))
    (hc : ∀ i ∈ l, ∀ t : CQState Store H, expectedCost model (body i) t = a * t.mass)
    (s : CQState Store H) :
    expectedCost model (.forList l body) s = (l.length * a) * s.mass := by
  simpa [List.map_const', nsmul_eq_mul] using
    expectedCost_forList_eq_sum model l body (fun _ => a) hl hc s

end QuantumProgram
