/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/DistillableEntanglement.lean, IsDistillationRate and distillableEntanglement.
Here the resource is a number of Bell pairs, and the approximation compares full
bipartite states after an actual LOCC protocol. Dilution reverses the conversion.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.ResourceTheory.LOCCTranscript
public import FQFP.CQM.Qudit.ResourceTheory.LOCCPreparation
public import FQFP.CQM.Qudit.State.Composite.BipartiteTensor
public import FQFP.CQM.Qudit.Teleportation.BellDensity
public import FQFP.CQM.Qudit.Error.Channel

/-! # Operational entanglement rates

Nielsen and Chuang, §12.5.2 and Exercise 12.23. Rates count Bell pairs per copy.
A block protocol has finitely many rounds, with no uniform bound across blocks.
Trace distance compares the unconditional output to the full target, so the protocol
cannot postselect on success. Both the input and target may be mixed.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Filter
open scoped Topology ENNReal

namespace Qudit.Density

variable {A B C D E F : Qudit}

/-- Group the n copies into Alice's register and Bob's register. -/
def bipartiteCopies (ρ : Density (A ⊗ B)) : (n : ℕ) →
    Density (Qudit.tensorCopies A n ⊗ Qudit.tensorCopies B n)
  | 0 => tensorUnit.tensor tensorUnit
  | n + 1 => ρ.bipartiteTensor (ρ.bipartiteCopies n)

/-- Unconditional approximation of a target block by finite-round LOCC. -/
def LOCCWithin (ρ : Density (A ⊗ B)) (σ : Density (C ⊗ D)) (ε : ℝ) : Prop :=
  ∃ P : LOCCProtocol A B C D, (P.toChannel.map ρ).traceDistance σ ≤ ε

/-- Exact conversion on every possible transcript supplies zero unconditional error. -/
theorem LOCCWithin.of_transforms {ρ : Density (A ⊗ B)} {σ : Density (C ⊗ D)}
    {P : LOCCProtocol A B C D} (h : P.Transforms ρ σ) : ρ.LOCCWithin σ 0 :=
  ⟨P, by rw [h.map_eq, traceDistance_self]⟩

/-- For a pure target, zero unconditional error already forces exact conversion on
every possible transcript. This implication need not hold for mixed targets. -/
theorem loccWithin_zero_pure_iff (ρ : Density (A ⊗ B)) (ψ : UnitState (C ⊗ D)) :
    ρ.LOCCWithin (pure ψ) 0 ↔ ρ.LOCCConvertible (pure ψ) := by
  constructor
  · rintro ⟨P, hp⟩
    exact ⟨P, (P.transforms_pure_iff_map_eq ρ ψ).mpr
      ((traceDistance_eq_zero_iff ..).mp (le_antisymm hp (traceDistance_nonneg ..)))⟩
  · rintro ⟨P, hp⟩
    exact .of_transforms hp

/-- Sequential LOCC errors add, including when a classical record is discarded. -/
theorem LOCCWithin.trans {ρ : Density (A ⊗ B)} {σ : Density (C ⊗ D)}
    {τ : Density (E ⊗ F)} {ε δ : ℝ} (h : ρ.LOCCWithin σ ε) (k : σ.LOCCWithin τ δ) :
    ρ.LOCCWithin τ (ε + δ) := by
  obtain ⟨P, hp⟩ := h
  obtain ⟨Q, hq⟩ := k
  refine ⟨P.seq Q, ?_⟩
  rw [LOCCProtocol.toChannel_seq, QuantumChannel.map_comp]
  exact (traceDistance_triangle _ (Q.toChannel.map σ) _).trans
    (add_le_add ((Q.toChannel.traceDistance_map_le _ _).trans hp) hq)

/-- Conversion at the specified block sizes, for all sufficiently large blocks at
each positive accuracy. -/
def ConvertsBlocks (ρ : Density (A ⊗ B)) (σ : Density (C ⊗ D)) (m k : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (ρ.bipartiteCopies (m n)).LOCCWithin (σ.bipartiteCopies (k n)) ε

/-- Blocks compose when the intermediate resource and its copy count agree. -/
theorem ConvertsBlocks.trans {ρ : Density (A ⊗ B)} {σ : Density (C ⊗ D)}
    {τ : Density (E ⊗ F)} {m k l : ℕ → ℕ}
    (h : ρ.ConvertsBlocks σ m k) (g : σ.ConvertsBlocks τ k l) : ρ.ConvertsBlocks τ m l := by
  intro ε he
  filter_upwards [h _ (half_pos he), g _ (half_pos he)] with n hn gn
  simpa only [add_halves] using hn.trans gn

/-- Keeping the input achieves exact conversion at every block length. -/
theorem ConvertsBlocks.refl (ρ : Density (A ⊗ B)) (m : ℕ → ℕ) : ρ.ConvertsBlocks ρ m m := by
  intro ε he
  exact Eventually.of_forall fun _ =>
    ⟨.terminal, by
      rw [LOCCProtocol.toChannel, QuantumChannel.map_id, traceDistance_self]
      exact he.le⟩

/-- The output yield in Bell pairs per source copy. -/
def IsDistillationRate (ρ : Density (A ⊗ B)) (R : ℝ) : Prop :=
  ∃ k : ℕ → ℕ, Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 R) ∧
    ρ.ConvertsBlocks bellDensity id k

/-- The input cost in Bell pairs per requested output copy. -/
def IsDilutionRate (ρ : Density (A ⊗ B)) (R : ℝ) : Prop :=
  ∃ k : ℕ → ℕ, Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 R) ∧
    bellDensity.ConvertsBlocks ρ k id

private theorem limit_nonneg {k : ℕ → ℕ} {R : ℝ}
    (h : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 R)) : 0 ≤ R :=
  ge_of_tendsto h (Eventually.of_forall fun _ => by positivity)

/-- Negative yields cannot be achieved. -/
theorem IsDistillationRate.nonneg {ρ : Density (A ⊗ B)} {R : ℝ} (h : ρ.IsDistillationRate R) :
    0 ≤ R := by
  obtain ⟨_, hk, _⟩ := h
  exact limit_nonneg hk

/-- Negative costs cannot be achieved. -/
theorem IsDilutionRate.nonneg {ρ : Density (A ⊗ B)} {R : ℝ} (h : ρ.IsDilutionRate R) :
    0 ≤ R := by
  obtain ⟨_, hk, _⟩ := h
  exact limit_nonneg hk

/-- Extended values make the supremum meaningful before proving a converse. -/
def distillableEntanglement (ρ : Density (A ⊗ B)) : ℝ≥0∞ :=
  ⨆ R : ℝ, ⨆ _ : ρ.IsDistillationRate R, ENNReal.ofReal R

/-- An empty family of achievable dilution rates has infinite cost. -/
def entanglementCost (ρ : Density (A ⊗ B)) : ℝ≥0∞ :=
  ⨅ R : ℝ, ⨅ _ : ρ.IsDilutionRate R, ENNReal.ofReal R

/-- Every attainable yield is a lower bound for distillable entanglement. -/
theorem IsDistillationRate.le {ρ : Density (A ⊗ B)} {R : ℝ} (h : ρ.IsDistillationRate R) :
    ENNReal.ofReal R ≤ ρ.distillableEntanglement :=
  le_iSup_of_le R (le_iSup_of_le h le_rfl)

/-- Every feasible consumption rate is an upper bound for cost. -/
theorem IsDilutionRate.ge {ρ : Density (A ⊗ B)} {R : ℝ} (h : ρ.IsDilutionRate R) :
    ρ.entanglementCost ≤ ENNReal.ofReal R :=
  iInf_le_of_le R (iInf_le_of_le h le_rfl)

/-- Discarding all inputs achieves zero yield without postselection. -/
theorem isDistillationRate_zero (ρ : Density (A ⊗ B)) : ρ.IsDistillationRate 0 := by
  refine ⟨fun _ => 0, by simp, fun ε he => Eventually.of_forall fun n => ?_⟩
  obtain ⟨P, hp⟩ := (isSeparable_tensor tensorUnit tensorUnit).exists_LOCC_replacement
    (Qudit.tensorCopies A n) (Qudit.tensorCopies B n)
  refine ⟨P, ?_⟩
  change (P.toChannel.map (ρ.bipartiteCopies n)).traceDistance (tensorUnit.tensor tensorUnit) ≤ ε
  rw [hp, QuantumChannel.map_replacement, traceDistance_self]
  exact he.le

/-- A Bell pair can be kept as one Bell pair in either direction. -/
theorem bell_rates_one : bellDensity.IsDistillationRate 1 ∧ bellDensity.IsDilutionRate 1 := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_self (by positivity : (n : ℝ) ≠ 0)).symm
  exact ⟨⟨id, h, .refl _ _⟩, ⟨id, h, .refl _ _⟩⟩

end Qudit.Density
