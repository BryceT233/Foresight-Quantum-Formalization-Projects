/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Degradation.IsometryRecovery
public import FQFP.CQM.Qudit.Channel.Dilation.StinespringUniqueness

/-!
# Degradability is independent of the Stinespring dilation

For a channel with positive-dimensional input, all Stinespring complements are equivalent
under CPTP postprocessing. Both degradability and antidegradability can consequently be tested
using any dilation. The general directional theorem also covers zero-dimensional systems:
a simulation exists precisely when there exists a channel between the environments.
-/

@[expose] public section

open CategoryTheory DaggerCategory

namespace Qudit.QuantumChannel

noncomputable section

variable {H K E F : Qudit} {Φ : QuantumChannel H K}

/-- A channel with a positive-dimensional input has a positive-dimensional output. -/
lemma finrank_pos_of_input (Γ : QuantumChannel E F) (h : 0 < Module.finrank ℂ E.state) :
    0 < Module.finrank ℂ F.state := by
  by_contra hz
  have : Subsingleton F.state := Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos hz)
  exact isEmptyElim (Γ.map (Density.maximallyMixed E h.ne'))

/-- A channel exists exactly when a positive-dimensional input has a positive-dimensional
output. From a zero-dimensional input the unique linear map is isometric. -/
lemma nonempty_iff_finrank_pos (E F : Qudit) :
    Nonempty (QuantumChannel E F) ↔
      (0 < Module.finrank ℂ E.state → 0 < Module.finrank ℂ F.state) := by
  refine ⟨fun ⟨Γ⟩ => Γ.finrank_pos_of_input, fun h => ?_⟩
  by_cases hE : 0 < Module.finrank ℂ E.state
  · exact ⟨replacement E (Density.maximallyMixed F (h hE).ne')⟩
  · have hd : Module.finrank ℂ E.state ≤ Module.finrank ℂ F.state := by lia
    exact ⟨ofIsometry (ofLinearIsometry (LinearIsometry.ofFinrankLE hd))⟩

/-- On zero-dimensional input, any channel between the outputs witnesses degradation. -/
theorem isDegradableTo_iff_nonempty_of_finrank_eq_zero
    (Γ : QuantumChannel H E) (Ψ : QuantumChannel H F) (hH : Module.finrank ℂ H.state = 0) :
    Γ.IsDegradableTo Ψ ↔ Nonempty (QuantumChannel E F) := by
  refine ⟨fun ⟨D, _⟩ ↦ ⟨D⟩, fun ⟨D⟩ ↦ ?_⟩
  have : Subsingleton H.state := Module.finrank_zero_iff.mp hH
  exact ⟨D, QuantumChannel.ext (Subsingleton.elim _ _)⟩

namespace Dilation

/-- One Stinespring complement degrades to another exactly when a channel from the first
environment to the second exists. This includes the case of a zero-dimensional input. -/
theorem isDegradableTo_complementary_iff (d : Φ.Dilation E) (d' : Φ.Dilation F) :
    d.complementary.IsDegradableTo d'.complementary ↔ Nonempty (QuantumChannel E F) := by
  refine ⟨fun ⟨D, _⟩ => ⟨D⟩, fun ⟨Γ⟩ => ?_⟩
  rcases le_total (Module.finrank ℂ E.state) (Module.finrank ℂ F.state) with h | h
  · obtain ⟨J, hJ, he⟩ := d.exists_isometry d' h
    exact ⟨ofIsometry J, (d.complementary_eq_comp_of_intertwines d' J he).symm⟩
  · obtain ⟨J, hJ, he⟩ := d'.exists_isometry d h
    obtain ⟨D, hD⟩ := exists_leftInverse_ofIsometry J Γ
    refine ⟨D, ?_⟩
    rw [d'.complementary_eq_comp_of_intertwines d J he, ← comp_assoc, hD, id_comp]

/-- The chosen complementary channel degrades to the complement of any explicit dilation. -/
theorem chosen_complementary_isDegradableTo (d : Φ.Dilation E) :
    Φ.complementary.IsDegradableTo d.complementary := by
  apply (Φ.dilation.isDegradableTo_complementary_iff d).mpr
  refine (nonempty_iff_finrank_pos _ E).mpr fun h ↦ ?_
  rw [finrank_std] at h
  exact d.complementary.finrank_pos_of_input (pos_of_mul_pos_right h (Nat.zero_le _))

/-- Two Stinespring complements are mutually degradable exactly when their environments
are both positive-dimensional or both zero-dimensional. -/
theorem mutuallyDegradable_complementary_iff (d : Φ.Dilation E) (d' : Φ.Dilation F) :
    (d.complementary.IsDegradableTo d'.complementary ∧
      d'.complementary.IsDegradableTo d.complementary) ↔
      (0 < Module.finrank ℂ E.state ↔ 0 < Module.finrank ℂ F.state) := by
  rw [d.isDegradableTo_complementary_iff, d'.isDegradableTo_complementary_iff,
    nonempty_iff_finrank_pos, nonempty_iff_finrank_pos]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun h => ⟨h.mp, h.mpr⟩⟩

/-- Replacing the dilation preserves both postprocessing tests whenever the two environments
agree on whether they have positive dimension. This also applies to zero-dimensional inputs. -/
theorem degradation_iffs (d : Φ.Dilation E) (d' : Φ.Dilation F)
    (hdim : 0 < Module.finrank ℂ E.state ↔ 0 < Module.finrank ℂ F.state) :
    (Φ.IsDegradableTo d.complementary ↔ Φ.IsDegradableTo d'.complementary) ∧
      (d.complementary.IsDegradableTo Φ ↔ d'.complementary.IsDegradableTo Φ) := by
  obtain ⟨h, h'⟩ := (d.mutuallyDegradable_complementary_iff d').mpr hdim
  exact ⟨⟨fun hΦ => hΦ.trans h, fun hΦ => hΦ.trans h'⟩,
    ⟨fun hΦ => h'.trans hΦ, fun hΦ => h.trans hΦ⟩⟩

private lemma environment_finrank_pos_iff (d : Φ.Dilation E) (d' : Φ.Dilation F)
    (h : 0 < Module.finrank ℂ H.state) :
    0 < Module.finrank ℂ E.state ↔ 0 < Module.finrank ℂ F.state :=
  iff_of_true (d.complementary.finrank_pos_of_input h) (d'.complementary.finrank_pos_of_input h)

/-- Any two dilations of a channel with nontrivial input have mutually degradable complements. -/
theorem mutuallyDegradable_complementary (d : Φ.Dilation E) (d' : Φ.Dilation F)
    (h : 0 < Module.finrank ℂ H.state) :
    d.complementary.IsDegradableTo d'.complementary ∧
      d'.complementary.IsDegradableTo d.complementary :=
  (d.mutuallyDegradable_complementary_iff d').mpr (d.environment_finrank_pos_iff d' h)

/-- Degradability can be checked against the complement of any explicit dilation. -/
theorem isDegradable_iff (d : Φ.Dilation E) (hH : 0 < Module.finrank ℂ H.state) :
    Φ.IsDegradable ↔ Φ.IsDegradableTo d.complementary :=
  (Φ.dilation.degradation_iffs d (Φ.dilation.environment_finrank_pos_iff d hH)).1

/-- Antidegradability can be checked against the complement of any explicit dilation. -/
theorem isAntidegradable_iff (d : Φ.Dilation E) (hH : 0 < Module.finrank ℂ H.state) :
    Φ.IsAntidegradable ↔ d.complementary.IsDegradableTo Φ :=
  (Φ.dilation.degradation_iffs d (Φ.dilation.environment_finrank_pos_iff d hH)).2

/-- An explicit complement degrades to the original channel exactly when the channel is
antidegradable and there exists a channel from the environment to the output. -/
theorem complementary_isDegradableTo_self_iff (d : Φ.Dilation E) :
    d.complementary.IsDegradableTo Φ ↔ Φ.IsAntidegradable ∧ Nonempty (QuantumChannel E K) := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨d.chosen_complementary_isDegradableTo.trans ⟨D, hD⟩, ⟨D⟩⟩
  · rintro ⟨hΦ, hEK⟩
    by_cases hH : 0 < Module.finrank ℂ H.state
    · exact (d.isAntidegradable_iff hH).mp hΦ
    · exact (isDegradableTo_iff_nonempty_of_finrank_eq_zero _ _ (Nat.eq_zero_of_not_pos hH)).mpr hEK

end Dilation

end

end Qudit.QuantumChannel
