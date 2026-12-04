/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Circuit.QDrift

/-!
# Public qDRIFT compiler certificates
-/

open QuantumProgram Qudit Qudit.QuantumChannel

noncomputable section

variable {H : Qudit} {ι : Type*} [Fintype ι]

-- Loose tolerance selects a single gate. The error concerns this same ensemble of programs.
example (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i)
    (hK : ∀ i, ‖(K i).val‖ ≤ 1) (t ε : ℝ) (ha : (∑ i, h i) * t ≠ 0)
    (hloose : 2 * ((∑ i, h i) * t) ^ 2 < ε) :
    let n := qDriftSteps (∑ i, h i) t ε
    let Φ := ∑ ω : Fin n → ι, (qDriftPathWeight h ω : ℂ) •
      (UnitaryProgram.sequence (qDriftGates K h t ω)).toChannel.toSuperoperator
    (Φ - (ofUnitary (hamiltonianRotation (∑ i, h i • K i) t)).toSuperoperator).diamondNorm / 2 ≤ ε ∧
      ∀ ω : Fin n → ι, (qDriftGates K h t ω).length = 1 := by
  have hε := lt_of_le_of_lt (by positivity : 0 ≤ 2 * ((∑ i, h i) * t) ^ 2) hloose
  obtain ⟨herr, _, havg, hpath⟩ := qDrift_precision_and_cost K h hh hK t hε
  dsimp only
  exact ⟨havg ▸ herr, fun ω => (hpath ω).1.trans (qDriftSteps_eq_one ha hε hloose.le)⟩

-- The unrounded count is 4/3 for this negative time.
example : qDriftSteps 4 (-1 / 4) (3 / 2) = 2 := by
  apply (Nat.ceil_eq_iff (by decide : 2 ≠ 0)).mpr
  norm_num

-- The second chronological gate acts on the left for arbitrary Hamiltonians.
example (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ) (t : ℝ) (ω : Fin 2 → ι) :
    let τ := (∑ i, h i) * (t / 2)
    (UnitaryProgram.sequence (qDriftGates K h t ω)).toOperator =
      (hamiltonianRotation (K (ω 1)) τ).val * (hamiltonianRotation (K (ω 0)) τ).val := by
  rw [toOperator_sequence_qDriftGates]
  simp [qDriftPathUnitary, unitaryPath, List.ofFn_succ]

private lemma empty_compilation (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ)
    (hh : ∀ i, 0 ≤ h i) (t ε : ℝ) (ha : (∑ i, h i) * t = 0) :
    qDriftAverage K h hh t ε = QuantumChannel.id H ∧
      ∀ ω : Fin (qDriftSteps (∑ i, h i) t ε) → ι, qDriftGates K h t ω = [] := by
  have hn := qDriftSteps_eq_zero ha ε
  exact ⟨qDriftAverage_eq_id_of_steps_zero K h hh t ε hn,
    fun ω => List.length_eq_zero_iff.mp ((length_qDriftGates K h t ω).trans hn)⟩

example (K : Fin 0 → selfAdjoint (Operator H)) (h : Fin 0 → ℝ) (t ε : ℝ) :
    qDriftAverage K h (fun i => i.elim0) t ε = QuantumChannel.id H :=
  (empty_compilation K h (fun i => i.elim0) t ε (by simp)).1

example (K : ι → selfAdjoint (Operator H)) (t ε : ℝ) :
    qDriftAverage K (fun _ => 0) (fun _ => le_rfl) t ε = QuantumChannel.id H :=
  (empty_compilation K _ _ t ε (by simp)).1

example (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i) (ε : ℝ) :
    qDriftAverage K h hh 0 ε = QuantumChannel.id H ∧
      ∀ ω : Fin (qDriftSteps (∑ i, h i) 0 ε) → ι, qDriftGates K h 0 ω = [] :=
  empty_compilation K h hh 0 ε (mul_zero _)

-- A change of alphabet leaves both cost and one-step law invariant.
example {κ : Type*} [Fintype κ] (e : κ ≃ ι) (K : ι → selfAdjoint (Operator H))
    (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i) (hp : 0 < ∑ i, h i) (s ε : ℝ) :
    qDriftSteps (∑ j, h (e j)) s ε = qDriftSteps (∑ i, h i) s ε ∧
      qDriftStep (fun j => K (e j)) (fun j => h (e j)) (fun j => hh (e j))
        (by rwa [e.sum_comp h]) s = qDriftStep K h hh hp s :=
  ⟨by rw [e.sum_comp h], qDriftStep_reindex e K h hh hp s⟩

-- Split strength 4 into 1 and 3 while leaving the other Hamiltonian's strength 2 intact.
private def copies (b : Bool) : ℕ := if b then 1 else 2

private def strength (b : Bool) (j : Fin (copies b)) : ℝ :=
  if b then 2 else if j.val = 0 then 1 else 3

private lemma strength_nonneg (b j) : 0 ≤ strength b j := by
  unfold strength
  split
  · norm_num
  · split <;> norm_num

private lemma strength_total : ∑ b, ∑ j, strength b j = 6 := by
  rw [Fintype.sum_bool]
  change (∑ _ : Fin 1, (2 : ℝ)) + (∑ j : Fin 2, if j.val = 0 then 1 else 3) = 6
  norm_num [Fin.sum_univ_two]

example (K : Bool → selfAdjoint (Operator H)) (t ε : ℝ) :
    let w := fun x : (b : Bool) × Fin (copies b) => strength x.1 x.2
    qDriftSteps (∑ x, w x) t ε = qDriftSteps 6 t ε ∧
      qDriftStep (fun x => K x.1) w (fun x => strength_nonneg x.1 x.2)
        (by rw [Fintype.sum_sigma' strength, strength_total]; norm_num) t =
      qDriftStep K (fun b => ∑ j, strength b j)
        (fun b => Finset.sum_nonneg fun j _ => strength_nonneg b j)
        (by rw [strength_total]; norm_num) t := by
  exact ⟨by dsimp only; rw [Fintype.sum_sigma' strength, strength_total],
    qDriftStep_split K strength strength_nonneg _ t⟩

#print axioms QuantumProgram.qDrift_precision_and_cost
#print axioms Qudit.qDriftStep_split
#print axioms Qudit.qDriftSteps_le_card_rate
