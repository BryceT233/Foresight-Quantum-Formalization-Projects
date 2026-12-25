/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

/-
the-matter-lab/fqchem @ a4e0da36f74e29b52dd3681a57dc1938bb3d0b36
FQChem/Complexity/ElectronicStructurePauli.lean: extendWord, localExpansion_kernel,
localExpansion_size and localExpansion_strength motivate extendWord, sum_terms,
size_le and sum_abs_le. We use ordered register embeddings and operator norms.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.CQM.Qudit.Measurement.Observable
public import FQFP.QuantumProgram.Register.HamiltonianLayer
public import FQFP.QuantumProgram.Circuit.PauliString.Guarantees

/-! # Local Pauli expansions and elementary simulation

Expand each qubit interaction before embedding it. Terms may overlap, and equal
words from distinct interactions remain separate in the simulation schedule.
-/

@[expose] public noncomputable section

open Qudit Qudit.PauliString

namespace QuantumProgram.PauliString

variable {n k m : ℕ}

/-- Pad a Pauli word by identities off the ordered register. -/
def extendWord (r : Fin k ↪ Fin n) (p : Fin k → Fin 4) : Fin n → Fin 4 :=
  Function.extend r p 0

private lemma mem_sites {r : Fin k ↪ Fin n} {p : Fin k → Fin 4} {i : Fin n}
    (hi : extendWord r p i ≠ 0) : ∃ j, r j = i := by
  by_contra h
  exact hi (Function.extend_apply' _ _ _ h)

/-- Padding uses at most the original register width. -/
theorem weight_extendWord_le (r : Fin k ↪ Fin n) (p : Fin k → Fin 4) :
    weight (extendWord r p) ≤ k := by
  have hs : support (extendWord r p) ⊆ Finset.univ.map r := by
    intro i hi
    obtain ⟨j, hj⟩ := mem_sites (Finset.mem_filter.mp hi).2
    exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩
  simpa [weight] using Finset.card_le_card hs

/-- Ordered embedding agrees with identity padding even on permuted sites. -/
theorem orderedLift_toOperator (r : Fin k ↪ Fin n) (p : Fin k → Fin 4) :
    orderedLift (fun _ => Qubit) r (toOperator p) = toOperator (extendWord r p) := by
  have aux (l : List (Fin k)) :
      orderedLift (fun _ => Qubit) r (siteProduct p l) =
        siteProduct (extendWord r p) (l.map r) := by
    induction l with
    | nil => simp [siteProduct]
    | cons i l ih =>
      rw [List.map_cons, siteProduct, siteProduct, map_mul, ih,
        show extendWord r p (r i) = p i from r.injective.extend_apply _ _ _]
      exact congrArg (· * siteProduct (extendWord r p) (l.map r))
        (orderedLift_trans (fun _ => Qubit) r (wire i) _).symm
  rw [← siteProduct_eq p (List.finRange k) (List.nodup_finRange _) (by simp), aux]
  apply siteProduct_eq _ _ ((List.nodup_finRange _).map r.injective)
  intro i hi
  obtain ⟨j, rfl⟩ := mem_sites hi
  exact List.mem_map.mpr ⟨j, by simp, rfl⟩

namespace LocalExpansion

variable (T : Fin m → LocalHamiltonianTerm (fun _ : Fin n => Qubit) k)

/-- The input Hamiltonian on the full register. -/
def hamiltonian : Observable (RegisterSpace n) :=
  ⟨∑ j, (T j).lifted, by
    change star (∑ j, (T j).lifted) = _
    simp only [star_sum, LocalHamiltonianTerm.lifted, ← map_star, fun j => (T j).op.prop.star_eq]⟩

/-- One index per local Pauli word, including scalar terms. -/
abbrev Index := Σ j : Fin m, Fin (4 ^ (T j).arity)

/-- Number of terms before any cancellation. -/
def size := Fintype.card (Index T)

/-- One enumeration shared by the coefficient and word arrays. -/
def index : Fin (size T) ≃ Index T := (Fintype.equivFin _).symm

/-- Each interaction is expanded only on its own sites. -/
def word (i : Fin (size T)) : Fin n → Fin 4 :=
  extendWord (T (index T i).1).sites (words _ (index T i).2)

/-- A fixed real expansion on the local space, independent of time and tolerance. -/
def coefficients (j : Fin m) : (Fin (T j).arity → Fin 4) → ℝ :=
  (exists_terms (n := (T j).arity) (T j).op).choose

/-- The coefficient of the indexed padded word. -/
def coeff (i : Fin (size T)) : ℝ :=
  coefficients T (index T i).1 (words _ (index T i).2)

theorem size_le : size T ≤ m * 4 ^ k := by
  rw [size, Fintype.card_sigma]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    Nat.pow_le_pow_right (by decide : 0 < 4) (T j).arity_le

theorem weight_le (i : Fin (size T)) : weight (word T i) ≤ k :=
  (weight_extendWord_le _ _).trans (T (index T i).1).arity_le

/-- Reconstruct the original operator, with no disjointness assumption. -/
theorem sum_terms :
    ∑ i, term (word T i) (coeff T i) = hamiltonian T := by
  apply Subtype.ext
  rw [show (∑ i, term (word T i) (coeff T i)).val =
      ∑ i, (term (word T i) (coeff T i)).val from
    map_sum (selfAdjoint (Operator (RegisterSpace n))).subtype _ _]
  let f := fun u : Index T => orderedLift (fun _ => Qubit) (T u.1).sites
    (terms (coefficients T u.1) u.2).val
  have he (i : Fin (size T)) : (term (word T i) (coeff T i)).val = f (index T i) := by
    simp only [f, terms, term, word, coeff, map_smul, orderedLift_toOperator]
  simp_rw [he]
  rw [Equiv.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [f]
  let L := orderedLift (fun _ => Qubit) (T j).sites
  exact (map_sum L (fun i => (terms (coefficients T j) i).val) Finset.univ).symm.trans
    (congrArg L (exists_terms (n := (T j).arity) (T j).op).choose_spec)

private theorem sum_coeff (f : ℝ → ℝ) :
    ∑ i, f (coeff T i) = ∑ j, ∑ g, f (coefficients T j g) := by
  let F := fun u : Index T => f (coefficients T u.1 (words _ u.2))
  change ∑ i, F (index T i) = _
  rw [Equiv.sum_comp, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun j _ =>
    (words _).sum_comp (fun g => f (coefficients T j g))

/-- Each contraction contributes at most one to the variance numerator. -/
theorem sum_sq_le : ∑ i, coeff T i ^ 2 ≤ (m : ℝ) := by
  rw [sum_coeff T (fun x => x ^ 2)]
  have h (j : Fin m) : ∑ g, coefficients T j g ^ 2 ≤ 1 :=
    (sum_sq_coeff_le _ _ (exists_terms (n := (T j).arity) (T j).op).choose_spec).trans
      (pow_le_one₀ (norm_nonneg _) (T j).norm_le)
  simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => h j

/-- Total strength retains the individual widths and operator norms. -/
theorem sum_abs_le :
    ∑ i, |coeff T i| ≤ ∑ j, 2 ^ (T j).arity * ‖(T j).op.val‖ := by
  rw [sum_coeff T abs]
  exact Finset.sum_le_sum fun j _ =>
    sum_abs_coeff_le _ _ (exists_terms (n := (T j).arity) (T j).op).choose_spec

theorem sum_abs_le_uniform : ∑ i, |coeff T i| ≤ m * (2 : ℝ) ^ k := by
  refine (sum_abs_le T).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    (mul_le_of_le_one_right (by positivity : 0 ≤ (2 : ℝ) ^ (T j).arity) (T j).norm_le).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (T j).arity_le)

/-- The selected number of slices is bounded in terms of locality alone. -/
theorem steps_le (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    trotterSteps (fun i => term (word T i) (coeff T i)) t ε ≤
      max 1 ⌈t ^ 2 * (m * (2 : ℝ) ^ k) ^ 2 / ε⌉₊ := by
  let h := fun i => term (word T i) (coeff T i)
  have hs : ∑ i, ‖(h i).val‖ ≤ m * (2 : ℝ) ^ k := by
    exact (Finset.sum_le_sum fun i _ => norm_term_le (word T i) (coeff T i)).trans
      (sum_abs_le_uniform T)
  apply max_le_max le_rfl
  apply Nat.ceil_mono
  apply div_le_div_of_nonneg_right _ hε.le
  exact (trotterErrorConstant_le_sq h t).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) (sq_nonneg _))

open Parametric

/-- The same elementary list simulates the original Hamiltonian and meets the local
gate and depth budgets. Scalar phases contribute to length but consume no wire layer. -/
theorem simulation (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let r := trotterSteps (fun i => term (word T i) (coeff T i)) t ε
    let xs := trotterGates (word T) (coeff T) t r
    let b := 2 * (k - 1) + (4 * k + 1)
    StraightLine.Accuracy Instruction.program xs (hamiltonianRotation (hamiltonian T) t) ε ∧
      cnotCount xs ≤ r * (m * 4 ^ k * (2 * (k - 1))) ∧
      xs.countP isSingle ≤ r * (m * 4 ^ k * (4 * k + 1)) ∧
      xs.length ≤ r * (m * 4 ^ k * (b + 1)) ∧
      StraightLine.depth Instruction.operands xs ≤ r * (m * 4 ^ k * b) := by
  intro r xs b
  have ha := (trotterGates_guarantees (word T) (coeff T) t hε).1
  rw [sum_terms] at ha
  obtain ⟨hc, hs, hl⟩ := trotterGates_cost_le (word T) (coeff T) t r k (weight_le T)
  have bound (a : ℕ) := Nat.mul_le_mul_left r (Nat.mul_le_mul_right a (size_le T))
  refine ⟨ha, hc.trans (bound _), hs.trans (bound _), hl.trans (bound _), ?_⟩
  refine (depth_le_cnot_add_single xs).trans ((add_le_add hc hs).trans ?_)
  rw [← Nat.left_distrib, ← Nat.left_distrib]
  exact bound b

end LocalExpansion

end QuantumProgram.PauliString
