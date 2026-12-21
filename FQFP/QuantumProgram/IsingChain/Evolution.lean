/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for the field and interaction layers of the open Ising chain.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Register/TFIM.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.IsingChain.Circuit

/-!
# Operator semantics of an Ising slice

The two commuting layers of the physical circuit implement the exponentials of the
transverse field and the nearest-neighbor interaction, respectively.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit NormedSpace

namespace QuantumProgram.IsingChain

noncomputable section

variable {e : ℕ}

/-- Pauli X on one site, expressed in the qudit operator algebra. -/
def siteX (i : Fin (e + 1)) : Operator (tensorCopies Qubit (e + 1)) :=
  siteOp Qubit e i Qubit.pauliX.asHom.hom

/-- Pauli Z on one site. -/
def siteZ (i : Fin (e + 1)) : Operator (tensorCopies Qubit (e + 1)) :=
  siteOp Qubit e i Qubit.pauliZ.asHom.hom

/-- The interaction on an open edge has one Pauli Z on each endpoint. -/
def edgeZZ (j : Fin e) : Operator (tensorCopies Qubit (e + 1)) := siteZ j.castSucc * siteZ j.succ

/-- Transverse field with independent signed coefficients. -/
def fieldHamiltonian (h : Fin (e + 1) → ℝ) : Operator (tensorCopies Qubit (e + 1)) :=
  ∑ i, (h i : ℂ) • siteX i

/-- Open-chain interaction with independent signed nearest-neighbor couplings. -/
def interactionHamiltonian (J : Fin e → ℝ) : Operator (tensorCopies Qubit (e + 1)) :=
  ∑ j, (J j : ℂ) • edgeZZ j

private theorem commute_same_pauli (A : Operator Qubit) (i j : Fin (e + 1)) :
    Commute (siteOp Qubit e i A) (siteOp Qubit e j A) := by
  rcases eq_or_ne i j with rfl | h
  · exact Commute.refl _
  · exact commute_siteOp e h A A

private theorem commute_edges (j k : Fin e) : Commute (edgeZZ j) (edgeZZ k) :=
  ((commute_same_pauli _ _ _).mul_right (commute_same_pauli _ _ _)).mul_left
    ((commute_same_pauli _ _ _).mul_right (commute_same_pauli _ _ _))

private theorem adjacent_zz (j : Fin e) :
    adjacentOp Qubit e j pauliZZHamiltonian.val = edgeZZ j :=
  adjacentOp_tensor Qubit e j pauliZHamiltonian.val pauliZHamiltonian.val

local notation "phase" => fun (δ : ℝ) => (-Complex.I) * (δ : ℂ)

private theorem site_rotation (i : Fin (e + 1)) (c δ : ℝ) :
    (Gate.program (.rx i (2 * c * δ))).toOperator =
      exp (phase δ • ((c : ℂ) • siteX i)) := by
  rw [Gate.toOperator_rx, smul_smul]
  exact liftHamiltonianGate_eq_exp (siteOp Qubit e i) pauliXHamiltonian c δ

private theorem edge_rotation (j : Fin e) (c δ : ℝ) :
    (program (edgeGates j (2 * c * δ))).toOperator =
      exp (phase δ • ((c : ℂ) • edgeZZ j)) := by
  change StraightLine.denote Gate.program (edgeGates j (2 * c * δ)) = _
  rw [edgeGates, StraightLine.denote_cons, StraightLine.denote_pair, Gate.toOperator_cnot,
    Gate.toOperator_rz, smul_smul]
  simpa only [map_mul, Operator.oneTensorHom_apply, adjacentOp_right, StarAlgHom.map_exp,
    map_smul, adjacent_zz] using congrArg (adjacentOp Qubit e j) (cnot_rz_cnot_eq_exp_pauliZZ c δ)

private theorem amplitude_empty :
    (program ([] : List (Gate e))).toOperator = 1 := rfl

/-- Gates for commuting terms realize the exponential of the weighted Hamiltonian. -/
private theorem amplitude_layer {m : ℕ} (gs : Fin m → List (Gate e))
    (A : Fin m → Operator (tensorCopies Qubit (e + 1))) (c : Fin m → ℝ) (δ : ℝ)
    (hgate : ∀ i, (program (gs i)).toOperator = exp (phase δ • ((c i : ℂ) • A i)))
    (hc : ∀ i j, Commute (A i) (A j)) :
    (program (List.ofFn gs).flatten).toOperator = exp (phase δ • ∑ i, (c i : ℂ) • A i) := by
  let : NormedAlgebra ℚ (Operator (tensorCopies Qubit (e + 1))) :=
    .restrictScalars ℚ ℂ _
  induction m with
  | zero => simp [amplitude_empty]
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, toOperator_append, hgate, Fin.sum_univ_succ,
      smul_add, add_comm (_ • _), exp_add_of_commute]
    · rw [ih (fun i => gs i.succ) (fun i => A i.succ) (fun i => c i.succ)
        (fun i => hgate i.succ) (fun i j => hc i.succ j.succ)]
    · rw [Finset.smul_sum]
      refine Commute.sum_left _ _ _ fun i _ => ?_
      simp only [smul_smul]
      exact ((hc i.succ 0).smul_left _).smul_right _

/-- The native site rotations realize the full field exponential. -/
theorem toOperator_fieldGates (h : Fin (e + 1) → ℝ) (δ : ℝ) :
    (program (fieldGates h δ)).toOperator = exp (phase δ • fieldHamiltonian h) := by
  let g (i : Fin (e + 1)) := Gate.rx i (2 * h i * δ)
  have fields := amplitude_layer (fun i => [g i]) siteX h δ
    (fun i => site_rotation i (h i) δ) (commute_same_pauli Qubit.pauliX.asHom.hom)
  rw [List.ofFn_comp' g (fun x => [x]), ← List.flatMap_def, List.flatMap_singleton'] at fields
  exact fields

/-- The parity gadgets realize the full interaction exponential. -/
theorem toOperator_interactionGates (J : Fin e → ℝ) (δ : ℝ) :
    (program (interactionGates J δ)).toOperator = exp (phase δ • interactionHamiltonian J) :=
  amplitude_layer (fun j => edgeGates j (2 * J j * δ)) edgeZZ J δ
    (fun j => edge_rotation j (J j) δ) commute_edges

/-- A physical slice applies the field exponential first and the interaction exponential second. -/
theorem toOperator_slice (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (δ : ℝ) :
    (program (slice h J δ)).toOperator =
      exp (phase δ • interactionHamiltonian J) *
        exp (phase δ • fieldHamiltonian h) := by
  rw [slice, toOperator_append, toOperator_fieldGates, toOperator_interactionGates]

/-- Repeating the same instruction list realizes the corresponding operator power. -/
theorem toOperator_circuit (h : Fin (e + 1) → ℝ) (J : Fin e → ℝ) (t : ℝ) (r : ℕ) :
    (program (circuit h J t r)).toOperator =
      (exp (phase (t / r) • interactionHamiltonian J) *
        exp (phase (t / r) • fieldHamiltonian h)) ^ r := by
  rw [circuit, toOperator_replicate, toOperator_slice]

end

end QuantumProgram.IsingChain
