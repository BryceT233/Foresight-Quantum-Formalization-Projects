/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Composite
public import FQFP.QuantumProgram.Circuit.Basic
import FQFP.Analysis.CStarAlgebra.UnitaryError

/-!
# Qudit semantics of unitary programs

A program's unitary denotation acts on amplitudes by its underlying linear map
and on density operators by conjugation.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit

namespace QuantumProgram.Register

variable {H S : Qudit}

/-- Extending a register into the left tensor factor tensors its operator with the identity. -/
theorem endAlgEquiv_liftEnd_left (r : Register H S) (K : Qudit) (A : End S) :
    endAlgEquiv (H ⊗ K) (r.left.liftEnd A) =
      Operator.tensorOneHom H K (endAlgEquiv H (r.liftEnd A)) := rfl

/-- Extending a register into the right tensor factor tensors the identity with its operator. -/
theorem endAlgEquiv_liftEnd_right (r : Register H S) (K : Qudit) (A : End S) :
    endAlgEquiv (K ⊗ H) (r.right.liftEnd A) =
      Operator.oneTensorHom K H (endAlgEquiv H (r.liftEnd A)) := rfl

end QuantumProgram.Register

namespace QuantumProgram.UnitaryProgram

variable {H : Qudit}

/-- A program acts on density operators by its unitary channel. -/
noncomputable def toChannel (p : UnitaryProgram H) : QuantumChannel H H :=
  QuantumChannel.ofIsometry p.denoteHom

/-- The qudit operator acting on amplitudes of the whole memory. -/
noncomputable def toOperator (p : UnitaryProgram H) : Qudit.Operator H :=
  endAlgEquiv H p.denoteEnd

/-- The operator of a program bundled with its unitarity proof. -/
noncomputable def unitaryOperator (p : UnitaryProgram H) : unitary (Operator H) :=
  let e : End H ≃⋆ₐ[ℂ] Operator H := .ofAlgEquiv (endAlgEquiv H) endAlgEquiv_star
  ⟨p.toOperator, Unitary.map_mem e p.denoteEnd_mem_unitary⟩

/-- Lift a local unitary endomorphism through a unital star-algebra homomorphism. -/
noncomputable def liftGate {S H : Qudit} (F : Operator S →⋆ₐ[ℂ] Operator H)
    (U : End S) [DaggerCategory.IsUnitary U.asHom] : UnitaryProgram H :=
  let e (K : Qudit) : End K ≃⋆ₐ[ℂ] Operator K :=
    .ofAlgEquiv (endAlgEquiv K) endAlgEquiv_star
  let lift := ((e S).arrowCongr (e H)).symm F
  haveI : DaggerCategory.IsUnitary (lift U).asHom :=
    (End.mem_unitary_iff _).mp (Unitary.map_mem lift ((End.mem_unitary_iff U).mpr inferInstance))
  .gate .whole (lift U)

/-- Lift a local gate supplied as a unitary morphism. -/
noncomputable abbrev liftGateHom {S H : Qudit} (F : Operator S →⋆ₐ[ℂ] Operator H)
    (U : S ⟶ S) [DaggerCategory.IsUnitary U] : UnitaryProgram H :=
  liftGate F (.of U)

/-- A lifted gate acts by its specified operator embedding. -/
theorem toOperator_liftGate {S H : Qudit} (F : Operator S →⋆ₐ[ℂ] Operator H)
    (U : End S) [DaggerCategory.IsUnitary U.asHom] :
    (liftGate F U).toOperator = F (endAlgEquiv S U) := rfl

/-- Two lifted gate instructions agree if their global operators agree. -/
theorem liftGate_eq_of_operator_eq {S T H : Qudit}
    (F : Operator S →⋆ₐ[ℂ] Operator H) (G : Operator T →⋆ₐ[ℂ] Operator H)
    (U : End S) (V : End T) [DaggerCategory.IsUnitary U.asHom] [DaggerCategory.IsUnitary V.asHom]
    (h : F (endAlgEquiv S U) = G (endAlgEquiv T V)) : liftGate F U = liftGate G V := by
  have he := (toOperator_liftGate F U).trans (h.trans (toOperator_liftGate G V).symm)
  dsimp only [liftGate]
  congr 1
  exact (endAlgEquiv H).injective he

/-- Linear operator semantics of a lifted unitary morphism. -/
theorem toOperator_liftGateHom {S H : Qudit} (F : Operator S →⋆ₐ[ℂ] Operator H)
    (U : S ⟶ S) [DaggerCategory.IsUnitary U] : (liftGateHom F U).toOperator = F U.hom :=
  toOperator_liftGate F (.of U)

/-- Interpret a gate on a register as a linear operator on memory. -/
theorem toOperator_gate {S : Qudit} (r : Register H S) (U : End S)
    [DaggerCategory.IsUnitary U.asHom] :
    (gate r U).toOperator = endAlgEquiv H (r.liftEnd U) := rfl

/-- Linear operator semantics of a gate supplied as a morphism. -/
theorem toOperator_gateHom {S : Qudit} (r : Register H S) (U : S ⟶ S)
    [DaggerCategory.IsUnitary U] :
    (gateHom r U).toOperator = endAlgEquiv H (r.liftEnd (.of U)) :=
  toOperator_gate r (.of U)

/-- The first gate executed is the rightmost factor in the operator product. -/
theorem toOperator_sequence (ps : List (UnitaryProgram H)) :
    (sequence ps).toOperator = (ps.reverse.map toOperator).prod := by
  change endAlgEquiv H (sequence ps).denoteEnd = _
  rw [denoteEnd_sequence, map_list_prod, List.map_map]
  rfl

/-- An interpreted list acts by the product of its operators in reverse execution order. -/
theorem toOperator_sequence_map {ι : Type*} (act : ι → UnitaryProgram H) (xs : List ι) :
    (sequence (xs.map act)).toOperator = (xs.reverse.map fun i => (act i).toOperator).prod := by
  rw [toOperator_sequence, ← List.map_reverse, List.map_map]
  rfl

/-- Execute the gates with indices from zero up to the given bound, in increasing order. -/
noncomputable def gatePrefix (gate : ℕ → UnitaryProgram H) (m : ℕ) : UnitaryProgram H :=
  sequence ((List.range m).map gate)

/-- The empty prefix acts as the identity. -/
theorem toOperator_gatePrefix_zero (gate : ℕ → UnitaryProgram H) :
    (gatePrefix gate 0).toOperator = 1 := rfl

/-- The next gate acts on the output of the preceding prefix. -/
theorem toOperator_gatePrefix_succ (gate : ℕ → UnitaryProgram H) (m : ℕ) :
    (gatePrefix gate (m + 1)).toOperator =
      (gate m).toOperator * (gatePrefix gate m).toOperator := by
  simp [gatePrefix, toOperator_sequence, List.range_succ]

/-- A gate sequence transports a vector family from its first to its last member. -/
theorem toOperator_gatePrefix_apply (gate : ℕ → UnitaryProgram H) (m : ℕ) (v : ℕ → H.state)
    (step : ∀ k < m, (gate k).toOperator (v k) = v (k + 1)) :
    (gatePrefix gate m).toOperator (v 0) = v m := by
  induction m with
  | zero => rw [toOperator_gatePrefix_zero, one_apply_eq_self]
  | succ m ih =>
    rw [toOperator_gatePrefix_succ, mul_apply_eq_comp, ih (fun k hk => step k (by lia))]
    exact step m (by lia)

/-- A separate error allowance for each executed gate. -/
theorem gatePrefix_error_le (a b : ℕ → UnitaryProgram H) (m : ℕ) (d : ℕ → ℝ)
    (h : ∀ i < m, ‖(a i).toOperator - (b i).toOperator‖ ≤ d i) :
    ‖(gatePrefix a m).toOperator - (gatePrefix b m).toOperator‖ ≤
      ∑ i ∈ Finset.range m, d i := by
  induction m with
  | zero => simp [toOperator_gatePrefix_zero]
  | succ m ih =>
    rw [toOperator_gatePrefix_succ, toOperator_gatePrefix_succ, Finset.sum_range_succ, add_comm]
    exact (TrotterError.unitary_mul_error (a m).unitaryOperator (gatePrefix a m).unitaryOperator
      (b m).unitaryOperator (gatePrefix b m).unitaryOperator).trans
        (add_le_add (h m (by lia)) (ih fun i hi => h i (by lia)))

/-- Sequential execution composes the two channels in execution order. -/
theorem toChannel_seq (p q : UnitaryProgram H) :
    (p.seq q).toChannel = q.toChannel.comp p.toChannel :=
  QuantumChannel.ofIsometry_comp p.denoteHom q.denoteHom

/-- Operator equality implies equality of the induced channels. -/
theorem toChannel_eq_of_toOperator_eq {p q : UnitaryProgram H}
    (h : p.toOperator = q.toOperator) : p.toChannel = q.toChannel :=
  QuantumChannel.ext (congrArg Superoperator.conjugate h)

/-- The channel acts on every operator by conjugation with the program's denotation. -/
theorem toSuperoperator_toChannel_apply (p : UnitaryProgram H) (A : End H) :
    p.toChannel.toSuperoperator (endAlgEquiv H A) =
      endAlgEquiv H (p.denoteEnd * A * star p.denoteEnd) := rfl

/-- On a pure input the output operator is the projector onto the evolved vector. -/
theorem op_map_pure (p : UnitaryProgram H) (v : UnitState H) :
    (p.toChannel.map (Density.pure v)).op = Operator.outer (p.denoteHom v) (p.denoteHom v) := by
  rw [toChannel, QuantumChannel.map_ofIsometry, Density.map_pure, Density.op_pure]
  rfl

end QuantumProgram.UnitaryProgram

namespace QuantumProgram.StraightLine

variable {ι κ : Type*} {H K : Qudit}

/-- Execute a list of interpreted instructions in list order. -/
noncomputable def program (act : ι → UnitaryProgram H) (xs : List ι) : UnitaryProgram H :=
  .sequence (xs.map act)

/-- Exact whole-memory operator of an instruction list. -/
noncomputable abbrev denote (act : ι → UnitaryProgram H) (xs : List ι) :=
  (program act xs).toOperator

/-- The empty instruction list induces the identity channel. -/
theorem toChannel_program_nil (act : ι → UnitaryProgram H) :
    (program act []).toChannel = QuantumChannel.id H :=
  QuantumChannel.ofIsometry_id H

/-- The tail's channel acts after the first instruction's channel. -/
theorem toChannel_program_cons (act : ι → UnitaryProgram H) (g : ι) (xs : List ι) :
    (program act (g :: xs)).toChannel = (program act xs).toChannel.comp (act g).toChannel := by
  simpa only [UnitaryProgram.toChannel, program, List.map_cons, UnitaryProgram.denoteHom_sequence,
    List.foldr_cons] using
    QuantumChannel.ofIsometry_comp (act g).denoteHom (program act xs).denoteHom

theorem denote_nil (act : ι → UnitaryProgram H) : denote act [] = 1 := rfl

theorem denote_cons (act : ι → UnitaryProgram H) (g : ι) (xs : List ι) :
    denote act (g :: xs) = denote act xs * (act g).toOperator := by
  simp [denote, program, UnitaryProgram.toOperator_sequence]

/-- A singleton list acts by the operator of its only gate. -/
theorem denote_singleton (act : ι → UnitaryProgram H) (g : ι) :
    denote act [g] = (act g).toOperator := by
  rw [denote_cons, denote_nil, one_mul]

/-- In a two-gate list the second operator multiplies the first on the left. -/
theorem denote_pair (act : ι → UnitaryProgram H) (g h : ι) :
    denote act [g, h] = (act h).toOperator * (act g).toOperator := by
  rw [denote_cons, denote_singleton]

/-- Swapping two commuting gates at the head preserves the operator of the list. -/
theorem denote_swap_cons (act : ι → UnitaryProgram H) {g h : ι}
    (comm : Commute (act g).toOperator (act h).toOperator) (xs : List ι) :
    denote act (g :: h :: xs) = denote act (h :: g :: xs) := by
  simp only [denote_cons, mul_assoc, comm.eq]

theorem denote_append (act : ι → UnitaryProgram H) (xs ys : List ι) :
    denote act (xs ++ ys) = denote act ys * denote act xs := by
  simp [denote, program, UnitaryProgram.toOperator_sequence]

/-- Replacing each instruction by a list with the same operator preserves the whole program. -/
theorem denote_flatMap (act : ι → UnitaryProgram H) (act' : κ → UnitaryProgram H)
    (emit : ι → List κ) (he : ∀ i, denote act' (emit i) = (act i).toOperator) (xs : List ι) :
    denote act' (xs.flatMap emit) = denote act xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.flatMap_cons, denote_append, denote_cons, he, ih]

/-- Emitting a left inverse for each gate in reverse execution order undoes the gate list. -/
theorem denote_reverse_flatMap_mul_eq_one (act : ι → UnitaryProgram H)
    (act' : κ → UnitaryProgram H) (emit : ι → List κ) (xs : List ι)
    (hinv : ∀ g ∈ xs, denote act' (emit g) * (act g).toOperator = 1) :
    denote act' (xs.reverse.flatMap emit) * denote act xs = 1 := by
  induction xs with
  | nil => simp only [List.reverse_nil, List.flatMap_nil, denote_nil, mul_one]
  | cons g xs ih =>
    have ht := ih (fun i hi => hinv i (List.mem_cons_of_mem _ hi))
    rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, denote_append,
      denote_cons, mul_assoc, ← mul_assoc (denote act' (xs.reverse.flatMap emit)), ht, one_mul]
    exact hinv g List.mem_cons_self

/-- Substitute an operator-equal segment between arbitrary surrounding instructions. -/
theorem denote_replace (act : ι → UnitaryProgram H) {xs ys : List ι}
    (h : denote act xs = denote act ys) (pre post : List ι) :
    denote act (pre ++ xs ++ post) = denote act (pre ++ ys ++ post) := by
  simp only [denote_append, h]

/-- A scalar relating two segments also relates their operators in any surrounding list. -/
theorem denote_replace_smul (act : ι → UnitaryProgram H) {xs ys : List ι} {c : ℂ}
    (h : denote act xs = c • denote act ys) (pre post : List ι) :
    denote act (pre ++ xs ++ post) = c • denote act (pre ++ ys ++ post) := by
  simp only [denote_append, h, mul_smul_comm, smul_mul_assoc]

/-- A gate translation respecting an operator embedding respects the whole list. -/
theorem denote_map (act : ι → UnitaryProgram H) (act' : κ → UnitaryProgram K)
    (f : ι → κ) (F : Operator H →* Operator K)
    (hf : ∀ g, (act' (f g)).toOperator = F (act g).toOperator) (xs : List ι) :
    denote act' (xs.map f) = F (denote act xs) := by
  simp only [denote, program, UnitaryProgram.toOperator_sequence_map, map_list_prod, List.map_map,
    Function.comp_def, hf]

end QuantumProgram.StraightLine
