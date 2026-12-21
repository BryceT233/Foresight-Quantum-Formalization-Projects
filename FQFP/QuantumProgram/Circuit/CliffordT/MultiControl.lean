/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/SplitMcNotOnBlock.lean: lift the split circuit on the leading data wires
to an operator identity with a single borrowed wire. Here the circuit is an explicit
list of native instructions that can be reindexed in a larger register.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Reversible.MultiControl
public import FQFP.QuantumProgram.Circuit.CliffordT.Reversible

/-!
# Multi-controlled X with a single borrowed qubit

The specification uses repeated coherent control. The implementation uses only native
Toffoli instructions on the controls, the target and one additional wire, in that order.
Its operator is exactly the ordered lift of the specification, so no assumptions on the
borrowed wire or an external reference are needed.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit

namespace QuantumProgram.CliffordT

variable {k n : ℕ}

/-- An X on the last qubit controlled by the preceding `k` qubits. -/
noncomputable def multiControlledX : (k : ℕ) → UnitaryProgram (qubitMemory (k + 1))
  | 0 => Gate.x.program
  | k + 1 => .gateHom (S := Qubit ⊗ qubitMemory (k + 1)) .whole
      (Qubit.controlled (multiControlledX k).denoteHom)

/-- On any ordered selection of wires, the ideal unitary adds the product of the
control bits to its target bit and introduces no phase. -/
theorem multiControlledX_basis (r : Fin (k + 1) ↪ Fin n) (x : Fin n → Fin 2) :
    orderedLift (fun _ => Qubit) r (multiControlledX k).toOperator
      (registerBasis (ZBasis 2) n x) = registerBasis (ZBasis 2) n
        (Function.update x (r (Fin.last k)) ((∏ i : Fin k, x (r i.castSucc)) +
          x (r (Fin.last k)))) := by
  induction k with
  | zero =>
    rw [Fin.prod_univ_zero, add_comm (1 : Fin 2)]
    exact x_basis r x
  | succ k ih =>
    rw [multiControlledX]
    change orderedLift (fun _ => Qubit) r (Qubit.controlledOp (multiControlledX k).toOperator)
      _ = _
    erw [orderedLift_controlledOp_basis (k := k + 1)]
    rw [ih, Fin.prod_univ_succ, Fin.castSucc_zero]
    generalize x (r 0) = b
    fin_cases b <;> simp

private def controls (k : ℕ) : List (Fin (k + 2)) :=
  List.ofFn fun i : Fin k => i.castSucc.castSucc

private theorem controls_length (k : ℕ) : (controls k).length = k := List.length_ofFn

private theorem controls_nodup (k : ℕ) :
    ((Fin.last k).castSucc :: Fin.last (k + 1) :: controls k).Nodup := by
  have hn : (controls k).Nodup :=
    List.nodup_ofFn_ofInjective ((Fin.castSucc_injective _).comp (Fin.castSucc_injective _))
  rw [List.nodup_cons, List.nodup_cons, List.mem_cons, not_or]
  refine ⟨⟨Fin.castSucc_ne_last _, ?_⟩, ?_, hn⟩
  · rw [controls, List.mem_ofFn]
    rintro ⟨i, hi⟩
    exact Fin.castSucc_ne_last i (Fin.castSucc_injective _ hi)
  · rw [controls, List.mem_ofFn]
    rintro ⟨i, hi⟩
    exact Fin.castSucc_ne_last i.castSucc hi

private def placements (k : ℕ) (hk : 3 ≤ k) : List (Fin 3 ↪ Fin (k + 2)) :=
  Reversible.borrowedMultiControlledX (controls k) (Fin.last (k + 1)) (Fin.last k).castSucc
    (by rwa [controls_length]) (controls_nodup k)

/-- A list on `k` controls, one target and one borrowed bit, in that order. -/
@[no_expose] def borrowedMultiControlledX (k : ℕ) (hk : 3 ≤ k) : List (Instruction (k + 2)) :=
  (placements k hk).map (fun r => Instruction.mk .toffoli r)

/-- Every emitted instruction is a native Toffoli. -/
theorem borrowedMultiControlledX_toffoli (hk : 3 ≤ k) :
    ∀ g ∈ borrowedMultiControlledX k hk, g.isGate .toffoli = true := by
  intro g hg
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hg
  simp [Instruction.isGate]

/-- Exact number of native Toffolis. For at least five controls both cascades
include a cleanup pass, giving exactly eight gates per control beyond the third. -/
theorem borrowedMultiControlledX_length_eq (hk : 3 ≤ k) :
    (borrowedMultiControlledX k hk).length =
      if k = 3 then 4 else if k = 4 then 10 else 8 * (k - 3) := by
  rw [borrowedMultiControlledX, List.length_map, placements,
    Reversible.borrowedMultiControlledX_length_eq, controls_length]

/-- Linear bound on the actual emitted list. It specializes to four for three controls. -/
theorem borrowedMultiControlledX_length (hk : 3 ≤ k) :
    (borrowedMultiControlledX k hk).length ≤ 8 * (k - 3) + 4 := by
  rw [borrowedMultiControlledX, List.length_map, placements]
  simpa only [controls_length] using Reversible.borrowedMultiControlledX_length
    (controls k) _ _ (by rwa [controls_length]) (controls_nodup k)

/-- At most eight gates per control, including uncomputation. -/
theorem borrowedMultiControlledX_length_le (hk : 3 ≤ k) :
    (borrowedMultiControlledX k hk).length ≤ 8 * k :=
  (borrowedMultiControlledX_length hk).trans (by lia)

private theorem run_placements (hk : 3 ≤ k) (x : Fin (k + 2) → Fin 2) :
    Reversible.run Reversible.toffoli (placements k hk) x =
      Function.update x (Fin.last k).castSucc ((∏ i : Fin k, x i.castSucc.castSucc) +
        x (Fin.last k).castSucc) := by
  rw [placements, Reversible.run_borrowedMultiControlledX, Reversible.controlBit,
    controls, List.map_ofFn, Fin.prod_ofFn]
  rfl

/-- Boolean action of the emitted native instructions on the full computational basis. -/
theorem borrowedMultiControlledX_basis (hk : 3 ≤ k) (x : Fin (k + 2) → Fin 2) :
    denote (borrowedMultiControlledX k hk) (registerBasis (ZBasis 2) (k + 2) x) =
      registerBasis (ZBasis 2) (k + 2)
        (Function.update x (Fin.last k).castSucc ((∏ i : Fin k, x i.castSucc.castSucc) +
          x (Fin.last k).castSucc)) :=
  (implementsBitStep_toffoli.apply_basis (placements k hk) x).trans
    (congrArg (registerBasis (ZBasis 2) (k + 2)) (run_placements hk x))

/-- The extra wire is returned coherently, with exact equality on the whole memory. -/
theorem borrowedMultiControlledX_correct (hk : 3 ≤ k) :
    RealizesBorrowedSubroutine Fin.castSuccEmb (multiControlledX k)
      (program (borrowedMultiControlledX k hk)) := by
  apply implementsBitStep_toffoli.realizesBorrowedSubroutine (placements k hk)
  intro x
  rw [run_placements, multiControlledX_basis]
  rfl

/-- An arbitrary ordered placement keeps every unused wire and the borrowed wire intact. -/
theorem borrowedMultiControlledX_reindex (hk : 3 ≤ k) (r : Fin (k + 2) ↪ Fin n) :
    RealizesBorrowedSubroutine (Fin.castSuccEmb.trans r) (multiControlledX k)
      (program ((borrowedMultiControlledX k hk).map (Instruction.reindex r))) :=
  (denote_reindex r _).trans ((borrowedMultiControlledX_correct hk).reindex r)

/-- Equality of output states even when the borrowed wire, the data and the reference
are initially entangled. -/
theorem borrowedMultiControlledX_withReference (hk : 3 ≤ k) {R : Qudit}
    (ρ : Density (qubitMemory (k + 2) ⊗ R)) :
    ((program (borrowedMultiControlledX k hk)).toChannel.tensor (QuantumChannel.id R)).map ρ =
      ((StraightLine.onRegister (fun _ => Qubit) Fin.castSuccEmb
        (multiControlledX k)).toChannel.tensor (QuantumChannel.id R)).map ρ := by
  rw [(borrowedMultiControlledX_correct hk).toChannel_eq]

end QuantumProgram.CliffordT
