/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/CSSCodeSpace.lean: cssStabilizedSpace_eq_cssCodeSpace
motivates mem_range_encode_iff. Here a native encoding circuit transports the
ancilla checks into XXXX and ZZZZ. Recovery uses their two sequential instruments.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.ChannelCheck
public import FQFP.QuantumProgram.Circuit.StabilizerPair
public import FQFP.CQM.Qudit.Classical.Encoding
import FQFP.QuantumProgram.Command.Initialization
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! # Four-qubit CSS code with a known error location

The two logical qubits occupy wires 1 and 2. The binary codes are the even-weight
words and the span of 1111 (Nielsen and Chuang, §10.4.2, CSS construction).
The two check signs distinguish I, X, Y, Z on any one specified wire.
They do not locate an unknown error.
-/

@[expose] public section

open CategoryTheory DaggerCategory MonoidalCategory Qudit

namespace QuantumProgram.FourQubitCSS

open CliffordT CliffordT.Tableau

/-- Add one zero ancilla at either end of the data. -/
def pad : Exact.Word 2 ↪ Exact.Word 4 where
  toFun x := ![0, x 0, x 1, 0]
  inj' x y h := by
    funext j
    fin_cases j
    · exact congrFun h 1
    · exact congrFun h 2

/-- Prepare the uniform superposition over an even word and its complement. -/
def circuit : List (Instruction 4) :=
  [.onWire .h 0, ⟨.cnot, Parametric.cnotWires 0 1 (by decide)⟩,
    ⟨.cnot, Parametric.cnotWires 0 2 (by decide)⟩,
    ⟨.cnot, Parametric.cnotWires 1 3 (by decide)⟩,
    ⟨.cnot, Parametric.cnotWires 2 3 (by decide)⟩,
    ⟨.cnot, Parametric.cnotWires 0 3 (by decide)⟩]

/-- The two CSS generators, in X then Z measurement order. -/
def checkRow (z : Bool) : Row 4 :=
  if z then ⟨0, 15, 0⟩ else ⟨15, 0, 0⟩

/-- The encoder sends each ancilla Z to its positive stabilizer. -/
theorem propagate_ancilla (z : Bool) :
    propagate? circuit (generator (if z then 3 else 0) true) = some (checkRow z) := by
  cases z <;> decide

/-- Pauli errors in the order I, X, Y, Z on the indicated wire. -/
def faults (k : Fin 4) : Fin 4 → List (Instruction 4) :=
  ![[], [.onWire .x k], [.onWire .y k], [.onWire .z k]]

/-- The X check detects the Z component and the Z check detects the X component. -/
def labels : Fin 4 ≃ Bool × Bool where
  toFun := ![(false, false), (false, true), (true, true), (true, false)]
  invFun b := if b.1 then (if b.2 then 2 else 3) else (if b.2 then 1 else 0)
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> decide

/-- A faulty word has these signs, independent of which site was affected. -/
theorem propagate_fault (k j : Fin 4) (z : Bool) :
    propagate? (faults k j) (checkRow z) =
      some { checkRow z with phase :=
        if (if z then (labels j).2 else (labels j).1) then 2 else 0 } := by
  fin_cases k <;> fin_cases j <;> cases z <;> decide

noncomputable section

/-- Physical encoding by zero padding followed by the Clifford circuit. -/
def encode : qubitMemory 2 ⟶ qubitMemory 4 :=
  basisEmbedding (registerBasis (ZBasis 2) 2) (registerBasis (ZBasis 2) 4) pad ≫
    (program circuit).denoteHom

instance : IsIsometry encode := by
  unfold encode
  infer_instance

private abbrev ket (x : Exact.Word 4) := registerBasis (ZBasis 2) 4 x
private abbrev zOp (i : Fin 4) := (generator i true).operator

private theorem z_basis (i : Fin 4) (x : Exact.Word 4) :
    zOp i (ket x) = (if x i = 0 then 1 else -1 : ℂ) • ket x := by
  rw [zOp, ket, Tableau.basis]
  have hs : shift (0#4) x = x := by funext j; simp [shift, bit]
  have hp : parity (BitVec.twoPow 4 i.val) x = sign true (x i) := by
    unfold parity
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [sign, show j.val ≠ i.val from fun e => hj (Fin.ext e)]
    · simp
  by_cases h : x i = 0 <;> simp [generator, powI, hs, hp, sign, h]

private abbrev action :=
  Unitary.conjStarAlgAut ℂ _ (program circuit).unitaryOperator

private theorem check_eq (z : Bool) :
    (checkRow z).operator = action (zOp (if z then 3 else 0)) := by
  have h := propagate?_sound (propagate_ancilla z)
  change _ = denote circuit * (generator (if z then 3 else 0) true).operator *
    (denote circuit).adjoint
  rw [h, mul_assoc, show denote circuit * (denote circuit).adjoint = 1 from
    (program circuit).unitaryOperator.property.2, mul_one]

/-- Both transported checks are Hermitian. -/
theorem selfAdjoint_check (z : Bool) : IsSelfAdjoint (checkRow z).operator := by
  rw [check_eq, zOp, generator_operator]
  exact IsSelfAdjoint.map action (PauliString.adjoint_toOperator _)

/-- Each check squares to the identity. -/
theorem check_sq (z : Bool) : (checkRow z).operator * (checkRow z).operator = 1 := by
  rw [check_eq, ← map_mul, ← map_one action]
  apply congrArg action
  apply (registerBasis (ZBasis 2) 4).toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, one_apply_eq_self]
  generalize (if z then 3 else 0 : Fin 4) = i
  change zOp i (zOp i (ket x)) = ket x
  rw [z_basis, map_smul, z_basis]
  split <;> simp

/-- The transported checks inherit commutation from distinct ancilla Z operators. -/
theorem commute_checks : Commute (checkRow false).operator (checkRow true).operator := by
  rw [check_eq, check_eq]
  apply Commute.map
  change zOp 0 * zOp 3 = zOp 3 * zOp 0
  apply (registerBasis (ZBasis 2) 4).toBasis.ext
  intro x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, OrthonormalBasis.coe_toBasis]
  change zOp 0 (zOp 3 (ket x)) = zOp 3 (zOp 0 (ket x))
  rw [z_basis, z_basis, map_smul, map_smul, z_basis, z_basis, smul_comm]

/-- Compatible weight-four X and Z observables. -/
def checks : StabilizerPair (qubitMemory 4) where
  first := ⟨_, selfAdjoint_check false⟩
  second := ⟨_, selfAdjoint_check true⟩
  first_sq := check_sq false
  second_sq := check_sq true
  commute := commute_checks

/-- The transported computational basis diagonalizes both checks. -/
private theorem check_basis (z : Bool) (x : Exact.Word 4) :
    (checkRow z).operator (denote circuit (ket x)) =
      (if x (if z then 3 else 0) = 0 then 1 else -1 : ℂ) • denote circuit (ket x) := by
  change ((checkRow z).operator * denote circuit) (ket x) = _
  rw [← propagate?_sound (propagate_ancilla z), mul_apply_eq_comp]
  change denote circuit (zOp _ (ket x)) = _
  rw [z_basis, map_smul]

/-- Action of the isometry on logical basis states. -/
theorem encode_basis (x : Exact.Word 2) :
    encode.hom (registerBasis (ZBasis 2) 2 x) =
      denote circuit (registerBasis (ZBasis 2) 4 (pad x)) :=
  congrArg (denote circuit) (basisEmbedding_apply _ _ pad x)

/-- Every encoded vector is stabilized, including arbitrary logical superpositions. -/
theorem stabilized (z : Bool) (v : (qubitMemory 2).state) :
    (checkRow z).operator (encode.hom v) = encode.hom v := by
  suffices h : (checkRow z).operator ∘ₗ encode.hom = encode.hom from DFunLike.congr_fun h v
  apply (registerBasis (ZBasis 2) 2).toBasis.ext
  intro x
  rw [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, encode_basis]
  change (checkRow z).operator (denote circuit (ket (pad x))) = denote circuit (ket (pad x))
  rw [check_basis]
  rw [ite_eq_left (show pad x (if z then 3 else 0) = 0 by cases z <;> rfl), one_smul]

/-- The two sign checks characterize the whole code space. -/
theorem mem_range_encode_iff (v : (qubitMemory 4).state) :
    v ∈ LinearMap.range encode.hom ↔ ∀ z, (checkRow z).operator v = v := by
  constructor
  · rintro ⟨w, rfl⟩ z
    exact stabilized z w
  intro h
  let P := checks.projector (false, false)
  have fixed : P v = v := by
    have e (A : Observable (qubitMemory 4)) (ha : A.val v = v) :
        A.signProjector false v = v := by
      simp [Observable.signProjector, ha, ← two_smul ℂ]
    exact (congrArg (checks.second.signProjector false) (e checks.first (h false))).trans
      (e checks.second (h true))
  have mem (x : Exact.Word 4) :
      P (denote circuit (ket x)) ∈ LinearMap.range encode.hom := by
    have select (z : Bool) (A : Observable (qubitMemory 4)) (ha : A.val = (checkRow z).operator) :
        A.signProjector false (denote circuit (ket x)) =
          if x (if z then 3 else 0) = 0 then denote circuit (ket x) else 0 := by
      rw [Observable.signProjector, LinearMap.smul_apply, LinearMap.add_apply,
        one_apply_eq_self, LinearMap.smul_apply, ha, check_basis]
      by_cases h : x (if z then 3 else 0) = 0 <;> simp [h, ← two_smul ℂ]
    unfold P StabilizerPair.projector
    rw [mul_apply_eq_comp, select false checks.first rfl]
    by_cases h₀ : x 0 = 0
    · rw [ite_eq_left (show x (if false then 3 else 0) = 0 from h₀),
        select true checks.second rfl]
      by_cases h₃ : x 3 = 0
      · rw [ite_eq_left (show x (if true then 3 else 0) = 0 from h₃)]
        have hx : pad ![x 1, x 2] = x := by
          funext i
          change ![0, x 1, x 2, 0] i = x i
          fin_cases i <;> simp [h₀, h₃]
        refine ⟨registerBasis (ZBasis 2) 2 ![x 1, x 2], ?_⟩
        rw [encode_basis, hx]
      · simp [h₃]
    · simp [h₀]
  let w := (denote circuit).adjoint v
  have hw : denote circuit w = v :=
    DFunLike.congr_fun (show denote circuit * (denote circuit).adjoint = 1 from
      (program circuit).unitaryOperator.property.2) v
  rw [← fixed, ← hw, ← (registerBasis (ZBasis 2) 4).sum_repr w, map_sum, map_sum]
  exact Submodule.sum_mem _ fun x _ => by
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ _ (mem x)

/-- The fault family as native unitary programs. -/
def fault (k j : Fin 4) := program (faults k j)

/-- Error operators at the specified site. -/
def error (k j : Fin 4) := (fault k j).toOperator

/-- Measure XXXX and ZZZZ, then undo the indicated Pauli on the specified wire. -/
def recovery (k : Fin 4) := checks.recovery labels (fault k)

/-- Both binary measurements implement the joint syndrome, including the quantum output. -/
theorem measure_eq_bind (k : Fin 4) :
    (recovery k).toProgram.measure =
      ((checks.first.signInstrument checks.first_sq).bind fun _ =>
        checks.second.signInstrument checks.second_sq).reindex labels :=
  checks.measure_eq_bind labels (fault k)

private theorem signed_check (z b : Bool) :
    ({ checkRow z with phase := if b then 2 else 0 } : Row 4).operator =
      (if b then -1 else 1 : ℂ) • (checkRow z).operator := by
  apply (registerBasis (ZBasis 2) 4).toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.smul_apply, Tableau.basis]
  have h : (checkRow z).phase = 0 := by cases z <;> rfl
  cases b <;> simp [powI, h]

/-- Every single-site Pauli has a definite pair of syndromes on the entire code. -/
theorem syndrome (k j : Fin 4) (z : Bool) (v : (qubitMemory 2).state) :
    (checkRow z).operator (error k j (encode.hom v)) =
      (if (if z then (labels j).2 else (labels j).1) then -1 else 1 : ℂ) •
        error k j (encode.hom v) := by
  have h := propagate?_sound (propagate_fault k j z)
  rw [signed_check, smul_mul_assoc] at h
  have e := DFunLike.congr_fun h (encode.hom v)
  simp only [mul_apply_eq_comp, stabilized, LinearMap.smul_apply] at e
  change _ = _ • denote (faults k j) (encode.hom v)
  conv_rhs => rw [e, smul_smul]
  split_ifs <;> simp [error, fault, denote]

/-- The recovery branches pick out the matching error with amplitude one. -/
theorem corrects (k i j : Fin 4) :
    (recovery k).branchOperator i ∘ₗ error k j ∘ₗ encode.hom =
      (if i = j then 1 else 0 : ℂ) • encode.hom :=
  checks.corrects labels (fault k) encode (fun j => syndrome k j false)
    (fun j => syndrome k j true) i j

/-- All four representatives share a single recovery. -/
theorem correctsErrors (k : Fin 4) :
    CorrectsErrors encode (error k) (recovery k).branchOperator :=
  fun i j => ⟨_, corrects k i j⟩

/-- The same encoding satisfies Knill–Laflamme separately at every known site. -/
theorem knillLaflamme (k : Fin 4) : KnillLaflamme encode (error k) :=
  (correctsErrors k).knillLaflamme (recovery k).normalized

variable {ι : Type*} [Fintype ι] {F : ι → Operator (qubitMemory 4)}

/-- Discarding the classical record corrects coherent combinations of the four faults. -/
theorem corrects_span (k : Fin 4) (hF : ∑ i, (F i).adjoint ∘ₗ F i = 1)
    (hs : ∀ i, F i ∈ Submodule.span ℂ (Set.range (error k))) :
    ((QuantumChannel.partialTraceRight (qubitMemory 4) (std 4)).comp
      (recovery k).toProgram.recordedChannel).Corrects encode (.ofKraus F hF) :=
  ((recovery k).corrects_iff encode hF).mpr ((correctsErrors k).of_mem_span hs)

/-- Correlations with any untouched reference are preserved by the feedback program. -/
theorem corrects_span_withReference (k : Fin 4) (hF : ∑ i, (F i).adjoint ∘ₗ F i = 1)
    (hs : ∀ i, F i ∈ Submodule.span ℂ (Set.range (error k))) (T : Qudit)
    (ρ : Density (qubitMemory 2 ⊗ T)) :
    let N := QuantumChannel.ofKraus F hF
    let D := (QuantumChannel.partialTraceRight (qubitMemory 4) (std 4)).comp
      (recovery k).toProgram.recordedChannel
    let encoded := ((QuantumChannel.ofIsometry encode).tensor (QuantumChannel.id T)).map ρ
    (D.tensor (QuantumChannel.id T)).map ((N.tensor (QuantumChannel.id T)).map encoded) =
      encoded :=
  (corrects_span k hF hs).map_tensor_id T ρ

private theorem expand (A : End Qubit) :
    ∃ a b c d : ℂ, A = a • (1 : End Qubit) + b • Qubit.pauliX +
      c • Qubit.pauliY + d • Qubit.pauliZ := by
  let M := endToMatrix 2 A
  refine ⟨(M 0 0 + M 1 1) / 2, (M 0 1 + M 1 0) / 2,
    Complex.I * (M 0 1 - M 1 0) / 2, (M 0 0 - M 1 1) / 2, ?_⟩
  apply (endToMatrix 2).injective
  simp only [map_add, map_smul, map_one, Qubit.pauliX, Qubit.pauliY, Qubit.pauliZ,
    endToMatrix_matrixToEnd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M] <;> ring_nf <;> simp <;> ring

/-- The fault span contains every operator on that site, including nonunitary Kraus terms. -/
theorem lift_mem_span (k : Fin 4) (K : Operator Qubit) :
    (Register.site (fun _ => Qubit) k).liftOperator K ∈
      Submodule.span ℂ (Set.range (error k)) := by
  let r := Register.site (fun _ => Qubit) k
  let w : Fin 1 ↪ Fin 4 := ⟨fun _ => k, Function.injective_of_subsingleton _⟩
  let S := Submodule.span ℂ (Set.range (error k))
  have mem (j : Fin 4) : error k j ∈ S := Submodule.subset_span (Set.mem_range_self j)
  have placed (A : End Qubit) (g : Gate 1) (j : Fin 4) (hg : faults k j = [⟨g, w⟩])
      (ha : (Instruction.mk g w).program.toOperator =
        StraightLine.singleSiteLift (fun _ => Qubit) w A) : r.liftOperator A.asHom.hom ∈ S := by
    have e : r.liftOperator A.asHom.hom = error k j := by
      rw [error, fault, hg]
      change _ = denote [_]
      rw [denote_cons, denote_nil, one_mul, ha]
      exact (orderedLift_site (fun _ => Qubit) w 0 A.asHom.hom).symm
    exact e.symm ▸ mem j
  obtain ⟨A, rfl⟩ := (endAlgEquiv Qubit).surjective K
  obtain ⟨a, b, c, d, rfl⟩ := expand A
  simp only [map_add, map_smul, map_one]
  exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem a (mem 0))
    (S.smul_mem b (placed Qubit.pauliX .x 1 rfl rfl)))
      (S.smul_mem c (placed Qubit.pauliY .y 2 rfl rfl)))
    (S.smul_mem d (placed Qubit.pauliZ .z 3 rfl rfl))

/-- Uniform recovery for every channel on a known wire, with no supplied Kraus expansion. -/
theorem corrects_local (k : Fin 4) (N : QuantumChannel Qubit Qubit) :
    ((QuantumChannel.partialTraceRight (qubitMemory 4) (std 4)).comp
      (recovery k).toProgram.recordedChannel).Corrects encode
        ((Register.site (fun _ => Qubit) k).liftChannel N) := by
  let r := Register.site (fun _ => Qubit) k
  obtain ⟨m, M, h, _⟩ := N.exists_kraus
  let F (i : Fin m) := r.liftOperator (M i)
  have he : (r.liftChannel N).toSuperoperator = Superoperator.kraus F := by
    rw [Register.liftChannel_toSuperoperator, h, Register.liftSuperoperator_kraus]
  have hn := (Superoperator.isTracePreserving_kraus_iff F).mp
    (he ▸ (r.liftChannel N).tracePreserving)
  rw [show r.liftChannel N = QuantumChannel.ofKraus F hn from QuantumChannel.ext he]
  exact corrects_span k hn fun i => lift_mem_span k (M i)

end

end QuantumProgram.FourQubitCSS
