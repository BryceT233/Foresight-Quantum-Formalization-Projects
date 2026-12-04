/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Circuit.CliffordT.Basis
import FQFP.QuantumProgram.Circuit.Parametric.Relations
import FQFP.QuantumProgram.Circuit.StraightLine.Depth
import FQFP.QuantumProgram.IsingChain.Instruction
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# A parallel first-order Trotter step on a four-qubit ring

`QMFI_parallel_Trotter_step.ipynb` groups the XX coupling and X field before the Z field.
The source is `circuit_pf1_xz.decompose(reps=1)` in `Trotter_circuit_decompose.ipynb`.
Angles 0, 1, and 2 below stand for `2 * J * δ`, `2 * hₓ * δ`, and `2 * h_z * δ`, respectively.
-/

namespace QuantumProgram.Examples.QMFI

open CategoryTheory MonoidalCategory Qudit NormedSpace
open scoped Matrix.Norms.Operator

/-- Native instructions used between the two Hadamard layers, and in the final Z layer. -/
inductive ParityGate where
  | cx (wires : Fin 2 ↪ Fin 4)
  | rz (angle : Fin 3) (wire : Fin 4)

/-- The native gate alphabet of the serial baseline and the optimized circuit. -/
inductive Gate where
  | h (wire : Fin 4)
  | parity (gate : ParityGate)

private def ringEdge (control : Fin 4) : Fin 2 ↪ Fin 4 :=
  ⟨![control, control + 1], by
    intro i j h
    have hn : control ≠ control + 1 := by
      intro he
      have hz : (0 : Fin 4) = 1 := add_left_cancel ((add_zero control).trans he)
      exact (by decide : (0 : Fin 4) ≠ 1) hz
    fin_cases i <;> fin_cases j <;> simp_all⟩

private def hadamards : List Gate := (List.finRange 4).map .h

private def zRotations : List ParityGate := (List.finRange 4).map (.rz 2)

private def zField : List Gate := zRotations.map .parity

private def serialCore : List ParityGate :=
  (List.finRange 4).flatMap (fun i => [.cx (ringEdge i), .rz 0 (i + 1), .cx (ringEdge i)]) ++
    (List.finRange 4).map (.rz 1)

private def matching (i j : Fin 4) : List (List ParityGate) :=
  let cxs := [.cx (ringEdge i), .cx (ringEdge j)]
  [cxs, [.rz 1 i, .rz 0 (i + 1), .rz 1 j, .rz 0 (j + 1)], cxs]

/-- The hand-built H/CX/Rz serial baseline in the optimization notebook. -/
def serialNativeTrotterStep : List Gate :=
  hadamards ++ serialCore.map .parity ++ hadamards ++ zField

/-- The optimized schedule with both matchings and their control-wire rotations. -/
def optimizedLayers : List (List Gate) :=
  [hadamards] ++ ((matching 0 2 ++ matching 1 3).map (List.map Gate.parity)) ++
    [hadamards, zField]

/-- The optimized step, in execution order. -/
def optimized_trotterOrderOneXYZ : List Gate := optimizedLayers.flatten

private def wire (i : Fin 4) : Fin 1 ↪ Fin 4 :=
  ⟨fun _ => i, Function.injective_of_subsingleton _⟩

private noncomputable def ParityGate.program (angles : Fin 3 → ℝ) :
    ParityGate → UnitaryProgram (qubitMemory 4)
  | .cx r => (Parametric.Instruction.cnot r).program
  | .rz a i => StraightLine.onRegister (fun _ => Qubit) (wire i)
      (.gate (.left .whole) (QuantumProgram.rz (angles a)))

/-- Interpret the native gates using the project's placed H, CNOT and exact Rz. -/
noncomputable def Gate.program (angles : Fin 3 → ℝ) : Gate → UnitaryProgram (qubitMemory 4)
  | .h i => (Parametric.Instruction.h (wire i)).program
  | .parity g => g.program angles

/-- The exact circuit operator, with the rightmost factor acting first. -/
noncomputable abbrev denote (angles : Fin 3 → ℝ) := StraightLine.denote (Gate.program angles)

/-- Rotation instructions in the first XYZ-grouped Lie–Trotter step of the source notebook. -/
inductive Rotation where
  | rxx (wires : Fin 2 ↪ Fin 4)
  | rx (wire : Fin 4)
  | rz (wire : Fin 4)

private def sites := List.finRange 4

-- The source diagram labels q₀ as operand 0 and q₃ as operand 1 of the closing Rxx.
private def sourceEdge (i : Fin 4) : Fin 2 ↪ Fin 4 :=
  if i = 3 then Parametric.reverseWires (ringEdge i) else ringEdge i

/-- Four ring couplings in edge order, then four transverse and four longitudinal rotations. -/
def trotterOrderOneXYZ : List Rotation :=
  sites.map (fun i => .rxx (sourceEdge i)) ++ sites.map .rx ++ sites.map .rz

/-- The ordered operands of each logical rotation. -/
def Rotation.operands : Rotation → (k : ℕ) × (Fin k ↪ Fin 4)
  | .rxx r => ⟨2, r⟩
  | .rx i | .rz i => ⟨1, wire i⟩

private noncomputable abbrev site (i : Fin 4) := (Register.site (fun _ => Qubit) i).liftOperator

/-- The generator X ⊗ X on an ordered pair, before placement in the ring. -/
noncomputable def pauliXXHamiltonian : selfAdjoint (Operator (Qubit ⊗ Qubit)) :=
  ⟨Operator.tensor pauliXHamiltonian.val pauliXHamiltonian.val, by
    change (TensorProduct.map pauliXHamiltonian.val pauliXHamiltonian.val).adjoint = _
    rw [TensorProduct.adjoint_map, ← LinearMap.star_eq_adjoint, pauliXHamiltonian.prop.star_eq]
    rfl⟩

/-- Exact source semantics with the same half-angle convention for all three rotations. -/
noncomputable def Rotation.program (angles : Fin 3 → ℝ) : Rotation → UnitaryProgram (qubitMemory 4)
  | .rxx r => .liftGate (Parametric.pairLift r)
      (hamiltonianGate pauliXXHamiltonian (angles 0 / 2)).denoteEnd
  | .rx i => .liftGate (site i) (QuantumProgram.rx (angles 1))
  | .rz i => (ParityGate.rz 2 i).program angles

/-- Operator of a list in the source rotation alphabet. -/
noncomputable abbrev sourceDenote (angles : Fin 3 → ℝ) :=
  StraightLine.denote (Rotation.program angles)

/-- Rotation angles for the coupling, X field and Z field at time step `δ`. -/
noncomputable def stepAngles (J hx hz δ : ℝ) : Fin 3 → ℝ :=
  ![2 * J * δ, 2 * hx * δ, 2 * hz * δ]

example : stepAngles 1 (4 / 5) (9 / 10) (4 / 100) = ![2 / 25, 8 / 125, 9 / 125] := by
  norm_num [stepAngles]

private abbrev Bits := Fin 4 → Fin 2

private def zSign (b : Fin 2) : ℤ := if b = 0 then 1 else -1

private noncomputable def phaseTerm (θ : ℝ) : ℂ := -Complex.I * ((θ / 2 : ℝ) : ℂ)

private theorem rz_basis (θ : ℝ) (b : Fin 2) :
    (rz θ).asHom (ZBasis 2 b) = Complex.exp (phaseTerm θ * (zSign b : ℂ)) • ZBasis 2 b := by
  let F := LinearMap.toMatrixAlgEquiv (ZBasis 2).toBasis
  let : NormedAlgebra ℚ (Operator Qubit) := .restrictScalars ℚ ℂ _
  have hZ : F pauliZHamiltonian.val = Matrix.diagonal (fun b => (zSign b : ℂ)) := by
    change endToMatrix 2 Qubit.pauliZ = _
    rw [Qubit.pauliZ, endToMatrix_matrixToEnd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, zSign]
  have h : F ((rz θ).asHom.hom) = Matrix.diagonal
      (fun i => Complex.exp (phaseTerm θ * (zSign i : ℂ))) := by
    change F (exp ((θ / 2 : ℝ) • ((-Complex.I) • pauliZHamiltonian.val))) = _
    rw [← Complex.coe_smul, smul_smul, mul_comm _ (-Complex.I),
      map_exp F F.toLinearMap.continuous_of_finiteDimensional, map_smul, hZ,
      ← Matrix.diagonal_smul]
    let f : Fin 2 → ℂ := fun i => phaseTerm θ * (zSign i : ℂ)
    calc
      _ = Matrix.diagonal (exp f) := Matrix.exp_diagonal f
      _ = _ := by rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  change (rz θ).asHom.hom (ZBasis 2 b) = _
  rw [← F.symm_apply_apply ((rz θ).asHom.hom), h]
  change ((Matrix.diagonal _).toLin (ZBasis 2).toBasis (ZBasis 2).toBasis)
    ((ZBasis 2).toBasis b) = _
  rw [Matrix.toLin_self]
  simp [Matrix.diagonal_apply, eq_comm]

private theorem placedRz_basis (angles : Fin 3 → ℝ) (a : Fin 3) (i : Fin 4) (x : Bits) :
    ((ParityGate.rz a i).program angles).toOperator (registerBasis (ZBasis 2) 4 x) =
      Complex.exp (phaseTerm (angles a) * (zSign (x i) : ℂ)) • registerBasis (ZBasis 2) 4 x := by
  change orderedLift (fun _ => Qubit) (wire i)
    ((Register.site ((fun _ : Fin 4 => Qubit) ∘ wire i) 0).liftOperator (rz (angles a)).asHom.hom)
    (registerBasis (ZBasis 2) 4 x) = _
  rw [orderedLift_site (fun _ => Qubit) (wire i) 0 (rz (angles a)).asHom.hom]
  simp only [registerBasis_apply, Register.liftOperator_hom]
  exact Register.liftHom_site_productState_eigen (fun _ => Qubit) i (rz (angles a)).asHom
    (fun j => UnitState.ofBasis (ZBasis 2) (x j)) (rz_basis (angles a) (x i))

private abbrev Coefficients := Fin 3 → ℤ

/-- CNOT updates a basis bit and Rz adds its signed angle coefficient. -/
private def ParityGate.run : List ParityGate → Bits → Bits × Coefficients
  | [], x => (x, 0)
  | .cx r :: gs, x => run gs (Function.update x (r 1) (x (r 0) + x (r 1)))
  | .rz a i :: gs, x =>
    let (y, c) := run gs x
    (y, c + fun k => if k = a then zSign (x i) else 0)

private noncomputable def phaseExponent (angles : Fin 3 → ℝ) (c : Coefficients) : ℂ :=
  ∑ a, phaseTerm (angles a) * (c a : ℂ)

private theorem parity_denote_basis (angles : Fin 3 → ℝ) (gs : List ParityGate) (x : Bits) :
    StraightLine.denote (ParityGate.program angles) gs (registerBasis (ZBasis 2) 4 x) =
      let (y, c) := ParityGate.run gs x
      Complex.exp (phaseExponent angles c) • registerBasis (ZBasis 2) 4 y := by
  induction gs generalizing x with
  | nil => simp [StraightLine.denote_nil, ParityGate.run, phaseExponent]
  | cons g gs ih =>
    rw [StraightLine.denote_cons, mul_apply_eq_comp]
    cases g with
    | cx r =>
      change (StraightLine.denote (ParityGate.program angles) gs)
        ((CliffordT.Instruction.mk .cnot r).program.toOperator
        (registerBasis (ZBasis 2) 4 x)) = _
      rw [CliffordT.cnot_basis, ih]
      rfl
    | rz a i =>
      rw [placedRz_basis, map_smul, ih]
      dsimp only [ParityGate.run]
      obtain ⟨y, c⟩ := ParityGate.run gs x
      simp [phaseExponent, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib,
        mul_ite, ← Complex.exp_add, smul_smul, add_comm]

private def parallelCore : List ParityGate := (matching 0 2 ++ matching 1 3).flatten

-- Eigenvalues of the ring's ZZ coupling sum and Z field in the Hadamard basis.
private def expectedCoefficients (x : Bits) : Coefficients :=
  ![∑ i : Fin 4, zSign (x i) * zSign (x (i + 1)), ∑ i : Fin 4, zSign (x i), 0]

private def zCoefficients (x : Bits) : Coefficients := ![0, 0, ∑ i : Fin 4, zSign (x i)]

private theorem serialCore_run :
    ∀ x : Bits, ParityGate.run serialCore x = (x, expectedCoefficients x) := by decide

private theorem parallelCore_run :
    ∀ x : Bits, ParityGate.run parallelCore x = (x, expectedCoefficients x) := by decide

private theorem zRotations_run :
    ∀ x : Bits, ParityGate.run zRotations x = (x, zCoefficients x) := by decide

private theorem denote_parity_map (angles : Fin 3 → ℝ) (gs : List ParityGate) :
    denote angles (gs.map .parity) = StraightLine.denote (ParityGate.program angles) gs := by
  change (StraightLine.program (Gate.program angles) (gs.map .parity)).toOperator =
    (StraightLine.program (ParityGate.program angles) gs).toOperator
  unfold StraightLine.program
  rw [List.map_map]
  rfl

private theorem optimized_eq : optimized_trotterOrderOneXYZ =
    hadamards ++ parallelCore.map .parity ++ hadamards ++ zField := rfl

/-- The two circuits agree as linear operators, with their global phases retained. -/
theorem denote_optimized_eq_serialNative (angles : Fin 3 → ℝ) :
    denote angles optimized_trotterOrderOneXYZ = denote angles serialNativeTrotterStep := by
  have core : StraightLine.denote (ParityGate.program angles) parallelCore =
      StraightLine.denote (ParityGate.program angles) serialCore := by
    apply (registerBasis (ZBasis 2) 4).toBasis.ext
    intro x
    simp only [OrthonormalBasis.coe_toBasis, parity_denote_basis, serialCore_run, parallelCore_run]
  rw [optimized_eq, serialNativeTrotterStep]
  simp only [StraightLine.denote_append, denote_parity_map, core]

private noncomputable abbrev computationalBasis := (registerBasis (ZBasis 2) 4).toBasis

private noncomputable def diagonalOperator (f : Bits → ℂ) : Operator (qubitMemory 4) :=
  (LinearMap.toMatrixAlgEquiv computationalBasis).symm (Matrix.diagonal f)

private theorem diagonalOperator_apply (f : Bits → ℂ) (x : Bits) :
    diagonalOperator f (computationalBasis x) = f x • computationalBasis x := by
  change ((Matrix.diagonal f).toLin computationalBasis computationalBasis)
    (computationalBasis x) = _
  rw [Matrix.toLin_self]
  simp [Matrix.diagonal_apply, eq_comm]

private theorem exp_diagonalOperator (f : Bits → ℂ) :
    exp (diagonalOperator f) = diagonalOperator (fun x => Complex.exp (f x)) := by
  let : NormedAlgebra ℚ (Operator (qubitMemory 4)) := .restrictScalars ℚ ℂ _
  let F := LinearMap.toMatrixAlgEquiv computationalBasis
  apply F.injective
  change F (exp (F.symm _)) = F (F.symm _)
  rw [map_exp F F.toLinearMap.continuous_of_finiteDimensional, F.apply_symm_apply,
    F.apply_symm_apply]
  calc
    _ = Matrix.diagonal (exp f) := Matrix.exp_diagonal f
    _ = _ := by rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]

private theorem parity_denote_exp (angles : Fin 3 → ℝ) (gs : List ParityGate)
    (c : Bits → Coefficients) (h : ∀ x, ParityGate.run gs x = (x, c x)) :
    StraightLine.denote (ParityGate.program angles) gs =
      exp (diagonalOperator (fun x => phaseExponent angles (c x))) := by
  apply computationalBasis.ext
  intro x
  rw [exp_diagonalOperator, diagonalOperator_apply]
  simp only [computationalBasis, OrthonormalBasis.coe_toBasis, parity_denote_basis, h]

/-- The two grouped exponentials. The X group is expressed in the Hadamard basis. -/
noncomputable def groupedTrotterOperator (angles : Fin 3 → ℝ) : Operator (qubitMemory 4) :=
  let H := denote angles hadamards
  exp (diagonalOperator (fun x => phaseExponent angles (zCoefficients x))) *
    (H * exp (diagonalOperator (fun x => phaseExponent angles (expectedCoefficients x))) * H)

/-- The serial native baseline realizes the ordered product of grouped exponentials. -/
theorem denote_serialNativeTrotterStep (angles : Fin 3 → ℝ) :
    denote angles serialNativeTrotterStep = groupedTrotterOperator angles := by
  simp only [serialNativeTrotterStep, groupedTrotterOperator, zField, StraightLine.denote_append,
    denote_parity_map, parity_denote_exp angles serialCore _ serialCore_run,
    parity_denote_exp angles zRotations _ zRotations_run, mul_assoc]

private noncomputable abbrev hSite (i : Fin 4) := site i Qubit.H.asHom.hom

private noncomputable abbrev allH := ([3, 2, 1, 0].map hSite).prod

private theorem denote_hadamards (angles : Fin 3 → ℝ) : denote angles hadamards = allH := by
  have placed (i : Fin 4) : ((Gate.h i).program angles).toOperator = hSite i :=
    orderedLift_site (fun _ => Qubit) (wire i) 0 _
  change denote angles [.h 0, .h 1, .h 2, .h 3] = _
  simp only [StraightLine.denote_cons, StraightLine.denote_nil, placed, one_mul, allH,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

private theorem commute_hSite (i j : Fin 4) (h : i ≠ j) (A : Operator Qubit) :
    Commute (hSite i) (site j A) :=
  (Register.disjoint_site (fun _ => Qubit) h).commute_liftOperator _ _

private theorem allH_mul_self : allH * allH = 1 := by
  suffices ∀ l : List (Fin 4), (l.map hSite).prod ^ 2 = 1 by
    simpa only [sq] using this [3, 2, 1, 0]
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    have hc : Commute (hSite i) (l.map hSite).prod := by
      apply Commute.list_prod_right
      intro A hA
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hA
      rcases eq_or_ne i j with rfl | h
      · exact Commute.refl _
      · exact commute_hSite _ _ h _
    have hh : hSite i * hSite i = 1 := map_mul_eq_one
      ((site i).toMonoidHom.comp (endAlgEquiv Qubit).toMonoidHom) Qubit.H_mul_self
    rw [List.map_cons, List.prod_cons, hc.mul_pow, ih, sq, hh, mul_one]

private theorem allH_siteX (i : Fin 4) :
    SemiconjBy allH (site i pauliXHamiltonian.val) (site i pauliZHamiltonian.val) := by
  have localH (j : Fin 4) : SemiconjBy (hSite j)
      (site j pauliXHamiltonian.val) (site j pauliZHamiltonian.val) := by
    let F := (site j).toMonoidHom.comp (endAlgEquiv Qubit).toMonoidHom
    change F Qubit.H * F Qubit.pauliX = F Qubit.pauliZ * F Qubit.H
    rw [← map_mul, ← map_mul, Qubit.H_mul_pauliX]
  change SemiconjBy (hSite 3 * (hSite 2 * (hSite 1 * (hSite 0 * 1)))) _ _
  rw [mul_one]
  fin_cases i <;>
    repeat first
      | apply SemiconjBy.mul_left
      | exact localH _
      | exact commute_hSite _ _ (by decide) _

private theorem lift_rotation {S : Qudit} (F : Operator S →⋆ₐ[ℂ] Operator (qubitMemory 4))
    (P : selfAdjoint (Operator S)) (θ : ℝ) :
    F (hamiltonianGate P (θ / 2)).toOperator = exp (phaseTerm θ • F P.val) := by
  let : NormedAlgebra ℚ (Operator S) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Operator (qubitMemory 4)) := .restrictScalars ℚ ℂ _
  change F (exp ((θ / 2 : ℝ) • ((-Complex.I) • P.val))) = _
  rw [← Complex.coe_smul, smul_smul, mul_comm _ (-Complex.I),
    map_exp F F.toAlgHom.toLinearMap.continuous_of_finiteDimensional, map_smul]
  rfl

private theorem rz_at_site (angles : Fin 3 → ℝ) (a : Fin 3) (i : Fin 4) :
    ((ParityGate.rz a i).program angles).toOperator =
      site i (endAlgEquiv Qubit (rz (angles a))) :=
  orderedLift_site (fun _ => Qubit) (wire i) 0 _

private theorem allH_rx (angles : Fin 3 → ℝ) (i : Fin 4) :
    SemiconjBy allH ((Rotation.rx i).program angles).toOperator
      (StraightLine.denote (ParityGate.program angles) [.rz 1 i]) := by
  rw [StraightLine.denote_singleton, rz_at_site]
  change SemiconjBy allH (site i (hamiltonianGate pauliXHamiltonian (angles 1 / 2)).toOperator)
    (site i (hamiltonianGate pauliZHamiltonian (angles 1 / 2)).toOperator)
  rw [lift_rotation, lift_rotation]
  let : NormedAlgebra ℚ (Operator (qubitMemory 4)) := .restrictScalars ℚ ℂ _
  exact ((allH_siteX i).smul_right _).exp_right

private def parityEdge (r : Fin 2 ↪ Fin 4) : List ParityGate := [.cx r, .rz 0 (r 1), .cx r]

private theorem allH_rxx (angles : Fin 3 → ℝ) (r : Fin 2 ↪ Fin 4) :
    SemiconjBy allH ((Rotation.rxx r).program angles).toOperator
      (StraightLine.denote (ParityGate.program angles) (parityEdge r)) := by
  let F := Parametric.pairLift r
  let θ := angles 0
  let : NormedAlgebra ℚ (Operator (Qubit ⊗ Qubit)) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Operator (qubitMemory 4)) := .restrictScalars ℚ ℂ _
  have hz := congrArg F (cnot_rz_cnot_eq_exp_pauliZZ 1 (θ / 2))
  rw [show 2 * 1 * (θ / 2) = θ by ring, Complex.ofReal_one, mul_one,
    map_exp F F.toAlgHom.toLinearMap.continuous_of_finiteDimensional, map_smul,
    map_mul, map_mul, Operator.oneTensorHom_apply, Parametric.pairLift_tensor, map_one,
    one_mul] at hz
  simp only [parityEdge, StraightLine.denote_cons, StraightLine.denote_nil, one_mul, rz_at_site]
  change SemiconjBy allH (F (hamiltonianGate pauliXXHamiltonian (θ / 2)).toOperator)
    (F Qubit.CNOT.hom * site (r 1) (endAlgEquiv _ (rz θ)) * F Qubit.CNOT.hom)
  rw [hz, lift_rotation]
  change SemiconjBy allH (exp (phaseTerm θ • F (Operator.tensor _ _)))
    (exp (phaseTerm θ • F (Operator.tensor _ _)))
  rw [Parametric.pairLift_tensor, Parametric.pairLift_tensor]
  exact (((allH_siteX (r 0)).mul_right (allH_siteX (r 1))).smul_right _).exp_right

/-- Exchanging the operands of an Rxx leaves its exact operator unchanged. -/
theorem toOperator_rxx_reverse (angles : Fin 3 → ℝ) (r : Fin 2 ↪ Fin 4) :
    ((Rotation.rxx (Parametric.reverseWires r)).program angles).toOperator =
      ((Rotation.rxx r).program angles).toOperator := by
  change Parametric.pairLift _ (hamiltonianGate pauliXXHamiltonian (angles 0 / 2)).toOperator =
    Parametric.pairLift _ (hamiltonianGate pauliXXHamiltonian (angles 0 / 2)).toOperator
  rw [lift_rotation, lift_rotation]
  apply congrArg (fun A : Operator (qubitMemory 4) => exp (phaseTerm (angles 0) • A))
  change Parametric.pairLift _ (Operator.tensor _ _) = Parametric.pairLift _ (Operator.tensor _ _)
  rw [Parametric.pairLift_tensor, Parametric.pairLift_tensor]
  change site (r 1) pauliXHamiltonian.val * site (r 0) pauliXHamiltonian.val = _
  have hd := Register.disjoint_site (fun _ => Qubit) (r.injective.ne (by decide : (1 : Fin 2) ≠ 0))
  exact (hd.commute_liftOperator pauliXHamiltonian.val pauliXHamiltonian.val).eq

private theorem allH_rotationList (angles : Fin 3 → ℝ) (src : Fin 4 → Rotation)
    (emit : Fin 4 → List ParityGate) (h : ∀ i, SemiconjBy allH ((src i).program angles).toOperator
      (StraightLine.denote (ParityGate.program angles) (emit i))) (l : List (Fin 4)) :
    SemiconjBy allH (sourceDenote angles (l.map src))
      (StraightLine.denote (ParityGate.program angles) (l.flatMap emit)) := by
  induction l with
  | nil => exact SemiconjBy.one_right _
  | cons i l ih =>
    simp only [List.map_cons, List.flatMap_cons, StraightLine.denote_cons,
      StraightLine.denote_append]
    exact ih.mul_right (h i)

/-- Changing the basis of the X group gives the serial native implementation. -/
theorem denote_serialNative_eq_source (angles : Fin 3 → ℝ) :
    denote angles serialNativeTrotterStep = sourceDenote angles trotterOrderOneXYZ := by
  have edges := allH_rotationList angles (fun i => .rxx (sourceEdge i))
    (fun i => parityEdge (ringEdge i)) (fun i => by
      by_cases h : i = 3 <;> simpa [sourceEdge, h, toOperator_rxx_reverse]
        using allH_rxx angles (ringEdge i)) sites
  have fields := allH_rotationList angles Rotation.rx (fun i => [.rz 1 i]) (allH_rx angles) sites
  have core := (fields.mul_right edges).eq
  rw [← StraightLine.denote_append] at core
  change allH * (sourceDenote angles (sites.map .rx) *
    sourceDenote angles (sites.map (fun i => .rxx (sourceEdge i)))) =
    StraightLine.denote (ParityGate.program angles) serialCore * allH at core
  have hz : sourceDenote angles (sites.map .rz) = denote angles zField := rfl
  have decoded := congrArg (allH * ·) core.symm
  rw [← mul_assoc allH allH, allH_mul_self, one_mul] at decoded
  simp only [serialNativeTrotterStep, trotterOrderOneXYZ, StraightLine.denote_append,
    denote_hadamards, denote_parity_map, hz, decoded]

/-- The nine-layer native circuit implements the source rotation circuit exactly. -/
theorem denote_optimized_trotterOrderOneXYZ (angles : Fin 3 → ℝ) :
    denote angles optimized_trotterOrderOneXYZ = sourceDenote angles trotterOrderOneXYZ :=
  (denote_optimized_eq_serialNative angles).trans (denote_serialNative_eq_source angles)

/-- The source rotations realize the ordered X and Z group exponentials. -/
theorem denote_trotterOrderOneXYZ (angles : Fin 3 → ℝ) :
    sourceDenote angles trotterOrderOneXYZ = groupedTrotterOperator angles :=
  (denote_serialNative_eq_source angles).symm.trans (denote_serialNativeTrotterStep angles)

/-- Ordered operands for the ring's native gates. -/
def Gate.operands : Gate → (k : ℕ) × (Fin k ↪ Fin 4)
  | .h i | .parity (.rz _ i) => ⟨1, wire i⟩
  | .parity (.cx r) => ⟨2, r⟩

/-- The optimized schedule consists of nine layers of gates on disjoint wires. -/
theorem optimizedLayers_valid : optimizedLayers.length = 9 ∧
    ∀ layer ∈ optimizedLayers, layer.Pairwise (fun g h =>
      Disjoint (StraightLine.gateSupport Gate.operands g)
        (StraightLine.gateSupport Gate.operands h)) := by decide

/-- The earliest-layer algorithm reproduces the notebook's assignment for every gate. -/
theorem optimized_layerNumbers :
    (StraightLine.earliestSchedule Gate.operands optimized_trotterOrderOneXYZ).map Prod.snd =
      (optimizedLayers.zipIdx 1).flatMap (fun (layer, t) => List.replicate layer.length t) := by
  decide

/-- The source rotations have depth six. In the native alphabet the two depths are 16 and 9. -/
theorem trotter_depths :
    StraightLine.depth Rotation.operands trotterOrderOneXYZ = 6 ∧
      StraightLine.depth Gate.operands serialNativeTrotterStep = 16 ∧
      StraightLine.depth Gate.operands optimized_trotterOrderOneXYZ = 9 := by decide

/-- The decomposed XYZ step in the source notebook contains four of each rotation. -/
theorem source_gateCounts :
    trotterOrderOneXYZ.length = 12 ∧
      trotterOrderOneXYZ.countP (fun g => g matches .rxx _) = 4 ∧
      trotterOrderOneXYZ.countP (fun g => g matches .rx _) = 4 ∧
      trotterOrderOneXYZ.countP (fun g => g matches .rz _) = 4 := by decide

/-- Counts of H, CNOT and Rz gates, in that order. -/
def gateCounts (gs : List Gate) : ℕ × ℕ × ℕ :=
  gs.foldl (fun (h, cx, rz) => fun
    | .h _ => (h + 1, cx, rz)
    | .parity (.cx _) => (h, cx + 1, rz)
    | .parity (.rz _ _) => (h, cx, rz + 1)) (0, 0, 0)

/-- Each native circuit has eight H gates, eight CNOTs and twelve Rz rotations. -/
theorem trotter_gateCounts :
    gateCounts serialNativeTrotterStep = (8, 8, 12) ∧
      gateCounts optimized_trotterOrderOneXYZ = (8, 8, 12) := by decide

end QuantumProgram.Examples.QMFI
