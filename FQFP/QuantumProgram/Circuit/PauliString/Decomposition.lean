/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/PauliStringExpCircuit.lean: basis changes and parity accumulation.
AxQM/Core/PauliStringExpCircuitBudget.lean: count the compute and uncompute gates.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.PauliString
public import FQFP.QuantumProgram.Circuit.Parametric.MultiControl
import FQFP.CQM.Qudit.State.Spectral.EnergyProjection

/-!
# Exact Pauli exponentials in the parameterized gate set

The first nonidentity site collects parity. Each other active site contributes one
CNOT on the way in and one on the way out. Scalar phases are explicit instructions,
including for the identity word on an empty register.
-/

@[expose] public noncomputable section

open CategoryTheory Qudit Qudit.PauliString QuantumProgram.Parametric NormedSpace

namespace QuantumProgram.PauliString

variable {n : ℕ}

/-- Nonidentity sites in increasing register order. -/
def active (g : Fin n → Fin 4) := (List.finRange n).filter fun i => g i != 0

lemma nodup_active (g : Fin n → Fin 4) : (active g).Nodup :=
  (List.nodup_finRange n).filter _

lemma length_active (g : Fin n → Fin 4) : (active g).length = weight g := by
  rw [← List.toFinset_card_of_nodup (nodup_active g)]
  have h : (active g).toFinset = support g := by ext; simp [active, support]
  rw [h, weight]

/-- Operand of a single-site instruction. -/
def wire (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, Function.injective_of_subsingleton _⟩

private abbrev lift (i : Fin n) := StraightLine.singleSiteLift (fun _ => Qubit) (wire i)

private lemma lift_eq (i : Fin n) (A : End Qubit) :
    lift i A = registerSiteOp (fun _ => Qubit) i A.asHom.hom :=
  (orderedLift_site (fun _ => Qubit) (wire i) 0 A.asHom.hom).trans
    (Register.liftOperator_site _ i _)

/-- Product of the local Pauli operators on the listed sites. -/
def siteProduct (g : Fin n → Fin 4) : List (Fin n) → Operator (RegisterSpace n)
  | [] => 1
  | i :: l => StraightLine.singleSiteLift (fun _ => Qubit) (wire i)
      (matrixToEnd (pauli (g i))) * siteProduct g l

private lemma siteProduct_apply (g : Fin n → Fin 4) (l : List (Fin n)) (hl : l.Nodup)
    (v : Fin n → Qubit.state) :
    siteProduct g l (registerVector (fun _ => Qubit) v) =
      registerVector (fun _ => Qubit) (fun i =>
        if i ∈ l then (matrixToEnd (pauli (g i))).asHom (v i) else v i) := by
  induction l with
  | nil => simp [siteProduct]; rfl
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    change lift i (matrixToEnd (pauli (g i)))
      (siteProduct g l (registerVector (fun _ => Qubit) v)) = _
    rw [ih hl, lift_eq]
    refine (registerSiteOp_registerVector (fun _ => Qubit) i _ _).trans ?_
    apply congrArg (registerVector (fun _ => Qubit))
    funext j
    by_cases h : j = i
    · subst j
      simp [hi]
    · simp [h]

/-- Any ordering covering the support once gives the same Pauli operator.
Extra identity sites are allowed. -/
theorem siteProduct_eq (g : Fin n → Fin 4) (l : List (Fin n)) (hl : l.Nodup)
    (hc : ∀ i, g i ≠ 0 → i ∈ l) : siteProduct g l = toOperator g := by
  let b := registerBasis (ZBasis 2) n
  apply (LinearMap.toMatrix b.toBasis b.toBasis).injective
  unfold toOperator
  rw [LinearMap.toMatrix_toLin]
  ext x y
  change LinearMap.toMatrixOrthonormal b _ x y = _
  rw [LinearMap.toMatrixOrthonormal_apply_apply]
  dsimp only [b]
  rw [registerBasis_apply, registerBasis_apply]
  change inner ℂ (registerVector (fun _ => Qubit) (fun i => ZBasis 2 (x i)))
    (siteProduct g l (registerVector (fun _ => Qubit) (fun i => ZBasis 2 (y i)))) = _
  rw [siteProduct_apply g _ hl, inner_registerVector, pauliString_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : inner ℂ (ZBasis 2 (x i)) ((matrixToEnd (pauli (g i))).asHom (ZBasis 2 (y i))) =
      pauli (g i) (x i) (y i) := by
    rw [← LinearMap.toMatrixOrthonormal_apply_apply (ZBasis 2)]
    change endToMatrix 2 (matrixToEnd _) _ _ = _
    rw [endToMatrix_matrixToEnd]
  by_cases hi : i ∈ l
  · rw [ite_eq_left hi, h]
  · simp [hi, not_not.mp (mt (hc i) hi), pauli, Matrix.one_apply, OrthonormalBasis.inner_eq_ite]

/-- The ordered product over the support agrees with the matrix definition. -/
theorem siteProduct_active (g : Fin n → Fin 4) :
    siteProduct g (active g) = toOperator g :=
  siteProduct_eq g _ (nodup_active g) fun i hi => by simp [active, hi]

private lemma commute_siteProduct (g : Fin n → Fin 4) (l : List (Fin n))
    {U : Operator (RegisterSpace n)} (h : ∀ i ∈ l, ∀ A : End Qubit, Commute U (lift i A)) :
    Commute U (siteProduct g l) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons i l ih =>
    rw [siteProduct]
    exact (h i (by simp) _).mul_right (ih fun j hj => h j (by simp [hj]))

private lemma commute_lift {i j : Fin n} (h : i ≠ j) (A B : End Qubit) :
    Commute (lift i A) (lift j B) :=
  commute_orderedLift (fun _ => Qubit) (wire i) (wire j) (fun _ _ => h) _ _

private lemma conjugate {x y : Instruction n} {xs : List (Instruction n)}
    {A B : Operator (RegisterSpace n)} {z : ℂ} (h : denote xs = exp (z • A))
    (hs : SemiconjBy y.program.toOperator A B)
    (hi : y.program.toOperator * x.program.toOperator = 1) :
    denote (x :: (xs ++ [y])) = exp (z • B) := by
  let : NormedAlgebra ℚ (Operator (RegisterSpace n)) := .restrictScalars ℚ ℂ _
  unfold denote at h ⊢
  rw [StraightLine.denote_cons, StraightLine.denote_append, StraightLine.denote_singleton,
    h, (hs.smul_right z).exp_right.eq, mul_assoc, hi, mul_one]

/-- Rotate a local Z factor to X or Y by a basis change around a circuit. -/
def changeAxis (i : Fin n) (m : Fin 4) (xs : List (Instruction n)) : List (Instruction n) :=
  let hs := Instruction.h (wire i) :: (xs ++ [.h (wire i)])
  if m = 1 then hs else if m = 2 then
    .phaseGate .negHalfPi (wire i) :: (hs ++ [.phaseGate .halfPi (wire i)])
  else xs

private lemma S_X : Qubit.S * Qubit.pauliX = Qubit.pauliY * Qubit.S := by
  apply (endToMatrix 2).injective
  simp [Qubit.endToMatrix_S, Qubit.pauliX, Qubit.pauliY, endToMatrix_matrixToEnd]

private lemma denote_changeAxis (i : Fin n) (m : Fin 4) (hm : m ≠ 0)
    (xs : List (Instruction n)) (A B : Operator (RegisterSpace n)) (z : ℂ)
    (ha : ∀ U, Commute (lift i U) A) (hb : ∀ U, Commute (lift i U) B)
    (h : denote xs = exp (z • (A * lift i Qubit.pauliZ * B))) :
    denote (changeAxis i m xs) = exp (z • (A * lift i (matrixToEnd (pauli m)) * B)) := by
  have step (U P Q : End Qubit) (hu : U * P = Q * U) :
      SemiconjBy (lift i U) (A * lift i P * B) (A * lift i Q * B) := by
    have e : SemiconjBy (lift i U) (lift i P) (lift i Q) := by
      rw [SemiconjBy, ← map_mul, ← map_mul, hu]
    exact (SemiconjBy.mul_right (ha U) e).mul_right (hb U)
  have hx := conjugate (x := .h (wire i)) (y := .h (wire i)) h
    (step _ _ _ Qubit.H_mul_pauliZ) (hadamard_mul_self _)
  fin_cases m
  · exact (hm rfl).elim
  · exact hx
  · apply conjugate (x := .phaseGate .negHalfPi (wire i)) (y := .phaseGate .halfPi (wire i))
      hx (step _ _ _ S_X)
    change lift i Qubit.S * lift i (Qubit.phaseShift (-Real.pi / 2)) = 1
    rw [← map_mul, Qubit.S, Qubit.phaseShift_mul, neg_div, add_neg_cancel,
      Qubit.phaseShift_zero, map_one]
  · exact h

private lemma parity_step (i t : Fin n) (hit : i ≠ t) :
    SemiconjBy (Instruction.cnot (cnotWires i t hit)).program.toOperator
      (lift t Qubit.pauliZ) (lift t Qubit.pauliZ * lift i Qubit.pauliZ) := by
  let r := cnotWires i t hit
  let C := (Instruction.cnot r).program.toOperator
  have h := denote_cnot_target_z_cnot r (.radians Real.pi) Qubit.phaseShift_pi
  unfold denote at h
  rw [StraightLine.denote_cons, StraightLine.denote_pair, StraightLine.denote_pair] at h
  have ht : targetWire r = wire t := by ext k; fin_cases k; rfl
  have hi : controlWire r = wire i := by ext k; fin_cases k; rfl
  rw [ht, hi] at h
  change C * lift t (Qubit.phaseShift Real.pi) * C =
    lift t (Qubit.phaseShift Real.pi) * lift i (Qubit.phaseShift Real.pi) at h
  rw [Qubit.phaseShift_pi] at h
  rw [SemiconjBy, ← h, mul_assoc (C * _), show C * C = 1 from cnot_mul_self r, mul_one]

/-- Accumulate the listed controls into a Z rotation on the target, then uncompute. -/
def parityCircuit (g : Fin n → Fin 4) (t : Fin n) (a : ℝ) :
    List (Fin n) → List (Instruction n)
  | [] => rotationZ (wire t) (2 * a)
  | i :: l =>
    let rest := parityCircuit g t a l
    if h : i ≠ t then
      let c := Instruction.cnot (cnotWires i t h)
      changeAxis i (g i) (c :: (rest ++ [c]))
    else rest

private lemma denote_parityCircuit (g : Fin n → Fin 4) (t : Fin n) (a : ℝ)
    (l : List (Fin n)) (hl : l.Nodup) (ht : t ∉ l) (hg : ∀ i ∈ l, g i ≠ 0) :
    denote (parityCircuit g t a l) =
      exp ((-Complex.I * (a : ℂ)) • (lift t Qubit.pauliZ * siteProduct g l)) := by
  induction l with
  | nil =>
    rw [parityCircuit, denote_rotationZ, siteProduct, mul_one]
    let F := (Register.site (fun _ => Qubit) t).liftOperator
    have hf (A : End Qubit) : lift t A = F A.asHom.hom :=
      orderedLift_site (fun _ => Qubit) (wire t) 0 _
    rw [hf, hf]
    change F (hamiltonianGate pauliZHamiltonian (2 * a / 2)).toOperator = _
    rw [map_hamiltonianGate, mul_div_cancel_left₀ a two_ne_zero]
    rfl
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    simp only [List.mem_cons, not_or] at ht
    obtain ⟨hti, ht⟩ := ht
    have hit := Ne.symm hti
    have hd : Commute (Instruction.cnot (cnotWires i t hit)).program.toOperator
        (siteProduct g l) := by
      apply commute_siteProduct
      intro j hj A
      apply commute_orderedLift (fun _ => Qubit) (cnotWires i t hit) (wire j)
      intro k _
      fin_cases k
      · exact fun (h : i = j) => hi (h.symm ▸ hj)
      · exact fun (h : t = j) => ht (h.symm ▸ hj)
    have h := conjugate (x := .cnot (cnotWires i t hit))
      (y := .cnot (cnotWires i t hit)) (ih hl ht (fun j hj => hg j (by simp [hj])))
      ((parity_step i t hit).mul_right hd) (cnot_mul_self _)
    rw [parityCircuit, dite_eq_left hit, siteProduct, ← mul_assoc]
    exact denote_changeAxis i _ (hg i (by simp)) _ _ _ _ (fun U => commute_lift hit U _)
      (fun U => commute_siteProduct g l fun j hj =>
        commute_lift (fun (e : i = j) => hi (e.symm ▸ hj)) U) h

/-- Compile a Pauli exponential exp(-i a P) with its exact global phase. -/
def compile (g : Fin n → Fin 4) (a : ℝ) : List (Instruction n) :=
  match active g with
  | [] => [.globalPhase (-a)]
  | t :: l => changeAxis t (g t) (parityCircuit g t a l)

/-- Exact operator semantics, including the identity word and negative angles. -/
theorem denote_compile (g : Fin n → Fin 4) (a : ℝ) :
    denote (compile g a) = exp ((-Complex.I * (a : ℂ)) • toOperator g) := by
  have hn := nodup_active g
  have hg : ∀ i ∈ active g, g i ≠ 0 := by simp [active]
  rw [← siteProduct_active, compile]
  cases h : active g with
  | nil =>
    rw [denote, StraightLine.denote_singleton, toOperator_globalPhase, siteProduct,
      Complex.ofReal_neg, neg_mul, mul_comm (a : ℂ), ← neg_mul]
    apply LinearMap.ext
    intro v
    exact (Operator.exp_apply_of_eigenvector (S := RegisterSpace n)
      (T := (-Complex.I * (a : ℂ)) • 1) (v := v) (z := -Complex.I * (a : ℂ)) rfl).symm
  | cons t l =>
    rw [h] at hn hg
    obtain ⟨ht, hl⟩ := List.nodup_cons.mp hn
    have e := denote_changeAxis t (g t) (hg t (by simp)) (parityCircuit g t a l)
      1 (siteProduct g l) (-Complex.I * (a : ℂ)) (fun _ => Commute.one_right _)
      (fun U => commute_siteProduct g l fun j hj =>
        commute_lift (fun (h : t = j) => ht (h.symm ▸ hj)) U)
      (by simpa only [one_mul] using
        denote_parityCircuit g t a l hl ht (fun j hj => hg j (by simp [hj])))
    simpa only [one_mul, siteProduct] using e

/-- Absorb the real Hamiltonian coefficient into the rotation angle. -/
theorem denote_compile_term (g : Fin n → Fin 4) (c s : ℝ) :
    denote (compile g (s * c)) = (hamiltonianGate (term g c) s).toOperator := by
  rw [denote_compile, toOperator_hamiltonianGate, hamiltonianRotation_val,
    hamiltonianGenerator, term]
  simp only [← Complex.coe_smul, smul_smul, Complex.ofReal_mul]
  rw [mul_left_comm (s : ℂ)]

/-- The gate list implements the existing abstract Pauli rotation. -/
theorem denote_compile_rotation (g : Fin n → Fin 4) (a : ℝ) :
    denote (compile g a) = (rotation g a).toOperator := by
  simpa only [mul_one, rotation] using denote_compile_term g 1 a

/-- Count Hadamards and local phase shifts separately from scalar phases. -/
def isSingle : Instruction n → Bool
  | .h _ | .phaseGate _ _ => true
  | _ => false

/-- Number of single-qubit gates used to change a site's basis and restore it. -/
def basisCost (m : Fin 4) : ℕ := if m = 1 then 2 else if m = 2 then 4 else 0

/-- Number of single-qubit gates, including the target phase on a nonempty support. -/
def singleCost (g : Fin n → Fin 4) : ℕ :=
  ((active g).map fun i => basisCost (g i)).sum + if active g = [] then 0 else 1

private lemma changeAxis_cost (i : Fin n) (m : Fin 4) (xs : List (Instruction n)) :
    cnotCount (changeAxis i m xs) = cnotCount xs ∧
    (changeAxis i m xs).countP isSingle = xs.countP isSingle + basisCost m ∧
    (changeAxis i m xs).length = xs.length + basisCost m := by
  unfold changeAxis basisCost
  split_ifs <;> simp [cnotCount, Instruction.isCnot, isSingle, List.countP_cons]

private lemma parityCircuit_cost (g : Fin n → Fin 4) (t : Fin n) (a : ℝ)
    (l : List (Fin n)) (ht : t ∉ l) :
    let xs := parityCircuit g t a l
    cnotCount xs = 2 * l.length ∧
    xs.countP isSingle = (l.map fun i => basisCost (g i)).sum + 1 ∧
    xs.length = cnotCount xs + xs.countP isSingle + 1 := by
  induction l with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i l ih =>
    simp only [List.mem_cons, not_or] at ht
    obtain ⟨hc, hs, he⟩ := ih ht.2
    rw [parityCircuit, dite_eq_left (Ne.symm ht.1)]
    dsimp only
    rw [(changeAxis_cost ..).1, (changeAxis_cost ..).2.1, (changeAxis_cost ..).2.2]
    simp only [cnotCount, List.countP_cons, List.countP_append, List.countP_nil,
      Instruction.isCnot, isSingle, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.sum_cons, Bool.false_eq_true, ite_false, ite_true] at *
    lia

/-- Exact instruction counts before any peephole optimization. Each block contains
one additional zero-wire scalar phase, including when its support is empty. -/
theorem compile_cost (g : Fin n → Fin 4) (a : ℝ) :
    cnotCount (compile g a) = 2 * (weight g - 1) ∧
    (compile g a).countP isSingle = singleCost g ∧
    (compile g a).length = 2 * (weight g - 1) + singleCost g + 1 := by
  have hn := nodup_active g
  rw [← length_active, compile, singleCost]
  cases h : active g with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons t l =>
    rw [h] at hn
    obtain ⟨hc, hs, he⟩ := parityCircuit_cost g t a l (List.nodup_cons.mp hn).1
    rw [(changeAxis_cost ..).1, (changeAxis_cost ..).2.1, (changeAxis_cost ..).2.2]
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.cons_ne_nil, ite_false]
    lia

/-- At most four single-qubit basis gates per active site plus the target phase. -/
theorem singleCost_le (g : Fin n → Fin 4) : singleCost g ≤ 4 * weight g + 1 := by
  have h (l : List (Fin n)) : (l.map fun i => basisCost (g i)).sum ≤ 4 * l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hi : basisCost (g i) ≤ 4 := by unfold basisCost; split_ifs <;> decide
      rw [List.map_cons, List.sum_cons, List.length_cons]
      lia
  rw [singleCost, ← length_active]
  exact Nat.add_le_add (h _) (by split <;> decide)

end QuantumProgram.PauliString
