/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Basis
public import FQFP.QuantumProgram.Circuit.StraightLine.Search
public import FQFP.QuantumProgram.Circuit.Parametric.MultiControl

/-!
# Exact Clifford block certificates

Tableau equality loses the scalar phase. For small active registers compare all computational
basis amplitudes over ℚ[√2, i]. The verifier is independent of the synthesis algorithm.
-/

@[expose] public section

open CategoryTheory Qudit

namespace QuantumProgram.CliffordT.Exact

variable {n : ℕ}

/-- Coefficients in the ordered basis 1, √2, i, i√2. -/
structure Amp where
  /-- Rational part of the real component. -/
  a : ℚ
  /-- Coefficient of √2 in the real component. -/
  b : ℚ
  /-- Rational part of the imaginary component. -/
  c : ℚ
  /-- Coefficient of √2 in the imaginary component. -/
  d : ℚ
  deriving DecidableEq

private noncomputable abbrev root : ℂ := ↑(Real.sqrt 2)
private noncomputable def val (p : Amp) : ℂ :=
  p.a + p.b * root + (p.c + p.d * root) * Complex.I

/-- Multiply an amplitude by i. -/
def timesI (p : Amp) : Amp := ⟨-p.c, -p.d, p.a, p.b⟩
/-- Interfere two branches with the sign and normalization of a Hadamard. -/
def combine (p q : Amp) (negative : Bool) : Amp :=
  let s : ℚ := if negative then -1 else 1
  ⟨p.b + s * q.b, (p.a + s * q.a) / 2, p.d + s * q.d, (p.c + s * q.c) / 2⟩

private theorem val_i (p : Amp) : val (timesI p) = Complex.I * val p := by
  simp only [timesI, val]
  push_cast
  linear_combination -(p.c + p.d * root : ℂ) * Complex.I_sq

private theorem val_combine (p q : Amp) (neg : Bool) :
    val (combine p q neg) = root⁻¹ * (val p + (if neg then -1 else 1) * val q) := by
  have sq : root ^ 2 = 2 := by
    unfold root
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have nz : root ≠ 0 := by
    intro h
    rw [h] at sq
    norm_num at sq
  rw [← mul_right_inj' nz, ← mul_assoc, mul_inv_cancel₀ nz, one_mul]
  cases neg <;> simp [combine, val] <;> ring_nf <;> rw [sq] <;> ring

/-- A small instruction set for checking matrix elements. -/
inductive Op (n : ℕ) where
  | x (w : Fin 1 ↪ Fin n)
  | s (w : Fin 1 ↪ Fin n)
  | h (w : Fin 1 ↪ Fin n)
  | cx (w : Fin 2 ↪ Fin n)

/-- Interpret a verifier instruction as a native gate. -/
def native : Op n → Instruction n
  | .x w => ⟨.x, w⟩
  | .s w => ⟨.s, w⟩
  | .h w => ⟨.h, w⟩
  | .cx w => ⟨.cnot, w⟩

/-- Translate Clifford primitives to the checking basis. -/
def lower : Instruction n → Option (List (Op n))
  | ⟨.x, w⟩ => some [.x w]
  | ⟨.y, w⟩ => some [.s w, .s w, .s w, .x w, .s w]
  | ⟨.z, w⟩ => some [.s w, .s w]
  | ⟨.h, w⟩ => some [.h w]
  | ⟨.s, w⟩ => some [.s w]
  | ⟨.cnot, r⟩ => some [.cx r]
  | ⟨.swap, r⟩ => some [.cx r, .cx (Parametric.reverseWires r), .cx r]
  | _ => none

private theorem y_eq :
    Qubit.S * Qubit.pauliX * Qubit.S * Qubit.S * Qubit.S = Qubit.pauliY := by
  rw [mul_assoc _ Qubit.S, Qubit.S_mul_self]
  apply (endToMatrix 2).injective
  simp [Qubit.S, Qubit.phaseShift, Qubit.pauliX, Qubit.pauliY, Qubit.pauliZ,
    endToMatrix_matrixToEnd, Complex.exp_pi_div_two_mul_I]

private theorem lower_sound {g : Instruction n} {ops : List (Op n)}
    (h : lower g = some ops) : denote (ops.map native) = g.program.toOperator := by
  obtain ⟨g, w⟩ := g
  cases g <;> cases h <;> simp only [List.map_cons, List.map_nil, native, denote_cons,
    denote_nil, one_mul]
  · let F := StraightLine.singleSiteLift (fun _ => Qubit) w
    change F Qubit.S * F Qubit.pauliX * F Qubit.S * F Qubit.S * F Qubit.S = F Qubit.pauliY
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, y_eq]
  · change StraightLine.singleSiteLift (fun _ => Qubit) w Qubit.S *
      StraightLine.singleSiteLift (fun _ => Qubit) w Qubit.S =
        StraightLine.singleSiteLift (fun _ => Qubit) w Qubit.pauliZ
    rw [← map_mul, Qubit.S_mul_self]
  · rw [toOperator_swap, ← Parametric.denote_three_cnot_eq_wireSwap]
    simp only [StraightLine.denote_cons, StraightLine.denote_nil, one_mul]
    rfl

private theorem h_eq : Qubit.H = root⁻¹ • (Qubit.pauliX + Qubit.pauliZ) := by
  apply (endToMatrix 2).injective
  simp [Qubit.H, Qubit.pauliX, Qubit.pauliZ, endToMatrix_matrixToEnd, root]

/-- Computational input or output. -/
abbrev Word (n : ℕ) := Fin n → Fin 2
private noncomputable abbrev ket (x : Word n) := registerBasis (ZBasis 2) n x
/-- Toggle the selected bit. -/
abbrev flip (w : Fin 1 ↪ Fin n) (x : Word n) :=
  Function.update x (w 0) (x (w 0) + 1)

private theorem x_basis (w : Fin 1 ↪ Fin n) (x : Word n) :
    (Instruction.mk .x w).program.toOperator (ket x) = ket (flip w x) :=
  CliffordT.x_basis w x

/-- The native S gate contributes a quarter turn on the one branch. -/
theorem s_basis (w : Fin 1 ↪ Fin n) (x : Word n) :
    (Instruction.mk .s w).program.toOperator (registerBasis (ZBasis 2) n x) =
      (if x (w 0) = 0 then 1 else Complex.I) • registerBasis (ZBasis 2) n x := by
  have h := Parametric.phaseGate_apply_registerBasis w .halfPi x
  simp only [Parametric.PhaseAngle.value, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I] at h
  exact h

/-- The two branches of a native Hadamard, with the flipped word first. -/
theorem h_basis (w : Fin 1 ↪ Fin n) (x : Word n) :
    (Instruction.mk .h w).program.toOperator (registerBasis (ZBasis 2) n x) =
      (↑(Real.sqrt 2) : ℂ)⁻¹ • (registerBasis (ZBasis 2) n (flip w x) +
        (if x (w 0) ≠ 0 then -1 else (1 : ℂ)) • registerBasis (ZBasis 2) n x) := by
  let F : End Qubit →ₐ[ℂ] Operator (qubitMemory n) :=
    ((orderedLift (fun _ => Qubit) w).toAlgHom.comp
      (Register.left Register.whole).liftOperator.toAlgHom).comp (endAlgEquiv Qubit).toAlgHom
  have sx : F Qubit.pauliX (ket x) = _ := x_basis w x
  have ss : F Qubit.S (ket x) = _ := s_basis w x
  change F Qubit.H (ket x) =
    root⁻¹ • (ket (flip w x) + (if x (w 0) ≠ 0 then -1 else (1 : ℂ)) • ket x)
  rw [h_eq, ← Qubit.S_mul_self, map_smul, map_add, map_mul, LinearMap.smul_apply,
    LinearMap.add_apply, sx, mul_apply_eq_comp, ss, map_smul, ss, smul_smul]
  by_cases h : x (w 0) = 0 <;> simp [h]

/-- Compute one matrix element without complex arithmetic at runtime. -/
def entry : List (Op n) → Word n → Word n → Amp
  | [], x, y => if x = y then ⟨1, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩
  | .x w :: gs, x, y => entry gs (flip w x) y
  | .s w :: gs, x, y =>
    let p := entry gs x y
    if x (w 0) = 0 then p else timesI p
  | .h w :: gs, x, y => combine (entry gs (flip w x) y) (entry gs x y) (x (w 0) != 0)
  | .cx w :: gs, x, y => entry gs (Function.update x (w 1) (x (w 0) + x (w 1))) y

private theorem entry_sound (gs : List (Op n)) (x y : Word n) :
    val (entry gs x y) =
      (registerBasis (ZBasis 2) n).toBasis.coord y (denote (gs.map native) (ket x)) := by
  induction gs generalizing x with
  | nil =>
    simp only [entry, List.map_nil, denote_nil, one_apply_eq_self, Module.Basis.coord_apply]
    rw [show ket x = (registerBasis (ZBasis 2) n).toBasis x from rfl, Module.Basis.repr_self_apply]
    split <;> simp [val, *]
  | cons g gs ih =>
    cases g with
    | x w => rw [entry, ih, List.map_cons, denote_cons, mul_apply_eq_comp, native, x_basis]
    | s w =>
      simp only [entry, List.map_cons, denote_cons, mul_apply_eq_comp, native, ket, s_basis,
        map_smul]
      split <;> simp [val_i, *]
    | h w =>
      simp only [entry, val_combine, ih, List.map_cons, denote_cons, mul_apply_eq_comp,
        native, ket, h_basis, map_smul, map_add, smul_eq_mul, bne_iff_ne, root]
    | cx w =>
      simp only [entry, ih, List.map_cons, denote_cons, mul_apply_eq_comp, native, ket, cnot_basis]


/-- Lowering a supported instruction list preserves its full operator. -/
theorem translate_sound {gs : List (Instruction n)} {ops : List (Op n)}
    (h : StraightLine.translate? lower gs = some ops) : denote (ops.map native) = denote gs := by
  let act := Instruction.program ∘ (native (n := n))
  have eq (xs : List (Op n)) : denote (xs.map native) = StraightLine.denote act xs := by
    induction xs with
    | nil => rfl
    | cons g xs ih => rw [List.map_cons, denote_cons, ih, StraightLine.denote_cons]; rfl
  rw [eq]
  exact StraightLine.denote_translate Instruction.program act
    (fun {_ _} hit => (eq _).symm.trans (lower_sound hit)) h

/-- Compare exact matrix entries. Runtime is exponential in the register size and in
the number of Hadamards. Callers should first restrict the active register and branching. -/
def check (gs hs : List (Instruction n)) : Bool :=
  match StraightLine.translate? lower gs, StraightLine.translate? lower hs with
  | some a, some b => decide (∀ x y, entry a x y = entry b x y)
  | _, _ => false

theorem check_sound {gs hs : List (Instruction n)} (h : check gs hs) :
    denote gs = denote hs := by
  unfold check at h
  split at h
  · rename_i a b ha hb
    rw [← translate_sound ha, ← translate_sound hb]
    apply (registerBasis (ZBasis 2) n).toBasis.ext
    intro x
    apply (registerBasis (ZBasis 2) n).toBasis.repr.injective
    ext y : 1
    have e := congrArg val (of_decide_eq_true h x y)
    rw [entry_sound, entry_sound] at e
    exact e
  · contradiction

end QuantumProgram.CliffordT.Exact
