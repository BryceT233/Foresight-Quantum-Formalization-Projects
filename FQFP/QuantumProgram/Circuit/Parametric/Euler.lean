/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Parametric.Relations

/-!
# The exact Euler circuit relation

Figure 3 (E) of Clément, Delorme and Perdrix (https://arxiv.org/abs/2311.07476).
We compare the two local matrices in the computational basis, then lift the equality to
any wire. The scalar multiplying the matrix is retained throughout.
-/

@[expose] public noncomputable section

open CategoryTheory Qudit Complex
open scoped ComplexConjugate
namespace QuantumProgram.Parametric

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private def cis (a : ℝ) : ℂ := exp (a * I)
private theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp [cis, add_mul, exp_add]
private theorem cis_trig (a : ℝ) : cis a = ↑(Real.cos a) + ↑(Real.sin a) * I :=
  exp_ofReal_mul_I _
private theorem cis_cancel (a : ℝ) : cis (-a) * cis a = 1 := by
  rw [← cis_add]; simp [cis]
private theorem conj_cis (a : ℝ) : conj (cis a) = cis (-a) := by
  simp [cis, ← exp_conj]

private def phaseMat (a : ℝ) : Mat := !![1, 0; 0, cis a]
private def centered (t : ℝ) : Mat := !![cis (-t), 0; 0, cis t]
private def rotMat (a : ℝ) : Mat :=
  let c : ℂ := Real.cos (a / 2)
  let s : ℂ := Real.sin (a / 2)
  !![c, -I * s; -I * s, c]

private theorem phaseMat_centered (a : ℝ) :
    phaseMat a = cis (a / 2) • centered (a / 2) := by
  have h : cis (a / 2) * cis (-(a / 2)) = 1 := by rw [← cis_add]; simp [cis]
  have hh : cis (a / 2) * cis (a / 2) = cis a := by rw [← cis_add, add_halves]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseMat, centered, smul_eq_mul, h, hh]

private def hadMat : Mat := endToMatrix 2 Qubit.H

private theorem had_centered (a : ℝ) :
    hadMat * centered (a / 2) * hadMat = rotMat a := by
  let M : Mat := !![1, 1; 1, -1]
  have hh : hadMat = ((Real.sqrt 2 : ℂ)⁻¹) • M := endToMatrix_matrixToEnd _
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, ← sq]
    norm_cast
    norm_num
  rw [hh, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, centered, rotMat, cis_trig, smul_eq_mul] <;> ring

private def normalMat (z w : ℂ) : Mat := !![conj z, -I * w; -I * conj w, z]

private theorem input_matrix (a b c : ℝ) :
    rotMat c * phaseMat b * rotMat a = cis (b / 2) • normalMat (eulerZ a b c) (eulerZ' a b c) := by
  rw [phaseMat_centered, Matrix.mul_smul, Matrix.smul_mul]
  apply congrArg (cis (b / 2) • ·)
  have plus : (a + c) / 2 = a / 2 + c / 2 := by ring
  have minus : (a - c) / 2 = a / 2 - c / 2 := by ring
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [rotMat, centered, normalMat, eulerZ, eulerZ', cis_trig, plus, minus,
      Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub,
      mul_re, mul_im, -ofReal_cos, -ofReal_sin] <;> ring

private theorem output_matrix (t : ℝ) (z w : ℂ) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) :
    let p := EulerAngles.ofCoordinates t z w
    cis p.global • (phaseMat p.last * rotMat p.middle * phaseMat p.first) =
      cis t • normalMat z w := by
  obtain ⟨u, v, d, hp, hc, hs, hz, hw⟩ := EulerAngles.ofCoordinates_spec t z w h
  dsimp only
  rw [hp]
  have wrap (s : ℝ) : cis (phaseRepresentative s) = cis s := exp_phaseRepresentative s
  change cis (phaseRepresentative (t - u)) •
    (phaseMat (phaseRepresentative (u - v)) * rotMat d * phaseMat (phaseRepresentative (u + v))) = _
  simp only [phaseMat, rotMat, hc, hs, wrap]
  change (‖z‖ : ℂ) * cis u = z at hz
  change (‖w‖ : ℂ) * cis v = w at hw
  conv_rhs => rw [← hz, ← hw]
  simp only [normalMat, map_mul, conj_ofReal, conj_cis]
  have e₀ : cis (t - u) = cis t * cis (-u) := by rw [← cis_add, sub_eq_add_neg]
  have e₁ : cis (t - u) * cis (u + v) = cis t * cis v := by
    rw [← cis_add, ← cis_add]; congr 1; ring
  have e₂ : cis (t - u) * cis (u - v) = cis t * cis (-v) := by
    rw [← cis_add, ← cis_add]; congr 1; ring
  have e₃ : cis (t - u) * cis (u - v) * cis (u + v) = cis t * cis u := by
    rw [← cis_add, ← cis_add, ← cis_add]; congr 1; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]
  · linear_combination (‖z‖ : ℂ) * e₀
  · linear_combination (I * (‖w‖ : ℂ)) * e₁
  · linear_combination (I * (‖w‖ : ℂ)) * e₂
  · linear_combination (‖z‖ : ℂ) * e₃

private abbrev endAct {n : ℕ} (r : Fin 1 ↪ Fin n) : End Qubit →ₐ[ℂ] Operator (qubitMemory n) :=
  ((orderedLift (fun _ => Qubit) r).toAlgHom.comp
    (Register.left Register.whole).liftOperator.toAlgHom).comp (endAlgEquiv Qubit).toAlgHom

private abbrev matAct {n : ℕ} (r : Fin 1 ↪ Fin n) : Mat →ₐ[ℂ] Operator (qubitMemory n) :=
  (endAct r).comp (endToMatrix 2).symm.toAlgHom

private theorem h_matrix {n : ℕ} (r : Fin 1 ↪ Fin n) :
    (Instruction.h r).program.toOperator = matAct r hadMat := by
  change endAct r Qubit.H = endAct r ((endToMatrix 2).symm (endToMatrix 2 Qubit.H))
  rw [AlgEquiv.symm_apply_apply]

private theorem phase_matrix {n : ℕ} (r : Fin 1 ↪ Fin n) (a : ℝ) :
    (Instruction.phase a r).program.toOperator = matAct r (phaseMat a) := by
  have h : endToMatrix 2 (Qubit.phaseShift a) = phaseMat a := endToMatrix_matrixToEnd _
  change endAct r (Qubit.phaseShift a) = endAct r ((endToMatrix 2).symm (phaseMat a))
  rw [← h, AlgEquiv.symm_apply_apply]

private theorem rotation_matrix {n : ℕ} (r : Fin 1 ↪ Fin n) (a : ℝ) :
    denote (rotationX r a) = matAct r (rotMat a) := by
  simp only [rotationX, denote, StraightLine.denote_cons, StraightLine.denote_nil, one_mul,
    h_matrix, phase_matrix, toOperator_globalPhase, mul_smul_comm, mul_one]
  rw [← map_mul, ← map_mul, ← map_smul, phaseMat_centered, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, had_centered]
  have cancel : exp (((-a / 2 : ℝ) : ℂ) * I) * cis (a / 2) = 1 := by
    rw [neg_div]; exact cis_cancel _
  rw [cancel, one_smul]

/-- Scalar, outer phase gates and middle X rotation in the output of the Euler rule. -/
def eulerCircuit {n : ℕ} (r : Fin 1 ↪ Fin n) (p : EulerAngles) : List (Instruction n) :=
  [.globalPhase p.global, .phase p.first r] ++ rotationX r p.middle ++ [.phase p.last r]

/-- Figure 3 (E), with computed output angles, on any wire of any register. -/
theorem denote_rotationX_phase_rotationX {n : ℕ} (r : Fin 1 ↪ Fin n) (a b c : ℝ) :
    denote (rotationX r a ++ [.phase b r] ++ rotationX r c) = denote (eulerCircuit r
      (eulerAngles a b c)) := by
  let p := eulerAngles a b c
  have append (xs ys : List (Instruction n)) : denote (xs ++ ys) = denote ys * denote xs :=
    StraightLine.denote_append _ _ _
  have singleton (g : Instruction n) : denote [g] = g.program.toOperator := by
    simp only [denote, StraightLine.denote_cons, StraightLine.denote_nil, one_mul]
  have pair (q : EulerAngles) : denote [.globalPhase q.global, .phase q.first r] =
      cis q.global • matAct r (phaseMat q.first) := by
    simp only [denote, StraightLine.denote_cons, StraightLine.denote_nil, one_mul,
      toOperator_globalPhase, phase_matrix, mul_smul_comm, mul_one, cis]
  change _ = denote (eulerCircuit r p)
  simp only [eulerCircuit, append, singleton, pair, rotation_matrix, phase_matrix,
    mul_smul_comm, ← map_mul (matAct r), ← map_smul (matAct r)]
  apply congrArg (matAct r)
  simp only [← mul_assoc]
  exact (input_matrix a b c).trans
    (output_matrix (b / 2) (eulerZ a b c) (eulerZ' a b c) (euler_norm_sq a b c)).symm

private theorem normalMat_mul (p q : EulerCoordinates) :
    normalMat (p.thenGate q).z (p.thenGate q).w = normalMat q.z q.w * normalMat p.z p.w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [EulerCoordinates.thenGate, normalMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [I_sq] <;> ring

private theorem norm_thenGate (p q : EulerCoordinates) :
    ‖(p.thenGate q).z‖ ^ 2 + ‖(p.thenGate q).w‖ ^ 2 =
      (‖p.z‖ ^ 2 + ‖p.w‖ ^ 2) * (‖q.z‖ ^ 2 + ‖q.w‖ ^ 2) := by
  simp only [EulerCoordinates.thenGate, Complex.sq_norm, normSq_apply, sub_re, sub_im, add_re,
    add_im, mul_re, mul_im, conj_re, conj_im]
  ring

private theorem hadamard_norm :
    ‖EulerCoordinates.hadamard.z‖ ^ 2 + ‖EulerCoordinates.hadamard.w‖ ^ 2 = 1 := by
  suffices (Real.sqrt 2)⁻¹ ^ 2 + (Real.sqrt 2)⁻¹ ^ 2 = 1 by
    simpa [EulerCoordinates.hadamard, abs_of_nonneg (Real.sqrt_nonneg _)] using this
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem phase_norm (a : ℝ) :
    ‖(EulerCoordinates.phase a).z‖ ^ 2 + ‖(EulerCoordinates.phase a).w‖ ^ 2 = 1 := by
  change ‖exp (((a / 2 : ℝ) : ℂ) * I)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1
  rw [norm_exp_ofReal_mul_I]
  norm_num

private theorem EulerWord.norm_coordinates (word : EulerWord) :
    ‖word.coordinates.z‖ ^ 2 + ‖word.coordinates.w‖ ^ 2 = 1 := by
  cases word with
  | nil => simp [EulerWord.coordinates]
  | hadamard w => rw [coordinates, norm_thenGate, w.norm_coordinates, hadamard_norm, mul_one]
  | phase w a => rw [coordinates, norm_thenGate, w.norm_coordinates, phase_norm, mul_one]
  | scalar w a => exact w.norm_coordinates
termination_by structural word

private def coordMat (p : EulerCoordinates) : Mat := cis p.angle • normalMat p.z p.w

private theorem coordMat_thenGate (p q : EulerCoordinates) :
    coordMat (p.thenGate q) = coordMat q * coordMat p := by
  simp only [coordMat, normalMat_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show (p.thenGate q).angle = q.angle + p.angle from add_comm .., cis_add,
    mul_comm (cis q.angle)]

private theorem coordMat_hadamard : coordMat .hadamard = hadMat := by
  have hh : hadMat = ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 1; 1, -1] := endToMatrix_matrixToEnd _
  rw [hh]
  have hpi : cis (Real.pi / 2) = I := by simp [cis, ofReal_div, exp_pi_div_two_mul_I]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coordMat, EulerCoordinates.hadamard, normalMat, hpi,
    smul_eq_mul] <;> ring_nf <;> simp [I_sq]

private theorem coordMat_phase (a : ℝ) : coordMat (.phase a) = phaseMat a := by
  rw [phaseMat_centered]
  apply congrArg (cis (a / 2) • ·)
  change normalMat (cis (a / 2)) 0 = centered (a / 2)
  simp [normalMat, centered, conj_cis]

/-- Instructions of a single-wire word on the selected register, in execution order. -/
def EulerWord.emit {n : ℕ} (r : Fin 1 ↪ Fin n) : EulerWord → List (Instruction n)
  | .nil => []
  | .hadamard w => w.emit r ++ [.h r]
  | .phase w a => w.emit r ++ [.phaseGate a r]
  | .scalar w a => w.emit r ++ [.scalarGate a]

private theorem EulerWord.denote_emit {n : ℕ} (r : Fin 1 ↪ Fin n) (w : EulerWord) :
    denote (w.emit r) = matAct r (coordMat w.coordinates) := by
  have snoc (xs : List (Instruction n)) (g : Instruction n) :
      denote (xs ++ [g]) = g.program.toOperator * denote xs :=
    (StraightLine.denote_append Instruction.program xs [g]).trans
      (congrArg (· * denote xs) (StraightLine.denote_singleton _ _))
  cases w with
  | nil =>
    have h : normalMat 1 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [normalMat]
    change 1 = matAct r (cis 0 • normalMat 1 0)
    rw [h, show cis 0 = 1 by simp [cis], one_smul, map_one]
  | hadamard w =>
    rw [emit, snoc, w.denote_emit,
      EulerWord.coordinates, coordMat_thenGate, map_mul, coordMat_hadamard, h_matrix]
  | phase w a =>
    rw [emit, snoc, w.denote_emit,
      EulerWord.coordinates, coordMat_thenGate, map_mul, coordMat_phase]
    exact congrArg (· * _) (phase_matrix r a.value)
  | scalar w a =>
    rw [emit, snoc, w.denote_emit,
      toOperator_scalarGate, smul_mul_assoc, one_mul, EulerWord.coordinates]
    change cis a.value • matAct r (cis w.coordinates.angle • _) =
      matAct r (cis (w.coordinates.angle + a.value) • _)
    rw [cis_add, map_smul, map_smul, smul_smul, mul_comm (cis a.value)]
termination_by structural w

/-- Six native instructions implementing the word, including its single scalar instruction. -/
def EulerWord.synthesize {n : ℕ} (r : Fin 1 ↪ Fin n) (w : EulerWord) : List (Instruction n) :=
  [.scalarGate (.euler .scalar w), .phaseGate (.euler .first w) r, .h r,
    .phaseGate (.euler .middle w) r, .h r, .phaseGate (.euler .last w) r]

/-- Euler resynthesis preserves the full register operator for every input word. -/
theorem EulerWord.denote_synthesize {n : ℕ} (r : Fin 1 ↪ Fin n) (w : EulerWord) :
    denote (w.synthesize r) = denote (w.emit r) := by
  let c := w.coordinates
  let e := EulerAngles.ofCoordinates c.angle c.z c.w
  rw [w.denote_emit]
  have out := congrArg (matAct r) (output_matrix c.angle c.z c.w w.norm_coordinates)
  change matAct r (cis e.global • (phaseMat e.last * rotMat e.middle * phaseMat e.first)) =
    matAct r (coordMat c) at out
  refine Eq.trans ?_ out
  change denote [.globalPhase (e.global - e.middle / 2), .phase e.first r, .h r,
    .phase e.middle r, .h r, .phase e.last r] = _
  simp only [StraightLine.denote_cons, StraightLine.denote_nil, one_mul, toOperator_globalPhase,
    h_matrix, phase_matrix, mul_smul_comm, mul_one, ← map_mul, ← map_smul]
  apply congrArg (matAct r)
  rw [phaseMat_centered e.middle, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    smul_smul]
  have hs : cis (e.global - e.middle / 2) * cis (e.middle / 2) = cis e.global := by
    rw [← cis_add, sub_add_cancel]
  rw [← had_centered e.middle]
  simp only [mul_assoc, cis] at hs ⊢
  rw [hs]

end QuantumProgram.Parametric
