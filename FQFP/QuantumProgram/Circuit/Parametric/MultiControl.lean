/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Parametric.Relations
public import FQFP.QuantumProgram.Register.Permutation

/-!
# Recursive multi-controlled phase

Figure 2 (5) of Clément, Delorme and Perdrix, *Minimal Equational Theories for Quantum
Circuits* (https://arxiv.org/abs/2311.07476). The head of the control list is the control
nearest the target in the recursion. All other controls are shared by the three smaller phases.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Qudit Complex
open scoped TensorProduct

namespace QuantumProgram.Parametric

variable {n : ℕ}

private abbrev word (x : Fin n → Fin 2) := registerBasis (ZBasis 2) n x

private theorem word_succ {n : ℕ} (x : Fin (n + 1) → Fin 2) :
    word x = ZBasis 2 (x 0) ⊗ₜ[ℂ] word (Fin.tail x) := by
  simp only [word, registerBasis_apply]
  rfl

private theorem site_step (i : Fin n) (x : Fin n → Fin 2) (A : Operator Qubit)
    (v : Fin 2) (s : ℂ) (h : A (ZBasis 2 (x i)) = s • ZBasis 2 v) :
    (Register.site (fun _ => Qubit) i).liftOperator A (word x) =
      s • word (Function.update x i v) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [word_succ x, word_succ (Function.update x i v)]
    cases i using Fin.cases with
    | zero =>
      change Operator.tensor A (1 : Operator (qubitMemory n)) (_ ⊗ₜ[ℂ] _) = _
      rw [Operator.tensor_apply, one_apply_eq_self, h, Function.update_self,
        Fin.tail_update_zero]
      exact (TensorProduct.smul_tmul' ..).symm
    | succ j =>
      change Operator.tensor 1 ((Register.site (fun _ => Qubit) j).liftOperator A) (_ ⊗ₜ[ℂ] _) = _
      rw [Operator.tensor_apply, one_apply_eq_self, ih j (Fin.tail x) h,
        Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.tail_update_succ,
        TensorProduct.tmul_smul]
      rfl

/-- Ordered CNOT operands with the indicated distinct control and target. -/
def cnotWires (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨![c, t], by intro i j e; fin_cases i <;> fin_cases j <;> simp_all⟩

private theorem phase_basis (r : Fin 1 ↪ Fin n) (a : ℝ) (x : Fin n → Fin 2) :
    (Instruction.phase a r).program.toOperator (word x) =
      (if x (r 0) = 0 then 1 else exp (a * I)) • word x := by
  have lift := orderedLift_site (fun _ : Fin n => Qubit) r 0 (Qubit.phaseShift a).asHom.hom
  change (Instruction.phaseGate (.radians a) r).program.toOperator (word x) = _
  rw [show (Instruction.phaseGate (.radians a) r).program.toOperator = _ from lift]
  simpa only [Function.update_eq_self] using
    site_step (r 0) x _ _ _ (Qubit.phaseShift_basis a (x (r 0)))

/-- A placed symbolic phase multiplies a basis word according to its selected bit. -/
theorem phaseGate_apply_registerBasis (r : Fin 1 ↪ Fin n) (a : PhaseAngle) (x : Fin n → Fin 2) :
    (Instruction.phaseGate a r).program.toOperator (registerBasis (ZBasis 2) n x) =
      (if x (r 0) = 0 then 1 else exp (a.value * I)) • registerBasis (ZBasis 2) n x :=
  phase_basis r a.value x

/-- On a computational basis input CNOT adds the control bit modulo two to the target. -/
theorem cnot_apply_registerBasis (r : Fin 2 ↪ Fin n) (x : Fin n → Fin 2) :
    (Instruction.cnot r).program.toOperator (registerBasis (ZBasis 2) n x) =
      registerBasis (ZBasis 2) n (Function.update x (r 1) (x (r 0) + x (r 1))) := by
  let proj (b : Fin 2) := Operator.outer (ZBasis 2 b) (ZBasis 2 b)
  have hp (b : Fin 2) (y : Fin n → Fin 2) :
      (Register.site (fun _ => Qubit) (r 0)).liftOperator (proj b) (word y) =
        (if b = y (r 0) then (1 : ℂ) else 0) • word y := by
    apply Eq.trans (site_step (r 0) y _ (y (r 0)) _ ?_) (by rw [Function.update_eq_self])
    simp only [proj, Operator.outer_apply, (ZBasis 2).inner_eq_ite]
    split <;> simp_all
  have hx := site_step (r 1) x Qubit.pauliX.asHom.hom (1 + x (r 1)) 1
    (by simpa only [one_smul] using Qubit.pauliX_basis (x (r 1)))
  have hc : Qubit.CNOT.hom = Operator.tensor (proj 0) 1 +
      Operator.tensor (proj 1) Qubit.pauliX.asHom.hom := by
    rw [Qubit.CNOT_eq_controlled_pauliX]
    rfl
  rw [pairLift_cnot, hc, map_add (pairLift r), pairLift_tensor, pairLift_tensor,
    map_one, mul_one, LinearMap.add_apply,
    mul_apply_eq_comp, hx, one_smul, hp, hp, Function.update_of_ne (r.injective.ne (by decide))]
  generalize h : x (r 0) = b
  fin_cases b <;> simp

/-- CNOTs commute when neither one writes the control bit read by the other. -/
theorem commute_cnot_cnot (r s : Fin 2 ↪ Fin n) (hrs : r 0 ≠ s 1) (hsr : s 0 ≠ r 1) :
    Commute (Instruction.cnot r).program.toOperator (Instruction.cnot s).program.toOperator := by
  apply (registerBasis (Qudit.ZBasis 2) n).toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, cnot_apply_registerBasis]
  apply congrArg (registerBasis (Qudit.ZBasis 2) n)
  funext i
  by_cases ht : r 1 = s 1 <;> by_cases hi : i = r 1 <;> by_cases hj : i = s 1 <;>
    simp_all [Function.update_apply, add_left_comm]

/-- A target bit flip commutes with the controlled bit flip on the same target. -/
theorem commute_cnot_target_x (r : Fin 2 ↪ Fin n) :
    Commute (Instruction.cnot r).program.toOperator
      ((Register.site (fun _ => Qubit) (r 1)).liftOperator Qubit.pauliX.asHom.hom) := by
  have flip (x : Fin n → Fin 2) :
      (Register.site (fun _ => Qubit) (r 1)).liftOperator Qubit.pauliX.asHom.hom (word x) =
        word (Function.update x (r 1) (1 + x (r 1))) := by
    simpa only [one_smul] using site_step (r 1) x _ _ 1
      (by simpa only [one_smul] using Qubit.pauliX_basis (x (r 1)))
  apply (registerBasis (ZBasis 2) n).toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, flip, cnot_apply_registerBasis,
    Function.update_self, Function.update_of_ne (r.injective.ne (by decide : (0 : Fin 2) ≠ 1)),
    Function.update_idem, add_left_comm]

/-- Figure 2 (5) expanded as primitive instructions; an empty control list gives one phase gate. -/
def multiControlledPhase : (cs : List (Fin n)) → (t : Fin n) → (t :: cs).Nodup →
    ℝ → List (Instruction n)
  | [], t, _, a => [.phase a ⟨fun _ => t, Function.injective_of_subsingleton _⟩]
  | c :: cs, t, h, a =>
    let ht := List.nodup_cons.mp h
    have htc : t ≠ c ∧ t ∉ cs := by simpa only [List.mem_cons, not_or] using ht.1
    let cx := Instruction.cnot (cnotWires c t htc.1.symm)
    let rest := List.nodup_cons.mpr ⟨htc.2, (List.nodup_cons.mp ht.2).2⟩
    multiControlledPhase cs c ht.2 (a / 2) ++ multiControlledPhase cs t rest (a / 2) ++
      [cx] ++ multiControlledPhase cs t rest (-(a / 2)) ++ [cx]

private def phaseFactor (cs : List (Fin n)) (t : Fin n) (a : ℝ) (x : Fin n → Fin 2) : ℂ :=
  if (∀ i ∈ cs, x i = 1) ∧ x t = 1 then exp (a * I) else 1

private theorem phaseFactor_step {cs : List (Fin n)} {c t : Fin n} (ht : t ∉ cs)
    (a : ℝ) (x : Fin n → Fin 2) :
    phaseFactor cs c (a / 2) x * phaseFactor cs t (a / 2) x *
      phaseFactor cs t (-(a / 2)) (Function.update x t (x c + x t)) =
      phaseFactor (c :: cs) t a x := by
  have shared : (∀ i ∈ cs, Function.update x t (x c + x t) i = 1) ↔ ∀ i ∈ cs, x i = 1 :=
    forall_congr' fun i => forall_congr' fun hi => by
      have hne : i ≠ t := fun e => ht (e ▸ hi)
      rw [Function.update_of_ne hne]
  simp only [phaseFactor, shared, Function.update_self, List.forall_mem_cons]
  by_cases hs : ∀ i ∈ cs, x i = 1
  · simp only [eq_true hs, true_and, and_true]
    generalize x c = b
    generalize x t = d
    fin_cases b <;> fin_cases d <;> norm_num [← exp_add]
    congr 1
    ring
  · simp [hs]

/-- The expanded circuit multiplies precisely the all-one selected basis words by the phase. -/
theorem multiControlledPhase_apply_registerBasis (cs : List (Fin n)) (t : Fin n)
    (h : (t :: cs).Nodup) (a : ℝ) (x : Fin n → Fin 2) :
    denote (multiControlledPhase cs t h a) (registerBasis (ZBasis 2) n x) =
      (if (∀ i ∈ cs, x i = 1) ∧ x t = 1 then exp (a * I) else 1) •
        registerBasis (ZBasis 2) n x := by
  change _ = phaseFactor cs t a x • word x
  induction cs generalizing t a x with
  | nil =>
    simp only [multiControlledPhase, denote, StraightLine.denote_cons, StraightLine.denote_nil,
      one_mul]
    rw [phase_basis]
    simp only [phaseFactor, List.not_mem_nil, false_implies, implies_true, true_and]
    generalize x t = b
    fin_cases b <;> rfl
  | cons c cs ih =>
    have ht : t ∉ cs := fun hi => (List.nodup_cons.mp h).1 (List.mem_cons_of_mem _ hi)
    have hct : c ≠ t := fun e => (List.nodup_cons.mp h).1 (List.mem_cons.mpr (Or.inl e.symm))
    let y := Function.update x t (x c + x t)
    have cx (b : Fin n → Fin 2) :
        (Instruction.cnot (cnotWires c t hct)).program.toOperator (word b) =
          word (Function.update b t (b c + b t)) := cnot_apply_registerBasis _ b
    have undo : Function.update y t (y c + y t) = x := by
      simp only [y, Function.update_of_ne hct, Function.update_self, Function.update_idem]
      have twice (u v : Fin 2) : u + (u + v) = v := by fin_cases u <;> fin_cases v <;> rfl
      rw [twice, Function.update_eq_self]
    have append (xs ys : List (Instruction n)) : denote (xs ++ ys) = denote ys * denote xs :=
      StraightLine.denote_append _ _ _
    simp only [multiControlledPhase, append, mul_apply_eq_comp]
    rw [ih, map_smul, ih]
    have oneCx : denote [Instruction.cnot (cnotWires c t hct)] =
        (Instruction.cnot (cnotWires c t hct)).program.toOperator := by
      simp only [denote, StraightLine.denote_cons, StraightLine.denote_nil, one_mul]
    simp only [oneCx, map_smul]
    rw [cx x]
    change _ = phaseFactor (c :: cs) t a x • word x
    rw [ih t _ _ y]
    simp only [map_smul]
    rw [cx y, undo]
    simp only [smul_smul, ← mul_assoc]
    exact congrArg (· • word x) (phaseFactor_step ht a x)

/-- A full turn with any number of controls denotes the identity, including Figure 3 (I). -/
theorem denote_multiControlledPhase_two_pi (cs : List (Fin n)) (t : Fin n)
    (h : (t :: cs).Nodup) : denote (multiControlledPhase cs t h (2 * Real.pi)) = denote [] := by
  apply (registerBasis (ZBasis 2) n).toBasis.ext
  intro x
  rw [OrthonormalBasis.coe_toBasis, multiControlledPhase_apply_registerBasis]
  simp [denote, StraightLine.denote_nil, exp_two_pi_mul_I]

end QuantumProgram.Parametric
