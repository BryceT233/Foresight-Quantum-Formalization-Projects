/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Register.Ordered

/-!
# Ordered selections in homogeneous tensor memories

Shifting a selection leaves the first factor untouched. Selecting every site in order is
exactly the identity, including on operators that do not factor as a single tensor.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit

namespace QuantumProgram

/-- Shifting every selected site tensors its operator with the identity on the new head. -/
theorem orderedLift_succ (H : Qudit) {n k : ℕ} (r : Fin k ↪ Fin n)
    (X : Operator (tensorMemory (fun _ : Fin k => H))) :
    orderedLift (fun _ => H) (r.trans (Fin.succEmb n)) X =
      Operator.tensor (1 : Operator H) (orderedLift (fun _ => H) r X) := by
  induction k with
  | zero =>
    rw [orderedLift_empty, orderedLift_empty]
    exact (map_smul (Operator.oneTensorHom H _) X.trace 1).trans
      (congrArg (X.trace • ·) (map_one (Operator.oneTensorHom H _))) |>.symm
  | succ k ih =>
    induction X using Operator.tensor_induction_on with
    | htensor A B =>
      refine (orderedLift_tensor (fun _ => H) (r.trans (Fin.succEmb n)) A B).trans ?_
      exact (congrArg₂ (· * ·) (show
          (Register.site (fun _ => H) ((r.trans (Fin.succEmb n)) 0)).liftOperator A =
            (Operator.oneTensorHom H _) ((Register.site (fun _ => H) (r 0)).liftOperator A)
          from rfl) (ih ((Fin.succEmb k).trans r) B)).trans
        ((map_mul (Operator.oneTensorHom H _) _ _).symm.trans
          (congrArg (Operator.tensor 1) (orderedLift_tensor (fun _ => H) r A B).symm))
    | hadd A B ha hb =>
      let F := (Operator.oneTensorHom H _).comp (orderedLift (fun _ => H) r)
      exact (map_add (orderedLift (fun _ => H) (r.trans (Fin.succEmb n))) A B).trans
        ((congrArg₂ (· + ·) ha hb).trans (map_add F A B).symm)

/-- Selecting every site in its original order leaves an arbitrary joint operator unchanged. -/
theorem orderedLift_refl (H : Qudit) (n : ℕ)
    (X : Operator (tensorMemory (fun _ : Fin n => H))) :
    orderedLift (fun _ => H) (Function.Embedding.refl (Fin n)) X = X := by
  induction n with
  | zero =>
    have hs (F : ℂ →ₗ[ℂ] ℂ) (z : ℂ) : Operator.trace (H := 𝟙_ Qudit) F * z = F z := by
      rw [Operator.trace_scalar]
      simp
    rw [orderedLift_empty]
    apply LinearMap.ext
    intro (z : ℂ)
    exact hs X z
  | succ n ih =>
    induction X using Operator.tensor_induction_on with
    | htensor A B =>
      refine (orderedLift_tensor (fun _ => H) (Function.Embedding.refl (Fin (n + 1))) A B).trans ?_
      have ht := (orderedLift_succ H (Function.Embedding.refl (Fin n)) B).trans
        (congrArg (Operator.tensor 1) (ih B))
      exact (congrArg (fun Y : Operator (tensorMemory (fun _ : Fin (n + 1) => H)) =>
        (Register.site (fun _ => H) (0 : Fin (n + 1))).liftOperator A * Y) ht).trans
        ((Operator.tensor_mul_tensor A (1 : Operator H)
          (1 : Operator (tensorMemory (fun _ : Fin n => H))) B).trans
          (congrArg₂ Operator.tensor (mul_one A) (one_mul B)))
    | hadd A B ha hb => exact (map_add _ A B).trans (congrArg₂ (· + ·) ha hb)

/-- Selecting the entire tail is exactly the right tensor-factor embedding. -/
theorem orderedLift_tail (H : Qudit) (n : ℕ)
    (X : Operator (tensorMemory (fun _ : Fin n => H))) :
    orderedLift (fun _ => H) (Fin.succEmb n) X = Operator.tensor (1 : Operator H) X :=
  (orderedLift_succ H (Function.Embedding.refl (Fin n)) X).trans
    (congrArg (Operator.tensor 1) (orderedLift_refl H n X))

end QuantumProgram
