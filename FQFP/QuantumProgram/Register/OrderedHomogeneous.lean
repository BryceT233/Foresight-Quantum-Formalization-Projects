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

/-- Lift from a nonempty homogeneous selection, with the first tensor factor explicit.
This keeps the input type independent of the embedding, so rules for operators on the
head and tail match without unfolding the recursive register. -/
noncomputable abbrev orderedLiftCons (H : Qudit) {n k : ℕ} (r : Fin (k + 1) ↪ Fin n) :
    Operator (H ⊗ tensorMemory (fun _ : Fin k => H)) →⋆ₐ[ℂ]
      Operator (tensorMemory (fun _ : Fin n => H)) :=
  orderedLift (fun _ => H) r

/-- A product on the selected head and tail lifts to the product of their separate actions. -/
theorem orderedLiftCons_tensor (H : Qudit) {n k : ℕ} (r : Fin (k + 1) ↪ Fin n)
    (X : Operator H) (Y : Operator (tensorMemory (fun _ : Fin k => H))) :
    orderedLiftCons H r (Operator.tensor X Y) =
      (Register.site (fun _ => H) (r 0)).liftOperator X *
        orderedLift (fun _ => H) ((Fin.succEmb k).trans r) Y :=
  orderedLift_tensor (fun _ => H) r X Y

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
    let F := orderedLiftCons H (r.trans (Fin.succEmb n))
    let G := (Operator.oneTensorHom H _).comp (orderedLift (fun _ => H) r)
    suffices h : F.toAlgHom.toLinearMap = G.toAlgHom.toLinearMap from LinearMap.congr_fun h X
    apply Operator.tensor_ext
    intro A B
    have hhead : (Register.site (fun _ => H) ((r.trans (Fin.succEmb n)) 0)).liftOperator A =
        (Operator.oneTensorHom H _) ((Register.site (fun _ => H) (r 0)).liftOperator A) := rfl
    refine (orderedLiftCons_tensor H (r.trans (Fin.succEmb n)) A B).trans ?_
    exact (congrArg₂ (· * ·) hhead (ih ((Fin.succEmb k).trans r) B)).trans
      ((map_mul (Operator.oneTensorHom H _) _ _).symm.trans
        (congrArg (Operator.tensor 1) (orderedLiftCons_tensor H r A B).symm))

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
    let F := orderedLiftCons H (Function.Embedding.refl (Fin (n + 1)))
    suffices h : F.toAlgHom.toLinearMap = LinearMap.id from LinearMap.congr_fun h X
    apply Operator.tensor_ext
    intro A B
    refine (orderedLiftCons_tensor H (Function.Embedding.refl (Fin (n + 1))) A B).trans ?_
    have ht := (orderedLift_succ H (Function.Embedding.refl (Fin n)) B).trans
      (congrArg (Operator.tensor 1) (ih B))
    exact (congrArg (fun Y : Operator (tensorMemory (fun _ : Fin (n + 1) => H)) =>
      (Register.site (fun _ => H) (0 : Fin (n + 1))).liftOperator A * Y) ht).trans
      ((Operator.tensor_mul_tensor A (1 : Operator H)
        (1 : Operator (tensorMemory (fun _ : Fin n => H))) B).trans
        (congrArg₂ Operator.tensor (mul_one A) (one_mul B)))

/-- Selecting the entire tail is exactly the right tensor-factor embedding. -/
theorem orderedLift_tail (H : Qudit) (n : ℕ)
    (X : Operator (tensorMemory (fun _ : Fin n => H))) :
    orderedLift (fun _ => H) (Fin.succEmb n) X = Operator.tensor (1 : Operator H) X :=
  (orderedLift_succ H (Function.Embedding.refl (Fin n)) X).trans
    (congrArg (Operator.tensor 1) (orderedLift_refl H n X))

end QuantumProgram
