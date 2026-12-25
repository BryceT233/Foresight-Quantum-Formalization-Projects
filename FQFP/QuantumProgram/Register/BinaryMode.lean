/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Register.ComputationalBasis
public import FQFP.QuantumProgram.Register.Spin
public import FQFP.CQM.Qudit.Channel.Superoperator
public import FQFP.CQM.Qudit.Error.UnitaryEvolution

/-!
# Binary encoding of a register of four-level modes with a qubit prefix

Independent formalization of standard binary encoding and the matrix-unit map in
Sawaya et al., *Resource-efficient digital quantum simulation of d-level systems for
photonic, vibrational, and spin-s Hamiltonians*, npj Quantum Inf 6, 49 (2020),
doi:10.1038/s41534-020-0278-0, arXiv:1909.12847, §II.B, equations (4) and (5).
All four words occur, so the encoding is surjective as well as isometric.

Bit order and matrix-unit convention checked against Azulene-Labs/mat2qubit
@ 23eda917f97910145ff17e050c1d6905168f95c1, mat2qubit/integer2bit.py
(`dec2stdbin`) and mat2qubit/dLevelSystemEncodings.py (`dLevelSubsystem.opToPauli`).
Here `digits` uses the project's little-endian convention and `encode_mode` proves
the embedding for arbitrary complex operators, without numerical thresholding.
-/

@[expose] public noncomputable section

open Qudit CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace QuantumProgram.BinaryMode

variable {m n : ℕ}

/-- The low bit comes first in register order. -/
def digits : Fin 4 ≃ (Fin 2 → Fin 2) :=
  (finFunctionFinEquiv (m := 2) (n := 2)).symm

/-- Single-mode isometry to the two-qubit word basis. -/
def localIso : (std 4).state ≃ₗᵢ[ℂ] (qubitMemory 2).state :=
  (ZBasis 4).equiv (registerBasis (ZBasis 2) 2) digits

theorem localIso_basis (a : Fin 4) :
    localIso (ZBasis 4 a) = registerBasis (ZBasis 2) 2 (digits a) :=
  OrthonormalBasis.equiv_apply_basis ..

/-- Transport a four-level operator to the pair of qubits. -/
def localOp : Operator (std 4) ≃⋆ₐ[ℂ] Operator (qubitMemory 2) :=
  Superoperator.relabelEquiv localIso

/-- Bare qubit register followed by the four-level modes. -/
abbrev System (m n : ℕ) := qubitMemory m ⊗ tensorMemory (fun _ : Fin n => std 4)

/-- Occupation words in the physical register. -/
abbrev Word (m n : ℕ) := (Fin m → Fin 2) × (Fin n → Fin 4)

/-- Product basis on the unencoded system. -/
def basis (m n : ℕ) : OrthonormalBasis (Word m n) ℂ (System m n).state :=
  (registerBasis (ZBasis 2) m).tensorProduct (registerBasis (ZBasis 4) n)

/-- Concatenate the original qubits and one adjacent low/high pair per mode. -/
def pack (m n : ℕ) : Word m n ≃ (Fin (m + n * 2) → Fin 2) :=
  let blocks := (Equiv.arrowCongr (Equiv.refl (Fin n)) digits).trans
    ((Equiv.curry (Fin n) (Fin 2) (Fin 2)).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (Fin 2))))
  (Equiv.prodCongr (Equiv.refl _) blocks).trans (Fin.appendEquiv m (n * 2))

/-- The ordered two-wire register of a mode, after the prefix. -/
def wires (m : ℕ) (i : Fin n) : Fin 2 ↪ Fin (m + n * 2) where
  toFun k := Fin.natAdd m (finProdFinEquiv (i, k))
  inj' := by
    intro k l h
    simpa using h

theorem pack_prefix (x : Word m n) (i : Fin m) :
    pack m n x (i.castAdd (n * 2)) = x.1 i := by simp [pack]

theorem pack_mode (x : Word m n) (i : Fin n) (k : Fin 2) :
    pack m n x (wires m i k) = digits (x.2 i) k := by
  simp [pack, wires, Equiv.arrowCongr]

/-- Binary change of basis on the entire tensor product, including entangled states. -/
def iso (m n : ℕ) : (System m n).state ≃ₗᵢ[ℂ] (qubitMemory (m + n * 2)).state :=
  (basis m n).equiv (registerBasis (ZBasis 2) _) (pack m n)

theorem iso_basis (x : Word m n) :
    iso m n (basis m n x) = registerBasis (ZBasis 2) _ (pack m n x) :=
  OrthonormalBasis.equiv_apply_basis ..

/-- Conjugation by the binary encoding preserves products, adjoints and sums. -/
def encode (m n : ℕ) : Operator (System m n) ≃⋆ₐ[ℂ] Operator (qubitMemory (m + n * 2)) :=
  Superoperator.relabelEquiv (iso m n)

theorem encode_apply (A : Operator (System m n)) (v : (System m n).state) :
    encode m n A (iso m n v) = iso m n (A v) := by
  change iso m n (A ((iso m n).symm _)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

private abbrev unitOp {d : ℕ} (a b : Fin d) : Operator (std d) :=
  Operator.outer (ZBasis d a) (ZBasis d b)

private theorem site_unit {d : ℕ} (i : Fin n) (a b : Fin d) (x : Fin n → Fin d) :
    (Register.site (fun _ => std d) i).liftOperator (unitOp a b)
      (registerBasis (ZBasis d) n x) =
    (if b = x i then (1 : ℂ) else 0) •
      registerBasis (ZBasis d) n (Function.update x i a) := by
  rw [Register.liftOperator_site, registerBasis_apply, registerBasis_apply]
  let v := fun j => ZBasis d (x j)
  let w := fun j => ZBasis d (Function.update x i a j)
  change registerSiteOp (fun _ => std d) i (unitOp a b)
    (registerVector (fun _ => std d) v) = _ • registerVector (fun _ => std d) w
  rw [registerSiteOp_registerVector]
  refine Eq.trans ?_ (registerVector_update_smul (fun _ => std d) i w _)
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [unitOp, Operator.outer_apply, OrthonormalBasis.inner_eq_ite, v, w]
  · simp [v, w, h]

private def pairUnit (r : Fin 2 ↪ Fin n) (a b : Fin 4) : Operator (qubitMemory n) :=
  (Spin.site (r 0)).liftOperator (unitOp (digits a 0) (digits b 0)) *
    (Spin.site (r 1)).liftOperator (unitOp (digits a 1) (digits b 1))

private theorem pair_action (r : Fin 2 ↪ Fin n) (a b c : Fin 4) (x : Fin n → Fin 2)
    (h : ∀ k, x (r k) = digits c k) :
    pairUnit r a b (registerBasis (ZBasis 2) n x) =
      (if b = c then (1 : ℂ) else 0) • registerBasis (ZBasis 2) n
        (Function.update (Function.update x (r 1) (digits a 1)) (r 0) (digits a 0)) := by
  have hn := r.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  rw [pairUnit, mul_apply_eq_comp, site_unit, map_smul, site_unit, Function.update_of_ne hn,
    h, h, smul_smul]
  congr 1
  split_ifs with h₁ h₀ he <;> simp_all only [one_mul, mul_zero, zero_mul]
  all_goals
    first
    | subst c; contradiction
    | exact (he (digits.injective (by funext k; fin_cases k <;> assumption))).elim

private theorem pair_local (a b : Fin 4) :
    localOp (unitOp a b) = pairUnit (Function.Embedding.refl _) a b := by
  apply (registerBasis (ZBasis 2) 2).toBasis.ext
  intro x
  obtain ⟨c, rfl⟩ := digits.surjective x
  rw [OrthonormalBasis.coe_toBasis, pair_action _ _ _ c _ (fun _ => rfl)]
  have he : Function.update (Function.update (digits c) 1 (digits a 1)) 0 (digits a 0) =
      digits a := by
    funext k
    fin_cases k <;> simp
  simp only [Function.Embedding.refl_apply, he, ← localIso_basis]
  change localIso (unitOp a b (localIso.symm (localIso _))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, unitOp, Operator.outer_apply,
    OrthonormalBasis.inner_eq_ite, map_smul]

private theorem pair_lift (r : Fin 2 ↪ Fin n) (a b : Fin 4) :
    orderedLift (fun _ => Qubit) r (localOp (unitOp a b)) = pairUnit r a b := by
  rw [pair_local, pairUnit, pairUnit, map_mul]
  exact congrArg₂ (· * ·) (orderedLift_site (fun _ => Qubit) r 0 _)
    (orderedLift_site (fun _ => Qubit) r 1 _)

private theorem update_mode (x : Word m n) (i : Fin n) (a : Fin 4) :
    Function.update (Function.update (pack m n x) (wires m i 1) (digits a 1))
      (wires m i 0) (digits a 0) = pack m n (x.1, Function.update x.2 i a) := by
  funext k
  cases k using Fin.addCases with
  | left k =>
    have hn (l : Fin 2) : k.castAdd (n * 2) ≠ wires m i l := by
      change k.castAdd (n * 2) ≠ Fin.natAdd m (finProdFinEquiv (i, l))
      exact Fin.ne_of_val_ne (Nat.ne_of_lt (k.isLt.trans_le (Nat.le_add_right _ _)))
    rw [Function.update_of_ne (hn 0), Function.update_of_ne (hn 1), pack_prefix, pack_prefix]
  | right k =>
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [show Fin.natAdd m (finProdFinEquiv (j, b)) = wires m j b from rfl]
    have hw (l : Fin 2) : wires m j b = wires m i l ↔ j = i ∧ b = l := by
      simp [wires]
    simp only [Function.update_apply, hw, pack_mode]
    by_cases h : j = i
    · subst j
      fin_cases b <;> simp
    · simp [h]

theorem basis_apply (x : Word m n) :
    basis m n x = registerBasis (ZBasis 2) m x.1 ⊗ₜ[ℂ] registerBasis (ZBasis 4) n x.2 :=
  OrthonormalBasis.tensorProduct_apply' _ _ x

private theorem mode_unit (i : Fin n) (a b : Fin 4) (x : Word m n) :
    (Register.site (fun _ => std 4) i).right.liftOperator (unitOp a b) (basis m n x) =
      (if b = x.2 i then (1 : ℂ) else 0) • basis m n (x.1, Function.update x.2 i a) := by
  rw [basis_apply, basis_apply]
  change registerBasis (ZBasis 2) m x.1 ⊗ₜ[ℂ]
    (Register.site (fun _ => std 4) i).liftOperator (unitOp a b)
      (registerBasis (ZBasis 4) n x.2) = _
  rw [site_unit, TensorProduct.tmul_smul]

/-- Acting on a physical mode is equivalent to acting on its two ordered wires. -/
theorem encode_mode (m : ℕ) (i : Fin n) (A : Operator (std 4)) :
    encode m n ((Register.site (fun _ => std 4) i).right.liftOperator A) =
      orderedLift (fun _ => Qubit) (wires m i) (localOp A) := by
  let r : Register (System m n) (std 4) := (Register.site (fun _ => std 4) i).right
  let f := (encode m n).toLinearEquiv.toLinearMap.comp r.liftOperator.toAlgHom.toLinearMap
  let g := (orderedLift (fun _ => Qubit) (wires m i)).toAlgHom.toLinearMap.comp
    localOp.toLinearEquiv.toLinearMap
  suffices f = g from LinearMap.congr_fun this A
  apply Operator.basis_outer_ext (ZBasis 4)
  intro a b
  change encode m n (r.liftOperator (unitOp a b)) =
    orderedLift (fun _ => Qubit) (wires m i) (localOp (unitOp a b))
  rw [pair_lift]
  apply (registerBasis (ZBasis 2) _).toBasis.ext
  intro y
  obtain ⟨x, rfl⟩ := (pack m n).surjective y
  rw [OrthonormalBasis.coe_toBasis, pair_action _ _ _ (x.2 i) _ (pack_mode x i), update_mode,
    ← iso_basis, encode_apply]
  unfold r
  rw [mode_unit, map_smul, iso_basis]

private theorem prefix_unit (i : Fin m) (a b : Fin 2) (x : Word m n) :
    (Spin.site i).left.liftOperator (unitOp a b) (basis m n x) =
      (if b = x.1 i then (1 : ℂ) else 0) • basis m n (Function.update x.1 i a, x.2) := by
  rw [basis_apply, basis_apply]
  change (Spin.site i).liftOperator (unitOp a b) (registerBasis (ZBasis 2) m x.1) ⊗ₜ[ℂ]
    registerBasis (ZBasis 4) n x.2 = _
  rw [site_unit, ← TensorProduct.smul_tmul']

/-- Encoding leaves the qubit prefix in place, including its non-diagonal transitions. -/
theorem encode_prefix (n : ℕ) (i : Fin m) (A : Operator Qubit) :
    encode m n ((Spin.site i).left.liftOperator A) =
      (Spin.site (i.castAdd (n * 2))).liftOperator A := by
  let r : Register (System m n) Qubit := (Spin.site i).left
  let f := (encode m n).toLinearEquiv.toLinearMap.comp r.liftOperator.toAlgHom.toLinearMap
  let g := (Spin.site (i.castAdd (n * 2))).liftOperator.toAlgHom.toLinearMap
  suffices f = g from LinearMap.congr_fun this A
  apply Operator.basis_outer_ext (ZBasis 2)
  intro a b
  change encode m n (r.liftOperator (unitOp a b)) =
    (Spin.site (i.castAdd (n * 2))).liftOperator (unitOp a b)
  apply (registerBasis (ZBasis 2) _).toBasis.ext
  intro y
  obtain ⟨x, rfl⟩ := (pack m n).surjective y
  have he : Function.update (pack m n x) (i.castAdd (n * 2)) a =
      pack m n (Function.update x.1 i a, x.2) := by
    funext k
    cases k using Fin.addCases with
    | left k => simp [Function.update_apply, pack_prefix]
    | right k =>
      have hn : k.natAdd m ≠ i.castAdd (n * 2) :=
        Fin.ne_of_val_ne (Nat.ne_of_gt (i.isLt.trans_le (Nat.le_add_right _ _)))
      rw [Function.update_of_ne hn]
      simp [pack]
  rw [OrthonormalBasis.coe_toBasis, site_unit, he, pack_prefix, ← iso_basis, encode_apply]
  unfold r
  rw [prefix_unit, map_smul, iso_basis]

/-- Relabeling preserves trace, also for products used in the Born rule. -/
theorem trace_encode (A : Operator (System m n)) :
    (encode m n A).trace = A.trace :=
  LinearMap.trace_conj' A (iso m n).toLinearEquiv

/-- State transport on arbitrary mixed inputs. -/
def state (ρ : Density (System m n)) : Density (qubitMemory (m + n * 2)) where
  op := encode m n ρ.op
  positive := Superoperator.isPositive_relabel (iso m n) ρ.positive
  trace_one := (trace_encode _).trans ρ.trace_one

/-- A physical observable in the binary register. -/
def observable (A : Observable (System m n)) : Observable (qubitMemory (m + n * 2)) :=
  ⟨encode m n A.val, A.prop.map (encode m n)⟩

theorem expectation (A : Observable (System m n)) (ρ : Density (System m n)) :
    (observable A).expectation (state ρ) = A.expectation ρ := by
  change (encode m n A.val * encode m n ρ.op).trace.re = _
  rw [← map_mul, trace_encode]
  rfl

/-- The basis preparation on the encoded wires is exactly the packed occupation word. -/
theorem state_basis (x : Word m n) :
    state (Density.pure (UnitState.ofBasis (basis m n) x)) =
      Density.pure (UnitState.ofBasis (registerBasis (ZBasis 2) _) (pack m n x)) := by
  apply Density.ext
  apply (registerBasis (ZBasis 2) _).toBasis.ext
  intro b
  obtain ⟨y, rfl⟩ := (pack m n).surjective b
  change encode m n (Operator.outer (basis m n x) (basis m n x))
    (registerBasis (ZBasis 2) _ (pack m n y)) =
    Operator.outer (registerBasis (ZBasis 2) _ (pack m n x))
      (registerBasis (ZBasis 2) _ (pack m n x)) _
  simp only [OrthonormalBasis.coe_toBasis, ← iso_basis, encode_apply, Operator.outer_apply,
    LinearIsometryEquiv.inner_map_map, map_smul]

/-- Binary transport intertwines exact dynamics for every time, including negative time. -/
theorem state_evolve (ρ : Density (System m n)) (H : Observable (System m n)) (t : ℝ) :
    state (ρ.evolve (hamiltonianRotation H t)) =
      (state ρ).evolve (hamiltonianRotation (observable H) t) := by
  have hh : encode m n (hamiltonianRotation H t).val =
      (hamiltonianRotation (observable H) t).val := by
    rw [hamiltonianRotation_val, hamiltonianRotation_val]
    let φ := (encode m n).toStarAlgHom
    change φ (NormedSpace.exp _) = _
    rw [StarAlgHom.map_exp, ← Complex.coe_smul, map_smul, hamiltonianGenerator, map_smul]
    rw [Complex.coe_smul]
    rfl
  apply Density.ext
  change encode m n (ρ.evolve _).op = _
  rw [Density.op_evolve, Density.op_evolve, ← LinearMap.star_eq_adjoint, map_mul, map_mul,
    map_star, hh]
  rfl

end QuantumProgram.BinaryMode
