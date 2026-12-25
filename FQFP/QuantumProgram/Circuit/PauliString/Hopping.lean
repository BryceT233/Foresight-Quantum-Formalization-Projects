/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Register.Fermion
public import FQFP.QuantumProgram.Register.Occupation
public import FQFP.QuantumProgram.Circuit.PauliString.Readout
public import FQFP.QuantumProgram.Circuit.PauliString.Spin

/-!
# Pauli expansions for fermion and hard-core lattice models

Model inputs for the spin identities are the physical definitions and observables in
QL-001, QL-002 and QL-003, problem_spec.json v0.1-large-draft, both tracks.
The charge expansion follows by multiplying two site charges after subtracting the
neutral background from each.

Independent proof of the hopping identity in Cade, Mineh, Montanaro and Stanisic,
*Strategies for solving the Fermi-Hubbard model on near-term quantum computers*,
Phys. Rev. B 102, 235122 (2020), doi:10.1103/PhysRevB.102.235122,
arXiv:1912.06007, §I.A, p. 4, unnumbered hopping display.
Indices are in occupation order, independently of any hardware placement.

Convention checks (no code port):
* quantumlib/OpenFermion @ 3da8ac07e06052b8f946afb816d89e3cf49e2353,
  src/openfermion/transforms/opconversions/jordan_wigner.py,
  `jordan_wigner_one_body` / `_one_body_terms`, off-diagonal real coefficient case
  for `hoppingWord` and `hopping_eq_terms`.
* quantum-atlas-ai/qatlib @ 3ddfa8275bac877ca18a585e7594c6e8b3b4fc6b,
  Qatlib/Concepts/ManyBody/Particles/FermionAlgebra/CarJordanWigner/
  FermionDefs.lean (`sigmaMinus`, `jwPauliWord`) and Fermion.lean (`g1`),
  for the prefix convention in `jordanWigner_eq_word`.
-/

@[expose] public noncomputable section

open Qudit CategoryTheory MonoidalCategory
open QuantumProgram.PauliString

namespace QuantumProgram.Fermion

variable {n : ℕ}

private abbrev zOp := Qubit.pauliZ.asHom.hom
private abbrev down : Operator Qubit := FiniteMode.lowering (d := 1) 1

/-- Prefix parity up to, but excluding, the local Pauli factor. -/
def parityWord (a : Fin 4) (j k : Fin n) : Fin 4 :=
  if k < j then 3 else if k = j then a else 0

/-- Equal endpoint labels and a Z on every strictly intermediate mode, for `i < j`. -/
def hoppingWord (a : Fin 4) (i j k : Fin n) : Fin 4 :=
  if k < i then 0 else if k = i then a else parityWord a j k

private theorem id_site : (siteObservable 0).val = 1 :=
  Matrix.toLin_one _

/-- The tensor-recursive Jordan–Wigner operator for a Pauli factor is a single word. -/
theorem jordanWigner_eq_word (a : Fin 4) (i : Fin n) :
    jordanWigner (siteObservable a).val i = toOperator (parityWord a i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [toOperator_succ]
    cases i using Fin.cases with
    | zero =>
      have ht : Fin.tail (parityWord a (0 : Fin (n + 1))) = 0 := by
        funext k
        simp [Fin.tail, parityWord]
      rw [ht, toOperator_zero]
      rfl
    | succ i =>
      have ht : Fin.tail (parityWord a i.succ) = parityWord a i := by
        funext k
        simp [Fin.tail, parityWord]
      rw [ht, ← ih]
      rfl

private theorem x_site : (siteObservable 1).val = star down + down := by
  apply (ZBasis 2).toBasis.ext
  intro i
  change Qubit.pauliX.asHom (ZBasis 2 i) = _
  fin_cases i <;> simp [Qubit.pauliX_basis, down, FiniteMode.lowering, LinearMap.star_eq_adjoint]

private theorem y_site : (siteObservable 2).val = Complex.I • (star down - down) := by
  apply (ZBasis 2).toBasis.ext
  intro i
  change Qubit.pauliY.asHom (ZBasis 2 i) = _
  rw [Qubit.pauliY, matrixToEnd_apply_basis, Fin.sum_univ_two]
  fin_cases i <;> simp [down, FiniteMode.lowering, LinearMap.star_eq_adjoint]

private theorem tensor_exchange {K : Qudit} (a b : Operator Qubit) (c d : Operator K) :
    Operator.tensor a d + Operator.tensor b c =
      (1 / 2 : ℂ) • Operator.tensor (a + b) (c + d) +
      (1 / 2 : ℂ) • Operator.tensor (Complex.I • (a - b)) (Complex.I • (c - d)) := by
  rw [Operator.tensor_smul_left, Operator.tensor_smul_right, smul_smul, smul_smul,
    mul_assoc, Complex.I_mul_I]
  simp only [← Operator.tensorBilinear_apply, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply]
  module

private theorem prefix_xy (j : Fin n) :
    toOperator (parityWord 1 j) = creation j + annihilation j ∧
    toOperator (parityWord 2 j) = Complex.I • (creation j - annihilation j) := by
  simp only [← jordanWigner_eq_word, x_site, y_site, creation, annihilation, star_jordanWigner]
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [jordanWigner_zero, ← Operator.tensorOneHom_apply, map_add, map_smul, map_sub,
        down]
      exact ⟨rfl, rfl⟩
    | succ j =>
      obtain ⟨hx, hy⟩ := ih j
      simp only [jordanWigner_succ, hx, hy, ← Operator.tensorBilinear_apply, map_add, map_smul,
        map_sub]
      exact ⟨rfl, rfl⟩

private theorem first (j : Fin n) :
    (hopping 0 j.succ).val =
      Operator.tensor (star down) (annihilation j) + Operator.tensor down (creation j) := by
  have hz : zOp * down = down := by
    apply (ZBasis 2).toBasis.ext
    intro k
    fin_cases k <;> simp [mul_apply_eq_comp, down, FiniteMode.lowering, zOp, Qubit.pauliZ_basis]
  have hs : star down * zOp = star down := by
    simpa only [star_mul, (isSelfAdjoint_hom Qubit.isSelfAdjoint_pauliZ).star_eq, zOp]
      using congrArg star hz
  simp only [hopping_val, creation, annihilation, star_jordanWigner]
  change Operator.tensor (star down) (1 : Operator (qubitMemory n)) *
      Operator.tensor zOp (annihilation j) +
    Operator.tensor zOp (jordanWigner (star down) j) *
      Operator.tensor down (1 : Operator (qubitMemory n)) = _
  rw [Operator.tensor_mul_tensor, Operator.tensor_mul_tensor, one_mul, mul_one, hs, hz]
  rfl

private theorem hopping_succ (i j : Fin n) :
    (hopping i.succ j.succ).val =
      Operator.oneTensorHom Qubit (qubitMemory n) (hopping i j).val := by
  have hz : zOp * zOp = 1 := by
    simpa only [map_mul, map_one] using!
      congrArg (endAlgEquiv Qubit) Qubit.pauliZ_mul_self
  simp only [hopping_val, creation, annihilation, star_jordanWigner]
  change Operator.tensor zOp (jordanWigner (star down) i) * Operator.tensor zOp (annihilation j) +
    Operator.tensor zOp (jordanWigner (star down) j) * Operator.tensor zOp (annihilation i) = _
  rw [Operator.tensor_mul_tensor, Operator.tensor_mul_tensor, hz, map_add]
  rfl

/-- Symmetric unit hopping in the Pauli representation used by the circuit compiler. -/
theorem hopping_eq_terms {i j : Fin n} (h : i < j) :
    hopping i j = term (hoppingWord 1 i j) (1 / 2) + term (hoppingWord 2 i j) (1 / 2) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    apply Subtype.ext
    change (hopping i j).val = ((1 / 2 : ℝ) : ℂ) • toOperator (hoppingWord 1 i j) +
      ((1 / 2 : ℝ) : ℂ) • toOperator (hoppingWord 2 i j)
    rw [toOperator_succ, toOperator_succ (hoppingWord 2 i j)]
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ h).elim
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        have ht (a : Fin 4) : Fin.tail (hoppingWord a 0 j.succ) = parityWord a j := by
          funext k
          simp [Fin.tail, hoppingWord, parityWord]
        rw [first, ht, ht, (prefix_xy j).1, (prefix_xy j).2]
        push_cast
        exact (tensor_exchange (star down) down (creation j) (annihilation j)).trans
          (by rw [← x_site, ← y_site]; rfl)
      | succ i =>
        have ht (a : Fin 4) :
            Fin.tail (hoppingWord a i.succ j.succ) = hoppingWord a i j := by
          funext k
          simp [Fin.tail, hoppingWord, parityWord]
        have head (a : Fin 4) : (siteObservable (hoppingWord a i.succ j.succ 0)).val = 1 :=
          id_site
        rw [ht, ht, head, head, hopping_succ, ih (Fin.succ_lt_succ_iff.mp h)]
        change Operator.oneTensorHom Qubit (qubitMemory n)
          (((1 / 2 : ℝ) : ℂ) • toOperator (hoppingWord 1 i j) +
            ((1 / 2 : ℝ) : ℂ) • toOperator (hoppingWord 2 i j)) = _
        rw [map_add, map_smul, map_smul]
        rfl

/-- Hard-core hopping of two distinct spins. Unlike fermions the sites commute directly.
This is the two-site exchange in QL-002, `problem.hamiltonian.physical_definition`,
with the single-site matrix units of Sawaya et al., arXiv:1909.12847, §II.B. -/
theorem _root_.QuantumProgram.Spin.hopping_eq_terms {i j : Fin n} (h : i ≠ j) :
    Observable.hopping ((Spin.site i).liftOperator (FiniteMode.lowering (d := 1) 1))
      ((Spin.site j).liftOperator (FiniteMode.lowering (d := 1) 1)) =
      term (onSites 1 {i, j}) (1 / 2) + term (onSites 2 {i, j}) (1 / 2) := by
  let L := (Spin.site i).liftOperator
  let R := (Spin.site j).liftOperator
  have he (a : Fin 4) :
      toOperator (onSites a {i, j}) = L (siteObservable a).val * R (siteObservable a).val := by
    change toOperator (onSites a (insert i (insert j ∅))) = _
    rw [toOperator_onSites_insert a (by simp [h]), toOperator_onSites_insert a (by simp),
      toOperator_onSites_empty, mul_one]
    rfl
  have hc : L down * R (star down) = R (star down) * L down :=
    (Register.disjoint_site (fun _ => Qubit) h).commute_liftOperator down (star down)
  apply Subtype.ext
  change (Observable.hopping (L down) (R down)).val =
    ((1 / 2 : ℝ) : ℂ) • toOperator (onSites 1 {i, j}) +
      ((1 / 2 : ℝ) : ℂ) • toOperator (onSites 2 {i, j})
  rw [Observable.hopping_val, ← map_star, ← map_star, ← hc, he, he, x_site, y_site,
    map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, mul_assoc,
    Complex.I_mul_I]
  simp only [map_add, map_sub, add_mul, mul_add, sub_mul, mul_sub]
  push_cast
  module

end QuantumProgram.Fermion

namespace QuantumProgram.Spin

variable {n : ℕ}

private theorem single_z (i : Fin n) : toOperator (onSites 3 {i}) = (z i).val := by
  change toOperator (onSites 3 (insert i ∅)) = _
  rw [toOperator_z_insert (by simp), toOperator_onSites_empty, mul_one]

private theorem pair_z {i j : Fin n} (h : i ≠ j) :
    toOperator (onSites 3 {i, j}) = (z i).val * (z j).val := by
  rw [toOperator_z_insert (by simp [h]), single_z]

/-- On-site interaction in QL-001 and QL-003, including the scalar energy shift. -/
theorem occupationPair_eq_terms {i j : Fin n} (h : i ≠ j) :
    occupationPair i j =
      term 0 (1 / 4) + term (onSites 3 {i}) (-1 / 4) +
        term (onSites 3 {j}) (-1 / 4) + term (onSites 3 {i, j}) (1 / 4) := by
  apply Subtype.ext
  simp only [occupationPair_val, occupation_val, term, toOperator_zero,
    single_z, pair_z h, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one]
  push_cast
  module

/-- Deviation from one electron on a site with two spin orbitals. -/
def chargeDeviation (i j : Fin n) (b : Fin n → Fin 2) : ℝ :=
  (b i).val + (b j).val - 1

/-- The neutralizing background removes the identity term for the charge deviation. -/
theorem diagonal_chargeDeviation (i j : Fin n) :
    (diagonal (chargeDeviation i j)).val = (-1 / 2 : ℂ) • ((z i).val + (z j).val) := by
  have he : (occupation i).val + (occupation j).val - 1 =
      (diagonal (chargeDeviation i j)).val := by
    apply eq_diagonal_of_apply
    intro b
    rw [occupation_eq_diagonal, occupation_eq_diagonal, LinearMap.sub_apply,
      LinearMap.add_apply, diagonal_apply, diagonal_apply, one_apply_eq_self]
    simp only [chargeDeviation, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
    module
  rw [← he, occupation_val, occupation_val]
  module

/-- Four ZZ terms for one intersite product in QL-001, with the input factor V left outside. -/
theorem chargeProduct_eq_terms {i j k l : Fin n} (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) :
    diagonal (chargeDeviation i j * chargeDeviation k l) =
      term (onSites 3 {i, k}) (1 / 4) + term (onSites 3 {i, l}) (1 / 4) +
        term (onSites 3 {j, k}) (1 / 4) + term (onSites 3 {j, l}) (1 / 4) := by
  apply Subtype.ext
  simp only [← diagonal_mul, diagonal_chargeDeviation, term, pair_z hik,
    pair_z hil, pair_z hjk, pair_z hjl, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
  push_cast
  module

end QuantumProgram.Spin
