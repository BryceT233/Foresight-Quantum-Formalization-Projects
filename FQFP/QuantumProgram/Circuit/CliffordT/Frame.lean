/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Row
public import FQFP.CQM.Qudit.Error.UnitaryEvolution

/-! # Stabilizers and their paired destabilizers

The frame stores exactly two signed rows per wire. Its invariant relates the
stabilizers to a density operator and tracks enough commutation data to recover
the sign of a deterministic measurement without Gaussian elimination.
-/

@[expose] public section

open Qudit

namespace QuantumProgram.CliffordT.Tableau

open Exact

variable {n : ℕ}

/-- A signed Hermitian Pauli specified by two masks and an overall sign.
Each overlap is one Y factor, with Y = iXZ. Bit zero denotes wire zero. -/
structure Check (n : ℕ) where
  /-- X support. -/
  x : BitVec n
  /-- Z support. -/
  z : BitVec n
  /-- Negate the canonical representative. -/
  negative : Bool := false

/-- Phase contributed by the Y sites when all X factors precede all Z factors. -/
def Check.yPhase (a : Check n) : Fin 4 :=
  ∑ i : Fin n, if a.z[i.val] && a.x[i.val] then 1 else 0

/-- Select the Hermitian representative, negating it for the minus outcome. -/
def Check.row (a : Check n) (b : Bool := false) : Row n :=
  ⟨a.x, a.z, a.yPhase + if a.negative ^^ b then 2 else 0⟩

/-- Both choices of sign are involutions. -/
theorem Check.square (a : Check n) (b : Bool) :
    (a.row b).operator * (a.row b).operator = 1 := by
  have he : (a.row b).mul (a.row b) = ⟨0, 0, 0⟩ := by
    simp only [row, Row.mul, BitVec.xor_self]
    have hc : a.yPhase + a.yPhase = Row.crossing a.z a.x := by
      rw [yPhase, Row.crossing, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by split <;> rfl
    rw [← hc]
    congr 1
    exact (show ∀ (k : Fin 4) (s : Bool),
      let d := k + if s then 2 else 0
      d + d + (k + k) = 0 by decide) _ _
  rw [← Row.operator_mul, he, Row.scalar]
  simp [powI]

/-- Observable used by the physical measurement instrument. -/
noncomputable def Check.observable (a : Check n) : Observable (qubitMemory n) :=
  ⟨(a.row false).operator, Row.selfAdjoint_of_square _ (a.square false)⟩

/-- Paired X and Z images, without the history of the preparation circuit. -/
structure Frame (n : ℕ) where
  /-- Destabilizers. -/
  xs : Vector (Row n) n
  /-- Stabilizers. -/
  zs : Vector (Row n) n

namespace Frame

/-- Initial frame of the all-zero state. -/
def initial (n : ℕ) : Frame n :=
  ⟨Vector.ofFn (fun i => generator i false), Vector.ofFn (fun i => generator i true)⟩

/-- Apply a signed Pauli transformation to all rows. -/
def transform (t : Frame n) (f : Row n → Row n) : Frame n :=
  ⟨t.xs.map f, t.zs.map f⟩

/-- Computational input to the simulator. -/
noncomputable def zeroState (n : ℕ) : Density (qubitMemory n) :=
  Density.pure (UnitState.ofBasis (registerBasis (ZBasis 2) n) 0)

/-- Symplectic pairing, trivial joint commutant among Paulis and state stabilization. -/
structure Represents (t : Frame n) (ρ : Density (qubitMemory n)) : Prop where
  /-- Stabilizer rows square to one. -/
  sq (i : Fin n) : t.zs[i.val].operator * t.zs[i.val].operator = 1
  /-- Stabilizers commute pairwise. -/
  zz (i j : Fin n) : Commute t.zs[i.val].operator t.zs[j.val].operator
  /-- Only paired rows anticommute. -/
  zx (i j : Fin n) : t.zs[i.val].operator * t.xs[j.val].operator =
    if i = j then -(t.xs[j.val].operator * t.zs[i.val].operator)
    else t.xs[j.val].operator * t.zs[i.val].operator
  /-- A row centralizing the frame has only a phase. -/
  total (p : Row n) (hz : ∀ i : Fin n, Commute p.operator t.zs[i.val].operator)
    (hx : ∀ i : Fin n, Commute p.operator t.xs[i.val].operator) :
    p.operator = powI p.phase • 1
  /-- The joint plus eigenspace contains the state. -/
  fixed (i : Fin n) : t.zs[i.val].operator * ρ.op = ρ.op

private theorem cross_bit (i : Fin n) (a : BitVec n) :
    Row.crossing (BitVec.twoPow n i.val) a = if a[i.val] then 2 else 0 := by
  unfold Row.crossing
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [show j.val ≠ i.val from fun e => hj (Fin.ext e)]
  · simp

private theorem cross_comm (a b : BitVec n) : Row.crossing a b = Row.crossing b a := by
  simp [Row.crossing, Bool.and_comm]

private theorem cross_zero (a : BitVec n) : Row.crossing 0 a = 0 := by
  simp [Row.crossing]

/-- Correct initialization, including a register with no wires. -/
theorem represents_initial (n : ℕ) : (initial n).Represents (zeroState n) := by
  constructor <;> simp only [initial, Vector.getElem_ofFn]
  · intro i
    rw [← Row.operator_mul]
    have he : (generator i true).mul (generator i true) = ⟨0, 0, 0⟩ := by
      simp [generator, Row.mul, Row.crossing]
    rw [he, Row.scalar]
    simp [powI]
  · intro i j
    rw [← Row.anti_false_iff]
    simp [Row.anti, generator, Row.crossing]
  · intro i j
    rw [Row.exchange]
    have he : (generator i true).anti (generator j false) = decide (i = j) := by
      simp only [generator, Row.anti, ite_true, Bool.false_eq_true, ite_false, cross_bit,
        cross_zero]
      by_cases h : i = j
      · subst j; simp
      · simp [show i.val ≠ j.val from fun e => h (Fin.ext e), h]
    simp [he]
  · rintro ⟨x, z, k⟩ hz hx
    simp only [← Row.anti_false_iff, generator, Row.anti, ite_true, Bool.false_eq_true,
      ite_false, bne_eq_false_iff_eq, cross_zero, cross_bit] at hz hx
    have ex : x = 0 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have h := hz ⟨i, hi⟩
      rw [cross_comm, cross_zero] at h
      cases he : x[i] <;> simp [he] at *
    have ez : z = 0 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have h := hx ⟨i, hi⟩
      rw [cross_comm, cross_bit] at h
      cases he : z[i] <;> simp [he] at *
    subst x z
    exact Row.scalar k
  · intro i
    rw [zeroState, Density.op_pure, Operator.mul_outer]
    have he : shift (0 : BitVec n) (0 : Word n) = 0 := by funext j; simp [shift, bit]
    simp only [UnitState.ofBasis, basis, generator, ite_true, he]
    simp [powI, parity, sign]

variable {t : Frame n} {ρ : Density (qubitMemory n)}

/-- Any unitary intertwining all signed rows transports the entire invariant. -/
theorem Represents.transform (h : t.Represents ρ) (f : Row n → Row n)
    (U : unitary (Operator (qubitMemory n)))
    (hf : ∀ p : Row n, U.val * p.operator = (f p).operator * U.val) :
    (t.transform f).Represents (ρ.evolve U) := by
  let F := (Unitary.conjStarAlgAut ℂ _ U).toAlgEquiv
  have e (p : Row n) : (f p).operator = F p.operator := by
    change _ = U.val * p.operator * star U.val
    rw [hf, mul_assoc, U.property.2, mul_one]
  have hi : Function.Injective f := by
    intro p q hp
    apply Row.operator_injective
    apply F.injective
    rw [← e, ← e, hp]
  have : Finite (Row n) := Finite.of_injective
    (fun p : Row n => (p.x.toFin, p.z.toFin, p.phase)) (by
      rintro ⟨⟨_⟩, ⟨_⟩, _⟩ ⟨⟨_⟩, ⟨_⟩, _⟩; simp)
  have he : (ρ.evolve U).op = F ρ.op := rfl
  constructor <;> simp only [Frame.transform, Vector.getElem_map, e, he]
  · intro i
    rw [← map_mul, h.sq, map_one]
  · intro i j
    exact (h.zz i j).map F
  · intro i j
    rw [← map_mul, h.zx, apply_ite F, map_neg, map_mul]
  · intro p hz hx
    obtain ⟨q, rfl⟩ := Finite.surjective_of_injective hi p
    have hc : q.operator = powI q.phase • 1 := by
      apply h.total <;> intro i <;> apply F.injective <;>
        rw [map_mul, map_mul, ← e q]
      · exact (hz i).eq
      · exact (hx i).eq
    have eq : f q = q := Row.operator_injective (by rw [e, hc, map_smul, map_one])
    rw [eq]
    exact hc
  · intro i
    rw [← map_mul, h.fixed]

/-- Propagate through a placed primitive of the exact Clifford language. -/
theorem Represents.gate (h : t.Represents ρ) (g : Op n) :
    (t.transform (update · g)).Represents (ρ.evolve (native g).program.unitaryOperator) :=
  h.transform _ _ (fun p => update_mul p g)

end Frame

end QuantumProgram.CliffordT.Tableau
