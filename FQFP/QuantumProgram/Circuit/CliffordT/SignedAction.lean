/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/PauliStringCliffordCircuit.lean: CliffordCircuit.conj_pauliString
motivates the action law. We prove it on FQFP's bit-vector rows and native gates
in execution order, with powers of i for the X-before-Z convention.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Tableau
public import FQFP.QuantumProgram.Circuit.PauliString.Equivalence

/-! # Faithful signed Pauli propagation through the Clifford compiler -/

@[expose] public section

open Qudit Qudit.PauliString

namespace QuantumProgram.CliffordT.Tableau

open Exact

variable {n : ℕ}

noncomputable section

/-- Interpret a support bit in the alphabet of a computational word. -/
def bit (b : Bool) : Fin 2 := if b then 1 else 0
/-- Sign contributed by one diagonal factor. -/
def sign (a : Bool) (b : Fin 2) : ℂ := if a && b != 0 then -1 else 1
/-- Diagonal part of the row action. -/
def parity (z : BitVec n) (x : Word n) : ℂ := ∏ i, sign z[i.val] (x i)
/-- Permutation part of the row action. -/
def shift (m : BitVec n) (x : Word n) : Word n := fun i => x i + bit m[i.val]
/-- Global phase of the ordered Pauli word. -/
def powI (a : Fin 4) := Complex.I ^ a.val

/-- Linear extension of the action of i^phase X^x Z^z on computational words. -/
def Row.operator (p : Row n) : Operator (qubitMemory n) :=
  (registerBasis (ZBasis 2) n).toBasis.constr ℂ fun x =>
    (powI p.phase * parity p.z x) • (registerBasis (ZBasis 2) n).toBasis (shift p.x x)

/-- Full basis action including the X-before-Z phase convention. -/
theorem basis (p : Row n) (x : Word n) :
    p.operator (registerBasis (ZBasis 2) n x) =
      (powI p.phase * parity p.z x) • registerBasis (ZBasis 2) n (shift p.x x) :=
  by
    change p.operator ((registerBasis (ZBasis 2) n).toBasis x) = _
    rw [Row.operator, Module.Basis.constr_basis]
    rfl

private theorem parity_zero (z : BitVec n) : parity z 0 = 1 := by simp [parity, sign]

private theorem parity_add (z : BitVec n) (x : Word n) (i : Fin n) (b : Fin 2) :
    parity z (Function.update x i (x i + b)) = sign z[i.val] b * parity z x := by
  have add (a : Bool) (c d : Fin 2) : sign a (c + d) = sign a d * sign a c := by
    cases a <;> fin_cases c <;> fin_cases d <;> simp [sign]
  unfold parity
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j : Fin n => sign z[j.val] (x j)) (Finset.mem_univ i),
    Function.update_self, add, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Adding phase exponents multiplies the corresponding fourth roots of unity. -/
theorem powI_add (a b : Fin 4) : powI (a + b) = powI a * powI b := by
  fin_cases a <;> fin_cases b <;> norm_num [powI, Complex.ext_iff, Fin.add_def, pow_succ]

private theorem powI_ne_zero (a : Fin 4) : powI a ≠ 0 :=
  pow_ne_zero _ Complex.I_ne_zero

/-- The basis permutation, diagonal signs and scalar phase can all be read back. -/
theorem Row.operator_injective : Function.Injective (Row.operator (n := n)) := by
  rintro ⟨x, z, p⟩ ⟨y, w, q⟩ h
  have coord (a b : Word n) :
      (powI p * parity z a) * (if shift x a = b then 1 else 0) =
      (powI q * parity w a) * (if shift y a = b then 1 else 0) := by
    have e := congrArg (fun T : Operator (qubitMemory n) =>
      (registerBasis (ZBasis 2) n).toBasis.coord b (T ((registerBasis (ZBasis 2) n).toBasis a))) h
    simp only [OrthonormalBasis.coe_toBasis, basis, map_smul, smul_eq_mul] at e
    simpa only [← OrthonormalBasis.coe_toBasis,
      Module.Basis.coord_apply, Module.Basis.repr_self_apply] using e
  have e := coord 0 (shift x 0)
  simp only [parity_zero, mul_one, ite_true] at e
  have he : shift y 0 = shift x 0 := by
    by_contra hn
    simp [hn, powI_ne_zero] at e
  rw [ite_eq_left he, mul_one] at e
  have hp : Function.Injective powI := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [powI, Complex.ext_iff, pow_succ]
  obtain rfl := hp e
  have hx : y = x := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hi' := congrFun he ⟨i, hi⟩
    simp only [shift, Pi.zero_apply, zero_add] at hi'
    exact (show Function.Injective bit by decide) hi'
  subst y
  have hz : z = w := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    let j : Fin n := ⟨i, hi⟩
    let a : Word n := Function.update 0 j ((0 : Word n) j + 1)
    have t := coord a (shift x a)
    simp only [a, ite_true, mul_one, parity_add, parity_zero, mul_right_inj' (powI_ne_zero p)] at t
    have inj : Function.Injective (fun b => sign b 1) := by
      intro c d
      cases c <;> cases d <;> norm_num [sign]
    exact inj t
  subst w
  rfl

private def toggle (m : BitVec n) (i : Fin n) (a : Bool) :=
  if a then m ^^^ BitVec.twoPow n i.val else m

private theorem toggle_get (m : BitVec n) (i j : Fin n) (a : Bool) :
    (toggle m i a)[j.val] = (m[j.val] ^^ (a && decide (j = i))) := by
  cases a <;> simp [toggle, Fin.ext_iff]

private theorem parity_toggle (m : BitVec n) (i : Fin n) (a : Bool) (x : Word n) :
    parity (toggle m i a) x = sign a (x i) * parity m x := by
  have mul (b c : Bool) (d : Fin 2) : sign (b ^^ c) d = sign c d * sign b d := by
    cases b <;> cases c <;> fin_cases d <;> simp [sign]
  unfold parity
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j : Fin n => sign m[j.val] (x j)) (Finset.mem_univ i),
    toggle_get, decide_eq_true rfl, Bool.and_true, mul, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by simp [toggle_get, (Finset.mem_erase.mp hj).1]

private theorem shift_add (m : BitVec n) (x : Word n) (i : Fin n) (b : Fin 2) :
    shift m (Function.update x i (x i + b)) =
      Function.update (shift m x) i (shift m x i + b) := by
  funext j
  by_cases h : j = i <;> simp [shift, h, add_right_comm]

private theorem shift_toggle (m : BitVec n) (x : Word n) (i : Fin n) (a : Bool) :
    shift (toggle m i a) x = Function.update (shift m x) i (shift m x i + bit a) := by
  have add : ∀ b c, bit (b ^^ c) = bit b + bit c := by decide
  funext j
  by_cases h : j = i <;> simp [shift, h, toggle_get, add, add_assoc]

private theorem cx_update (p : Row n) (r : Fin 2 ↪ Fin n) :
    (native (.cx r)).program.toOperator * p.operator =
      (update p (.cx r)).operator * (native (.cx r)).program.toOperator := by
  let i := r 0
  let j := r 1
  have ne : i ≠ j := r.injective.ne (by decide)
  apply (registerBasis (ZBasis 2) n).toBasis.ext
  intro x
  let y := Function.update x j (x j + x i)
  let a := p.x[i.val]
  let b := p.z[j.val]
  have hs : shift (toggle p.x j a) y =
      Function.update (shift p.x x) j (shift p.x x i + shift p.x x j) := by
    unfold y
    rw [shift_toggle, shift_add, Function.update_self,
      Function.update_idem]
    simp only [shift, a]
    ac_rfl
  have hp : parity (toggle p.z i b) y = parity p.z x := by
    have sq (c : Bool) (d : Fin 2) : sign c d * sign c d = 1 := by
      cases c <;> fin_cases d <;> simp [sign]
    unfold y
    rw [parity_toggle, Function.update_of_ne ne, parity_add, ← mul_assoc, sq, one_mul]
  simp only [OrthonormalBasis.coe_toBasis, native, mul_apply_eq_comp, basis, map_smul, cnot_basis]
  rw [add_comm (x (r 0))]
  exact congrArg₂ (· • ·) (congrArg (powI p.phase * ·) hp.symm)
    (congrArg (registerBasis (ZBasis 2) n) hs.symm)

private theorem h_update (p : Row n) (w : Fin 1 ↪ Fin n) :
    (native (.h w)).program.toOperator * p.operator =
      (update p (.h w)).operator * (native (.h w)).program.toOperator := by
  let i := w 0
  let a := p.x[i.val]
  let b := p.z[i.val]
  let q : Row n := ⟨toggle p.x i (a != b), toggle p.z i (a != b),
    p.phase + if a && b then 2 else 0⟩
  have eq : update p (.h w) = q := by
    simp only [update, q, toggle, a, b, i]
    split <;> simp
  apply (registerBasis (ZBasis 2) n).toBasis.ext
  intro x
  rw [eq]
  simp only [OrthonormalBasis.coe_toBasis, native, mul_apply_eq_comp, basis, map_smul,
    h_basis, map_add, Exact.flip, q, a, b, i, shift_add, parity_add, parity_toggle, toggle_get,
    shift_toggle, Function.update_self, Function.update_idem, powI_add]
  generalize hs : shift p.x x = y
  have hy : y i = x i + bit a := by rw [← hs]; rfl
  change y (w 0) = x (w 0) + bit p.x[(w 0).val] at hy
  simp only [hy, decide_true, Bool.and_true]
  have hd : x (w 0) = 0 ∨ x (w 0) = 1 := by lia
  rcases Bool.eq_false_or_eq_true p.x[(w 0).val] with hu | hu <;>
    rcases Bool.eq_false_or_eq_true p.z[(w 0).val] with hv | hv <;>
    rcases hd with hd | hd <;>
    simp [hu, hv, hd, bit, sign, powI, show (1 : Fin 2) + 1 = 0 by decide,
      smul_add, smul_smul, mul_comm, mul_left_comm, add_comm] at hy ⊢ <;>
    simp [← hy]

/-- Every primitive update intertwines the actual placed gate and the row operator. -/
theorem update_mul (p : Row n) (g : Op n) :
    (native g).program.toOperator * p.operator =
      (update p g).operator * (native g).program.toOperator := by
  cases g with
  | cx r => exact cx_update p r
  | h w => exact h_update p w
  | x w =>
    apply (registerBasis (ZBasis 2) n).toBasis.ext
    intro x
    simp only [OrthonormalBasis.coe_toBasis, native, mul_apply_eq_comp, basis, map_smul,
      CliffordT.x_basis, update, parity_add, shift_add, powI_add]
    cases p.z[(w 0).val] <;> simp [powI, sign]
  | s w =>
    have eq : update p (.s w) =
        ⟨p.x, toggle p.z (w 0) p.x[(w 0).val],
          p.phase + if p.x[(w 0).val] then 1 else 0⟩ := by
      cases h : p.x[(w 0).val] <;> simp [update, toggle, h]
    rw [eq]
    apply (registerBasis (ZBasis 2) n).toBasis.ext
    intro x
    simp only [OrthonormalBasis.coe_toBasis, native, mul_apply_eq_comp, basis, map_smul,
      s_basis, parity_toggle, powI_add, smul_smul]
    congr 1
    unfold shift
    generalize x (w 0) = d
    cases p.x[(w 0).val] <;> fin_cases d <;>
      simp [sign, bit, Fin.add_def, powI] <;> ring_nf
    simp

/-- Lowered gates act in execution order, for every input row. -/
theorem propagate {gs : List (Instruction n)} {ops : List (Op n)}
    (h : StraightLine.translate? lower gs = some ops) (p : Row n) :
    denote gs * p.operator = (ops.foldl update p).operator * denote gs := by
  rw [← translate_sound h]
  clear h
  induction ops generalizing p with
  | nil => simp [denote_nil]
  | cons g ops ih =>
    rw [List.map_cons, denote_cons, mul_assoc, update_mul, ← mul_assoc, ih, mul_assoc,
      List.foldl_cons]

/-- Channel form of propagation, including all signs and phases of the row. -/
theorem conjugate {gs : List (Instruction n)} {ops : List (Op n)}
    (h : StraightLine.translate? lower gs = some ops) (p : Row n) :
    (program gs).toChannel.toSuperoperator p.operator = (ops.foldl update p).operator := by
  change denote gs * p.operator * (denote gs).adjoint = _
  rw [propagate h, mul_assoc, show denote gs * (denote gs).adjoint = 1 from
    (program gs).unitaryOperator.property.2, mul_one]

end

end QuantumProgram.CliffordT.Tableau
