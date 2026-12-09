/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Suzuki.Parameter
public import Mathlib.GroupTheory.NoncommPiCoprod
public import FQFP.QuantumProgram.Circuit.Parametric.Euler
public import FQFP.QuantumProgram.Circuit.Parametric.Optimize
public import FQFP.QuantumProgram.Circuit.StraightLine.Depth
public import FQFP.QuantumProgram.Examples.MixedFieldIsing.SharedParity

/-!
# Fusing bond rotations across the five stages of a fourth-order Ising step

The last section of `Trotter_circuit_decompose.ipynb` uses `SuzukiTrotter(order=4)` for a
four-site ring with XX coupling 1, Z field 0.9 and X field 0.8. Each symmetric stage starts
and ends with all four XX bonds, in opposite orders. In the common X basis each bond rotates
a two-bit parity. The eigenphase of a whole layer depends only on the sum of those parities'
signed weights. At each of the four stage boundaries we can therefore add the two layer angles
and compute each parity just once. The middle stage has negative duration. In the emitted
layers, opposite bonds run in parallel on the two disjoint matchings of the ring.

Both circuits below use H, CNOT and Z rotations. A zero-wire scalar stores the exact global
phase of each rotation. The reference expands the notebook's symmetric stages term by term;
the optimized circuit changes basis only at the two ends of the step. Euler decomposition
moves the outer single-site phases of each field into the adjacent parity layers. Each site
is a control exactly once per restored layer. The emitted circuit carries the two parities of a
matching across each of the first four fields, saving eight CNOTs and restoring the wire order.
-/

@[expose] public noncomputable section

namespace QuantumProgram.Examples.MixedFieldIsing

open Parametric Qudit

/-- RZ(a) = exp(-ia/2) P(a), including the scalar phase. -/
def zRotation (a : ℝ) (i : Fin 4) : List (Instruction 4) :=
  rotationZ (wire i) a

/-- The ordered CNOT operands for the four bonds, including the periodic bond. -/
def ringBonds : List (Fin 2 ↪ Fin 4) :=
  [cnotWires 0 1 (by decide), cnotWires 1 2 (by decide),
   cnotWires 2 3 (by decide), cnotWires 0 3 (by decide)]

/-- Compute the parity on the target, rotate it, and restore the original bits. -/
def parityRotation (a : ℝ) (r : Fin 2 ↪ Fin 4) : List (Instruction 4) :=
  [.cnot r] ++ zRotation a (r 1) ++ [.cnot r]

/-- Termwise RXX expansion on the two endpoints of one bond. -/
def xxRotation (a : ℝ) (r : Fin 2 ↪ Fin 4) : List (Instruction 4) :=
  [.h (wire (r 0)), .h (wire (r 1))] ++ parityRotation a r ++
    [.h (wire (r 1)), .h (wire (r 0))]

/-- Simultaneous change between the Z and X eigenbases on the ring. -/
def basisChange : List (Instruction 4) := (List.finRange 4).map fun i => .h (wire i)

/-- Rotate every selected XX bond in a common X basis. -/
def bondLayer (rs : List (Fin 2 ↪ Fin 4)) (a : ℝ) : List (Instruction 4) :=
  basisChange ++ rs.flatMap (parityRotation a) ++ basisChange.reverse

private abbrev word (x : Fin 4 → Fin 2) := registerBasis (ZBasis 2) 4 x

private def cis (s : ℝ) : ℂ := Complex.exp ((s : ℂ) * Complex.I)

private theorem cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  simp [cis, add_mul, Complex.exp_add]

private def weight (b : Fin 2) : ℝ := if b = 0 then -(1/2) else 1/2

private theorem zRotation_word (a : ℝ) (i : Fin 4) (x : Fin 4 → Fin 2) :
    denote (zRotation a i) (word x) = cis (a * weight (x i)) • word x := by
  have hp := multiControlledPhase_apply_registerBasis ([] : List (Fin 4)) i (by simp) a x
  change denote [.phase a (wire i)] (word x) = _ at hp
  simp only [denote, StraightLine.denote_singleton] at hp
  simp only [zRotation, rotationZ, denote, StraightLine.denote_pair, mul_apply_eq_comp,
    toOperator_globalPhase, LinearMap.smul_apply, one_apply_eq_self, map_smul, hp, smul_smul]
  generalize x i = b
  fin_cases b <;> simp [cis, weight, ← Complex.exp_add] <;> congr 2
  ring

private theorem parityRotation_word (a : ℝ) (r : Fin 2 ↪ Fin 4) (x : Fin 4 → Fin 2) :
    denote (parityRotation a r) (word x) = cis (a * weight (x (r 0) + x (r 1))) • word x := by
  let y := Function.update x (r 1) (x (r 0) + x (r 1))
  have undo : Function.update y (r 1) (y (r 0) + y (r 1)) = x := by
    have twice (u v : Fin 2) : u + (u + v) = v := by fin_cases u <;> fin_cases v <;> rfl
    simp [y, twice]
  simp only [parityRotation, StraightLine.denote_append, StraightLine.denote_singleton,
    mul_apply_eq_comp, cnot_apply_registerBasis]
  change (Instruction.cnot r).program.toOperator (denote (zRotation a (r 1)) (word y)) = _
  rw [zRotation_word, map_smul, cnot_apply_registerBasis, undo]
  simp [y]

private def bondWeight (rs : List (Fin 2 ↪ Fin 4)) (x : Fin 4 → Fin 2) : ℝ :=
  (rs.map fun r => weight (x (r 0) + x (r 1))).sum

private theorem parityLayer_word (rs : List (Fin 2 ↪ Fin 4)) (a : ℝ) (x : Fin 4 → Fin 2) :
    denote (rs.flatMap (parityRotation a)) (word x) = cis (a * bondWeight rs x) • word x := by
  induction rs with
  | nil => simp [bondWeight, cis, StraightLine.denote_nil]
  | cons r rs ih =>
    simp only [List.flatMap_cons, StraightLine.denote_append, mul_apply_eq_comp,
      parityRotation_word, map_smul, ih, smul_smul, bondWeight, List.map_cons, List.sum_cons,
      mul_add, cis_add]

private theorem undo_basisChange : denote basisChange * denote basisChange.reverse = 1 := by
  have cancel (r : Fin 1 ↪ Fin 4) (v : Operator (qubitMemory 4)) :
      (Instruction.h r).program.toOperator * ((Instruction.h r).program.toOperator * v) = v := by
    rw [← mul_assoc, hadamard_mul_self, one_mul]
  simp [basisChange, List.finRange_succ, StraightLine.denote_cons,
    StraightLine.denote_nil, mul_assoc, cancel, hadamard_mul_self]

private theorem single_bond (a : ℝ) (r : Fin 2 ↪ Fin 4) (hr : r ∈ ringBonds) :
    denote (bondLayer [r] a) = denote (xxRotation a r) := by
  let cancelH : (Instruction.hadamardFamily (n := 4)).ExactProduct Instruction.program :=
    fun _ _ w => .cancel (hadamard_mul_self w)
  refine (StraightLine.denote_rewritePairs [Instruction.hadamardFamily.pairRule cancelH]
    (canPass := fun g h => decide (g.Disjoint h))
    (fun _ _ h => (of_decide_eq_true h).commute) (bondLayer [r] a)).symm.trans ?_
  apply congrArg (StraightLine.denote Instruction.program)
  simp only [ringBonds, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> cbv

/-- A nonempty sequence of individual ring-bond gates can share one change of basis. -/
theorem denote_termwise (rs : List (Fin 2 ↪ Fin 4)) (a : ℝ)
    (hne : rs ≠ []) (hs : ∀ r ∈ rs, r ∈ ringBonds) :
    denote (rs.flatMap (xxRotation a)) = denote (bondLayer rs a) := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    have hr := single_bond a r (hs r List.mem_cons_self)
    by_cases empty : rs = []
    · subst rs
      simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using hr.symm
    simp only [List.flatMap_cons, StraightLine.denote_append]
    change denote (rs.flatMap (xxRotation a)) * denote (xxRotation a r) = _
    rw [ih empty (fun s h => hs s (List.mem_cons_of_mem _ h)), ← hr]
    simp only [bondLayer, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      StraightLine.denote_append, mul_assoc]
    simp only [show ∀ u : Operator (qubitMemory 4),
      denote basisChange * (denote basisChange.reverse * u) = u by
        intro u; rw [← mul_assoc, undo_basisChange, one_mul]]

/-- In the common X basis the bonds can be permuted even when they share a site. -/
theorem denote_bondLayer_perm {rs ss : List (Fin 2 ↪ Fin 4)} (h : rs.Perm ss) (a : ℝ) :
    denote (bondLayer rs a) = denote (bondLayer ss a) := by
  have hp : denote (rs.flatMap (parityRotation a)) = denote (ss.flatMap (parityRotation a)) := by
    apply (registerBasis (ZBasis 2) 4).toBasis.ext
    intro x
    simp only [OrthonormalBasis.coe_toBasis, parityLayer_word, bondWeight, (h.map _).sum_eq]
  simp only [bondLayer, StraightLine.denote_append, hp]

/-- Fuse a reversed XX layer with a forward layer, even for overlapping bonds and signed angles. -/
theorem bondLayer_fusion (rs : List (Fin 2 ↪ Fin 4)) (a b : ℝ) :
    denote (bondLayer rs b) * denote (bondLayer rs.reverse a) = denote (bondLayer rs (a + b)) := by
  have diagonal : denote (rs.flatMap (parityRotation b)) *
      denote (rs.reverse.flatMap (parityRotation a)) =
      denote (rs.flatMap (parityRotation (a + b))) := by
    apply (registerBasis (ZBasis 2) 4).toBasis.ext
    intro x
    simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, parityLayer_word,
      map_smul, smul_smul, add_mul, cis_add, bondWeight, List.map_reverse, List.sum_reverse]
  simp only [bondLayer, StraightLine.denote_append]
  calc
    _ = denote basisChange.reverse * (denote (rs.flatMap (parityRotation b)) *
        (denote basisChange * denote basisChange.reverse) *
        denote (rs.reverse.flatMap (parityRotation a))) * denote basisChange := by
      simp only [mul_assoc]
    _ = _ := by rw [undo_basisChange, mul_one, diagonal]; simp only [mul_assoc]

/-- Central field sequence from the termwise second-order formula. The innermost X term
on site 3 has full duration and the remaining terms occur twice at half duration. -/
def fields (s : ℝ) : List (Instruction 4) :=
  let xs : List (Fin 4) := [0, 1, 2]
  let halfX := fun i => rotationX (wire i) (0.8 * s)
  (List.finRange 4).flatMap (zRotation (0.9 * s)) ++ xs.flatMap halfX ++
    rotationX (wire 3) (2 * 0.8 * s) ++ xs.reverse.flatMap halfX ++
    (List.finRange 4).reverse.flatMap (zRotation (0.9 * s))

/-- The notebook's symmetric second-order stage at signed duration `s`. -/
def stage (s : ℝ) : List (Instruction 4) :=
  ringBonds.flatMap (xxRotation s) ++ fields s ++ ringBonds.reverse.flatMap (xxRotation s)

/-- One fourth-order step as five stages of durations a, a, b, a, a. -/
def fourthOrderStep (dt : ℝ) : List (Instruction 4) :=
  let a := FQFP.BCH.suzukiP * dt
  let b := (1 - 4 * FQFP.BCH.suzukiP) * dt
  stage a ++ stage a ++ stage b ++ stage a ++ stage a

private theorem denote_append {n : ℕ} (xs ys : List (Instruction n)) :
    denote (xs ++ ys) = denote ys * denote xs := StraightLine.denote_append _ _ _

private abbrev single := Function.Embedding.refl (Fin 1)
private abbrev sites := List.finRange 4

/-- Apply the same one-qubit circuit at each site in the indicated order. -/
def onSites (is : List (Fin 4)) (gs : List (Instruction 1)) : List (Instruction 4) :=
  is.flatMap fun i => gs.map (Instruction.reindex (wire i))

private abbrev siteLift (i : Fin 4) :=
  (orderedLift (fun _ => Qubit) (wire i)).toMonoidHom

private def parallelOp : (Fin 4 → Operator (qubitMemory 1)) →* Operator (qubitMemory 4) :=
  MonoidHom.noncommPiCoprod siteLift fun i j hij A B =>
    commute_orderedLift (fun _ => Qubit) (wire i) (wire j) (fun _ _ => hij) A B

private theorem denote_onSites (is : List (Fin 4)) (gs : List (Instruction 1)) :
    denote (onSites is gs) = parallelOp (fun i => denote gs ^ is.count i) := by
  induction is with
  | nil =>
    simp only [onSites, List.flatMap_nil, StraightLine.denote_nil, List.count_nil, pow_zero]
    exact (map_one parallelOp).symm
  | cons i is ih =>
    have placed := StraightLine.denote_map _ _ (Instruction.reindex (wire i))
      (siteLift i) (Instruction.toOperator_reindex _) gs
    have oneSite : siteLift i (denote gs) = parallelOp (Pi.mulSingle i (denote gs)) :=
      (MonoidHom.noncommPiCoprod_mulSingle siteLift i (denote gs)).symm
    change denote (gs.map (Instruction.reindex (wire i)) ++ onSites is gs) = _
    rw [denote_append]
    change denote (onSites is gs) * StraightLine.denote Instruction.program _ = _
    rw [placed, oneSite]
    rw [ih, ← map_mul]
    congr 1
    funext j
    by_cases h : i = j
    · subst j
      simp [pow_succ]
    · simp [h, Ne.symm h]

private theorem rotationX_twice (x : ℝ) :
    denote (rotationX single x) * denote (rotationX single x) =
      denote (rotationX single (2 * x)) := by
  let h := (Instruction.h single).program.toOperator
  let p := fun t => (Instruction.phase t single).program.toOperator
  have hh : h * h = 1 := hadamard_mul_self _
  have pp : p x * p x = p (2 * x) := by
    rw [two_mul]
    exact phaseGate_mul (.radians x) (.radians x) single
  simp only [rotationX, denote, StraightLine.denote_cons, StraightLine.denote_nil, one_mul,
    toOperator_globalPhase, mul_smul_comm, smul_mul_assoc, smul_smul, mul_one]
  change _ • ((h * p x * h) * (h * p x * h)) = _ • (h * p (2 * x) * h)
  have joined : (h * p x * h) * (h * p x * h) = h * p (2 * x) * h := by
    calc
      _ = h * p x * (h * h) * p x * h := by simp only [mul_assoc]
      _ = _ := by rw [hh, mul_one, mul_assoc h, pp]
  rw [joined, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Euler angles for the conjugated single-site field of a signed Suzuki stage. -/
def fieldAngles (s : ℝ) : EulerAngles := eulerAngles (0.9 * s) (2 * 0.8 * s) (0.9 * s)

/-- The middle X rotations and the exact scalar phases of a field layer. -/
def fieldMiddle (s : ℝ) : List (Instruction 4) :=
  let p := fieldAngles s
  onSites (List.finRange 4) ([.globalPhase (p.global - (2 * 0.8 * s) / 2)] ++
    rotationX (Function.Embedding.refl _) p.middle)

private def layeredField (s : ℝ) : List (Instruction 4) :=
  let p := fieldAngles s
  onSites sites [.globalPhase (p.global - (2 * 0.8 * s) / 2), .globalPhase (-p.middle / 2)] ++
    onSites sites [.h single] ++ onSites sites [.phase p.middle single] ++ onSites sites [.h single]

private theorem denote_layeredField (s : ℝ) : denote (layeredField s) = denote (fieldMiddle s) := by
  let p := fieldAngles s
  let scalars : List (Instruction 1) :=
    [.globalPhase (p.global - (2 * 0.8 * s) / 2), .globalPhase (-p.middle / 2)]
  let h : List (Instruction 1) := [.h single]
  let middle : List (Instruction 1) := [.phase p.middle single]
  change denote (onSites sites scalars ++ onSites sites h ++ onSites sites middle ++
    onSites sites h) = denote (onSites sites (scalars ++ h ++ middle ++ h))
  simp only [denote_append, denote_onSites, sites, List.count_finRange, pow_one,
    ← map_mul parallelOp]
  rfl

private def phaseLayer (u : ℝ) : List (Instruction 4) :=
  onSites sites [.phase u single]

private theorem site_euler (u v : ℝ) :
    let p := eulerAngles u v u
    denote ([.h single] ++ rotationZ single u ++ rotationX single v ++
      rotationZ single u ++ [.h single]) =
      denote ([.phase p.first single] ++
        ([.globalPhase (p.global - v / 2)] ++ rotationX single p.middle) ++
        [.phase p.last single]) := by
  dsimp only
  calc
    _ = denote ([.globalPhase (-(v / 2))] ++ eulerCircuit single (eulerAngles u v u)) := by
      conv_rhs => rw [denote_append, ← denote_rotationX_phase_rotationX]
      simp only [rotationX, rotationZ, denote_append, denote, StraightLine.denote_cons,
        StraightLine.denote_nil, one_mul, toOperator_globalPhase, mul_smul_comm, smul_mul_assoc,
        mul_one, smul_smul, neg_div, mul_assoc]
      rw [mul_left_comm (Complex.exp _) (Complex.exp _) (Complex.exp _)]
    _ = _ := by
      simp only [eulerCircuit, denote_append, denote, StraightLine.denote_cons,
        StraightLine.denote_nil,
        one_mul, toOperator_globalPhase, mul_smul_comm, smul_mul_assoc, mul_one, smul_smul,
        sub_eq_add_neg, Complex.ofReal_add, add_mul, Complex.exp_add]
      rw [mul_comm (Complex.exp _) (Complex.exp _)]

private theorem field_in_x_basis (s : ℝ) :
    denote (basisChange.reverse ++ fields s ++ basisChange) =
      denote (phaseLayer (fieldAngles s).first ++ fieldMiddle s ++
        phaseLayer (fieldAngles s).last) := by
  let u := 0.9 * s
  let x := 0.8 * s
  let v := 2 * 0.8 * s
  let h : List (Instruction 1) := [.h single]
  let rx := rotationX single
  have localFields : fields s = onSites sites (rotationZ single u) ++ onSites [0, 1, 2] (rx x) ++
      onSites [3] (rx v) ++ onSites [0, 1, 2].reverse (rx x) ++
      onSites sites.reverse (rotationZ single u) := rfl
  rw [show basisChange.reverse = onSites sites.reverse h from rfl,
    show basisChange = onSites sites h from rfl]
  simp only [localFields, fieldMiddle, phaseLayer, denote_append, denote_onSites,
    ← map_mul parallelOp]
  apply congrArg parallelOp
  funext i
  have twice : denote (rx x) * denote (rx x) = denote (rx v) := by
    simpa only [x, v, mul_assoc] using rotationX_twice x
  have e := site_euler u v
  simp only [denote_append, @mul_assoc (Operator (qubitMemory 1)) _] at e
  simp only [Pi.mul_apply, sites, List.count_reverse, List.count_finRange, pow_one]
  have center (j : Fin 4) (X V W : Operator (qubitMemory 1)) (hX : X * X = V) :
      X ^ [0, 1, 2].count j * (V ^ [3].count j * (X ^ [0, 1, 2].count j * W)) = V * W := by
    fin_cases j <;> simp [← mul_assoc, hX]
  simp only [@mul_assoc (Operator (qubitMemory 1)) _]
  rw [center i _ _ _ twice]
  simpa only [fieldAngles, h, u, v] using e

/-- The first two bonds and the last two bonds form the ring's disjoint matchings. -/
def matchingBonds : List (Fin 2 ↪ Fin 4) :=
  [cnotWires 0 1 (by decide), cnotWires 2 3 (by decide),
   cnotWires 1 2 (by decide), cnotWires 0 3 (by decide)]

/-- Orient the two disjoint matchings cyclically, using each site as control once. -/
def directedBonds : List (Fin 2 ↪ Fin 4) :=
  SharedParity.evenBonds ++ SharedParity.oddBonds

/-- Put a single-site phase on the control while rotating parity on the target. -/
def diagonalEdge (a t : ℝ) (r : Fin 2 ↪ Fin 4) : List (Instruction 4) :=
  [.cnot r, .phase t (wire (r 0))] ++ zRotation a (r 1) ++ [.cnot r]

/-- Rotate all four bond parities and apply a uniform phase on the four sites. -/
def diagonalLayer (a t : ℝ) : List (Instruction 4) := directedBonds.flatMap (diagonalEdge a t)

private abbrev bit (b : Fin 2) : ℝ := if b = 1 then 1 else 0

private theorem phase_word (t : ℝ) (i : Fin 4) (x : Fin 4 → Fin 2) :
    denote [.phase t (wire i)] (word x) = cis (t * bit (x i)) • word x := by
  have hp := multiControlledPhase_apply_registerBasis ([] : List (Fin 4)) i (by simp) t x
  change denote [.phase t (wire i)] (word x) = _ at hp
  rw [hp]
  generalize x i = b
  fin_cases b <;> simp [cis, bit]

private theorem diagonalEdge_word (a t : ℝ) (r : Fin 2 ↪ Fin 4) (x : Fin 4 → Fin 2) :
    denote (diagonalEdge a t r) (word x) =
      cis (t * bit (x (r 0)) + a * weight (x (r 0) + x (r 1))) • word x := by
  have comm := (commute_cnot_control_phase r t).eq
  rw [show controlWire r = wire (r 0) by ext j; fin_cases j; rfl] at comm
  have edge : denote (diagonalEdge a t r) = denote (parityRotation a r) *
      denote [.phase t (wire (r 0))] := by
    simp only [diagonalEdge, parityRotation, StraightLine.denote_append, StraightLine.denote_pair,
      StraightLine.denote_singleton, mul_assoc, comm]
  rw [edge, mul_apply_eq_comp, phase_word, map_smul, parityRotation_word, smul_smul, cis_add]

private theorem phaseLayer_word (t : ℝ) (x : Fin 4 → Fin 2) :
    denote (phaseLayer t) (word x) =
      cis (t * (bit (x 0) + bit (x 1) + bit (x 2) + bit (x 3))) • word x := by
  let gate := fun i => [Instruction.phase t (wire i)]
  change denote (gate 0 ++ gate 1 ++ gate 2 ++ gate 3) (word x) = _
  simp only [StraightLine.denote_append, mul_apply_eq_comp, gate, phase_word, map_smul,
    smul_smul, mul_add, cis_add, mul_assoc]

private theorem diagonalLayer_split (a u v : ℝ) :
    denote (diagonalLayer a (u + v)) =
      denote (phaseLayer v) * denote (ringBonds.flatMap (parityRotation a)) *
        denote (phaseLayer u) := by
  apply (registerBasis (ZBasis 2) 4).toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis, diagonalLayer, directedBonds, SharedParity.evenBonds,
    SharedParity.oddBonds, List.cons_append, List.nil_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, denote_append, mul_apply_eq_comp, diagonalEdge_word,
    phaseLayer_word, parityLayer_word, map_smul, smul_smul, ← cis_add]
  apply congrArg (fun z => cis z • word x)
  simp only [bondWeight, ringBonds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, cnotWires, Function.Embedding.coeFn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [add_comm (x 3) (x 0)]
  ring

private theorem phaseLayer_zero : denote (phaseLayer 0) = 1 := by
  apply (registerBasis (ZBasis 2) 4).toBasis.ext
  intro x
  simp [OrthonormalBasis.coe_toBasis, phaseLayer_word, cis]

/-- Parity, field and scalar phase parameters for the eleven alternating blocks. -/
def layerAngles (dt : ℝ) : Fin 11 → Fin 3 → ℝ :=
  let a := FQFP.BCH.suzukiP * dt
  let b := (1 - 4 * FQFP.BCH.suzukiP) * dt
  let p := fieldAngles a
  let q := fieldAngles b
  let bond (s t : ℝ) := ![s, t, -(s / 2)]
  let field (s : ℝ) (u : EulerAngles) := ![u.middle, u.global - (2 * 0.8 * s) / 2, -u.middle / 2]
  ![bond a p.first, field a p, bond (a + a) (p.last + p.first), field a p,
    bond (a + b) (p.last + q.first), field b q, bond (b + a) (q.last + p.first), field a p,
    bond (a + a) (p.last + p.first), field a p, bond a p.last]

private theorem restoredBody_eq (dt : ℝ) :
  let a := FQFP.BCH.suzukiP * dt
  let b := (1 - 4 * FQFP.BCH.suzukiP) * dt
  let p := fieldAngles a
  let q := fieldAngles b
  SharedParity.body SharedParity.Block.restored (layerAngles dt) =
    diagonalLayer a p.first ++ layeredField a ++
    diagonalLayer (a + a) (p.last + p.first) ++ layeredField a ++
    diagonalLayer (a + b) (p.last + q.first) ++ layeredField b ++
    diagonalLayer (b + a) (q.last + p.first) ++ layeredField a ++
    diagonalLayer (a + a) (p.last + p.first) ++ layeredField a ++
    diagonalLayer a p.last := by
  dsimp only
  unfold SharedParity.body
  repeat' apply congrArg₂ List.append
  all_goals rfl

/-- A fourth-order step sharing two matching parities across each of the first four fields. -/
def fusedStep (dt : ℝ) : List (Instruction 4) :=
  basisChange ++ SharedParity.body SharedParity.Block.shared (layerAngles dt) ++ basisChange.reverse

private theorem denote_six_layers (dt : ℝ) :
    let a := FQFP.BCH.suzukiP * dt
    let b := (1 - 4 * FQFP.BCH.suzukiP) * dt
    let layer := bondLayer ringBonds
    denote (layer a ++ fields a ++ layer (a + a) ++ fields a ++ layer (a + b) ++ fields b ++
      layer (b + a) ++ fields a ++ layer (a + a) ++ fields a ++ layer a) =
      denote (fourthOrderStep dt) := by
  have fuse (a b : ℝ) (u : Operator (qubitMemory 4)) :
      denote (bondLayer ringBonds b) * (denote (bondLayer ringBonds.reverse a) * u) =
      denote (bondLayer ringBonds (a + b)) * u := by rw [← mul_assoc, bondLayer_fusion]
  have forward (s : ℝ) := denote_termwise ringBonds s (by decide) (fun _ h => h)
  have backward (s : ℝ) := denote_termwise ringBonds.reverse s (by decide)
    (fun _ h => List.mem_reverse.mp h)
  simp only [fourthOrderStep, stage, StraightLine.denote_append, forward, backward, mul_assoc, fuse]
  rw [denote_bondLayer_perm (List.reverse_perm ringBonds)]

/-- The fused circuit preserves the full four-qubit operator for every signed step. -/
theorem denote_fusedStep (dt : ℝ) : denote (fusedStep dt) = denote (fourthOrderStep dt) := by
  have field (s : ℝ) (U : Operator (qubitMemory 4)) :
      denote (phaseLayer (fieldAngles s).last) * (denote (fieldMiddle s) *
        (denote (phaseLayer (fieldAngles s).first) * U)) =
      denote basisChange * (denote (fields s) * (denote basisChange.reverse * U)) := by
    simpa only [StraightLine.denote_append, mul_assoc] using
      congrArg (· * U) (field_in_x_basis s).symm
  have first (a t : ℝ) := diagonalLayer_split a 0 t
  have last (a t : ℝ) := diagonalLayer_split a t 0
  simp only [zero_add, add_zero, phaseLayer_zero, mul_one, one_mul] at first last
  refine (StraightLine.denote_replace Instruction.program
    (SharedParity.denote_body (layerAngles dt)) basisChange basisChange.reverse).trans ?_
  rw [restoredBody_eq]
  refine Eq.trans ?_ (denote_six_layers dt)
  simp only [bondLayer, denote_append, diagonalLayer_split, denote_layeredField, mul_assoc]
  simp only [first (FQFP.BCH.suzukiP * dt) (fieldAngles _).first,
    last (FQFP.BCH.suzukiP * dt) (fieldAngles _).last, mul_assoc, field]

/-- CNOT counts in the emitted four-qubit circuits at the notebook's step size. -/
theorem cnot_counts :
    cnotCount (fourthOrderStep 0.04) = 80 ∧ cnotCount (fusedStep 0.04) = 40 := by
  decide +kernel

/-- Instructions acting on at least one wire, excluding scalar phase bookkeeping. -/
def physicalCount (gs : List (Instruction 4)) : ℕ := gs.countP fun g => 0 < g.operands.1

/-- Total gates and parallel depth in the H, CNOT, RZ basis for the notebook's step size. -/
theorem step_resources :
    physicalCount (fourthOrderStep 0.04) = 425 ∧ physicalCount (fusedStep 0.04) = 156 ∧
    StraightLine.depth Instruction.operands (fourthOrderStep 0.04) = 240 ∧
    StraightLine.depth Instruction.operands (fusedStep 0.04) = 53 := by decide +kernel

end QuantumProgram.Examples.MixedFieldIsing
