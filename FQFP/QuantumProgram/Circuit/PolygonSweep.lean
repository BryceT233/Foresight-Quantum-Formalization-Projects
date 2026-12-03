/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Finite
public import FQFP.QuantumProgram.Circuit.Structured
public import FQFP.QuantumProgram.Circuit.Trotter

/-!
# Native exponential circuits for polygon sweeps

A gate carries a generator index and a signed real time. Each Strang stage fuses the
central pair of half steps. The vertices are executed in decreasing order so that
their operators multiply in increasing order, as in `eq:finite-cancellation-word`
of "Product Formulae with Exponentially Improved Overhead".
-/

@[expose] public section

namespace QuantumProgram

open NormedSpace TrotterError

noncomputable section

/-- One native exponential instruction, specified by its generator and signed time. -/
abbrev ExponentialGate (ι : Type*) := ι × ℝ

/-- A Strang stage with one full step at the center and two half steps at every outer index. -/
def strangCircuit {ι : Type*} : {m : ℕ} →
    (Fin m → ι) → ℝ → StructuredCircuit (ExponentialGate ι)
  | 0, _, _ => .skip
  | 1, index, t => .gate (index 0, t)
  | m + 2, index, t =>
    .seq (.gate (index 0, t / 2))
      (.seq (strangCircuit (fun i : Fin (m + 1) => index i.succ) t) (.gate (index 0, t / 2)))

/-- The first grid cells are executed in increasing order of physical time. -/
def sweepPrefixCircuit (m : ℕ) (δ : ℝ) : ℕ → StructuredCircuit (ExponentialGate (Fin m))
  | 0 => .skip
  | r + 1 => .seq (sweepPrefixCircuit m δ r) (strangCircuit id (sweepWidth δ r))

/-- The finite sweep executes the retained cells followed by one residual Strang step. -/
def sweepCircuit (m : ℕ) (δ : ℝ) (r : ℕ) : StructuredCircuit (ExponentialGate (Fin m)) :=
  .seq (sweepPrefixCircuit m δ r) (strangCircuit id (sweepTail δ r))

/-- Invert a circuit of exponentials by reversing execution and negating gate times. -/
def invertExponentials {ι : Type*} :
    StructuredCircuit (ExponentialGate ι) → StructuredCircuit (ExponentialGate ι)
  | .skip => .skip
  | .gate (i, t) => .gate (i, -t)
  | .seq p q => .seq (invertExponentials q) (invertExponentials p)
  | .repeat n p => .repeat n (invertExponentials p)

/-- Count each native exponential gate with unit weight. -/
def exponentialCount {ι : Type*} (p : StructuredCircuit (ExponentialGate ι)) : ℕ :=
  p.weightedCost fun _ => 1

/-- Expanding a circuit emits exactly one instruction per counted exponential. -/
theorem length_expand_exponentialGates {ι : Type*} (p : StructuredCircuit (ExponentialGate ι)) :
    (p.expand fun g => [g]).length = exponentialCount p := by
  simpa [StraightLine.weightedCost, List.map_const', exponentialCount] using
    p.weightedCost_expand (fun (_ : ExponentialGate ι) => (1 : ℕ)) (fun g => [g])

/-- Reversal and time negation preserve native gate count. -/
theorem exponentialCount_invertExponentials {ι : Type*}
    (p : StructuredCircuit (ExponentialGate ι)) :
    exponentialCount (invertExponentials p) = exponentialCount p := by
  induction p with
  | skip => rfl
  | gate g => cases g; rfl
  | seq p q hp hq =>
    change exponentialCount (invertExponentials q) + exponentialCount (invertExponentials p) =
      exponentialCount p + exponentialCount q
    rw [hp, hq, add_comm]
  | «repeat» n p hp =>
    exact congrArg (n • ·) hp

/-- The fused Strang stage costs exactly `2*m-1` gates, with zero gates for the empty family. -/
theorem exponentialCount_strangCircuit {ι : Type*} {m : ℕ} (index : Fin m → ι) (t : ℝ) :
    exponentialCount (strangCircuit index t) = 2 * m - 1 := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m _ ih =>
    change 1 + (exponentialCount (strangCircuit (fun i : Fin (m + 1) => index i.succ) t) + 1) = _
    rw [ih]
    lia

/-- The finite sweep uses the fused cost once per cell and once for the tail. -/
theorem exponentialCount_sweepCircuit (m : ℕ) (δ : ℝ) (r : ℕ) :
    exponentialCount (sweepCircuit m δ r) = (2 * m - 1) * (r + 1) := by
  have hp : exponentialCount (sweepPrefixCircuit m δ r) = (2 * m - 1) * r := by
    induction r with
    | zero => simp [sweepPrefixCircuit, exponentialCount, StructuredCircuit.weightedCost]
    | succ r ih =>
      change exponentialCount (sweepPrefixCircuit m δ r) +
        exponentialCount (strangCircuit (id : Fin m → Fin m) (sweepWidth δ r)) = _
      rw [ih, exponentialCount_strangCircuit, Nat.mul_succ]
  change exponentialCount (sweepPrefixCircuit m δ r) +
    exponentialCount (strangCircuit (id : Fin m → Fin m) (sweepTail δ r)) = _
  rw [hp, exponentialCount_strangCircuit, Nat.mul_succ]

/-- Odd vertices use forward sweeps and even vertices use inverse sweeps. -/
def polygonVertexCircuit (m q : ℕ) (δ ρ : ℝ) (j : ℕ) :
    StructuredCircuit (ExponentialGate (Fin m)) :=
  let p := sweepCircuit m (polygonStep q δ j) (polygonCutoff q δ ρ j)
  if j % 2 = 1 then p else invertExponentials p

/-- The vertices listed in the order in which their operators occur in the product. -/
def polygonVertices (q : ℕ) : List ℕ := List.range' 1 (2 * q - 1)

/-- The operator word contains the vertices with indices from `1` through `2*q-1`. -/
theorem mem_polygonVertices {q j : ℕ} : j ∈ polygonVertices q ↔ j ∈ Finset.Ico 1 (2 * q) := by
  simp only [polygonVertices, List.mem_range'_1, Finset.mem_Ico]
  lia

/-- Execute the vertices of the finite polygon from right to left in the operator product. -/
def polygonCircuit (m q : ℕ) (δ ρ : ℝ) : StructuredCircuit (ExponentialGate (Fin m)) :=
  (polygonVertices q).foldr (fun j rest => .seq rest (polygonVertexCircuit m q δ ρ j)) .skip

/-- The exact cost of the same circuit whose semantics is the finite polygon product. -/
theorem exponentialCount_polygonCircuit (m q : ℕ) (δ ρ : ℝ) :
    exponentialCount (polygonCircuit m q δ ρ) = (2 * m - 1) * polygonStageCount q δ ρ := by
  have hv (j : ℕ) : exponentialCount (polygonVertexCircuit m q δ ρ j) =
      (2 * m - 1) * (polygonCutoff q δ ρ j + 1) := by
    unfold polygonVertexCircuit
    split <;> simp only [exponentialCount_invertExponentials, exponentialCount_sweepCircuit]
  have hl (xs : List ℕ) : exponentialCount
      (xs.foldr (fun j rest => .seq rest (polygonVertexCircuit m q δ ρ j)) .skip) =
      (2 * m - 1) * (xs.map (fun j => polygonCutoff q δ ρ j + 1)).sum := by
    induction xs with
    | nil => simp [exponentialCount, StructuredCircuit.weightedCost]
    | cons j xs ih =>
      rw [List.map_cons, List.sum_cons]
      change exponentialCount _ + exponentialCount (polygonVertexCircuit m q δ ρ j) = _
      rw [ih, hv]
      exact (Nat.add_comm ..).trans (Nat.mul_add ..).symm
  unfold polygonCircuit
  have hset : (polygonVertices q).toFinset = Finset.Ico 1 (2 * q) := by
    ext j
    rw [List.mem_toFinset, mem_polygonVertices]
  have hn : (polygonVertices q).Nodup := List.nodup_range'
  rw [hl, polygonStageCount, ← hset]
  exact congrArg ((2 * m - 1) * ·) (List.sum_toFinset _ hn).symm

/-- A pointwise native-gate cost bound for the polygon circuit of Theorem 2. -/
theorem exponentialCount_polygonCircuit_le (m : ℕ) {q : ℕ} (hq : 2 ≤ q) {δ ρ : ℝ}
    (hδ : 0 < δ) (hle : δ ≤ ρ) (hδ₁ : δ ≤ 1) :
    (exponentialCount (polygonCircuit m q δ ρ) : ℝ) ≤
      (34 * ((2 * m - 1 : ℕ) : ℝ)) * ((q : ℝ) * Real.log q / δ) *
        Real.log (q * Real.log (Real.exp 1 * ρ / δ)) := by
  rw [exponentialCount_polygonCircuit, Nat.cast_mul]
  convert mul_le_mul_of_nonneg_left (polygonStageCount_le hq hδ hle hδ₁)
    (Nat.cast_nonneg (2 * m - 1) : (0 : ℝ) ≤ (2 * m - 1 : ℕ)) using 1
  ring

section Semantics

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable [StarRing A] [CStarRing A] [StarModule ℝ A]
variable {ι : Type*} (K : ι → A) (hK : ∀ i, star (K i) = -K i)

/-- Interpret a signed exponential instruction in the unitary group. -/
def exponentialGate (g : ExponentialGate ι) : unitary A := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact ⟨exp (g.2 • K g.1), exp_smul_mem_unitary_of_skewAdjoint (hK g.1) g.2⟩

private theorem exponentialGate_neg (i : ι) (t : ℝ) :
    exponentialGate K hK (i, -t) = (exponentialGate K hK (i, t))⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  apply Subtype.ext
  change exp ((-t) • K i) * exp (t • K i) = 1
  rw [exp_smul_mul_exp_smul, neg_add_cancel, zero_smul, exp_zero]

/-- Reversing the circuit and negating its times implements the inverse operator. -/
theorem denote_invertExponentials (p : StructuredCircuit (ExponentialGate ι)) :
    (invertExponentials p).denote (exponentialGate K hK) =
      (p.denote (exponentialGate K hK))⁻¹ := by
  induction p with
  | skip => exact inv_one.symm
  | gate g => exact exponentialGate_neg K hK g.1 g.2
  | seq p q hp hq => simp [invertExponentials, StructuredCircuit.denote, hp, hq, mul_inv_rev]
  | «repeat» n p hp => simp [invertExponentials, StructuredCircuit.denote, hp, inv_pow]

/-- The fused stage denotes the ordered Strang formula. -/
theorem denote_strangCircuit {m : ℕ} (index : Fin m → ι) (t : ℝ) :
    (strangCircuit index t).denote (exponentialGate K hK) =
      suzuki2Unitary (fun i => K (index i)) (fun i => hK (index i)) t := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one =>
    apply Subtype.ext
    change exp (t • K (index 0)) = exp ((t / 2) • K (index 0)) * 1 *
      exp ((t / 2) • K (index 0))
    rw [mul_one, exp_smul_mul_exp_smul]
    ring_nf
  | more m _ ih =>
    change exponentialGate K hK (index 0, t / 2) *
      (strangCircuit (fun i : Fin (m + 1) => index i.succ) t).denote (exponentialGate K hK) *
      exponentialGate K hK (index 0, t / 2) = _
    rw [ih]
    rfl

variable {m : ℕ}

/-- The sweep circuit denotes the normalized finite operator product. -/
theorem denote_sweepCircuit (K : Fin m → A) (hK : ∀ i, star (K i) = -K i) (δ : ℝ) (r : ℕ) :
    (sweepCircuit m δ r).denote (exponentialGate K hK) = finiteSweep K hK δ r := by
  have hp : (sweepPrefixCircuit m δ r).denote (exponentialGate K hK) = sweepPrefix K hK δ r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      change (strangCircuit (id : Fin m → Fin m) (sweepWidth δ r)).denote (exponentialGate K hK) *
        (sweepPrefixCircuit m δ r).denote (exponentialGate K hK) = _
      rw [denote_strangCircuit, ih]
      rfl
  change (strangCircuit (id : Fin m → Fin m) (sweepTail δ r)).denote (exponentialGate K hK) *
    (sweepPrefixCircuit m δ r).denote (exponentialGate K hK) = _
  rw [denote_strangCircuit, hp]
  rfl

/-- The polygon circuit denotes the alternating product in increasing vertex order. -/
theorem denote_polygonCircuit (K : Fin m → A) (hK : ∀ i, star (K i) = -K i) (q : ℕ) (δ ρ : ℝ) :
    (polygonCircuit m q δ ρ).denote (exponentialGate K hK) =
      ((polygonVertices q).map fun j =>
        let Q := finiteSweep K hK (polygonStep q δ j) (polygonCutoff q δ ρ j)
        if j % 2 = 1 then Q else Q⁻¹).prod := by
  have hv (j : ℕ) :
      (polygonVertexCircuit m q δ ρ j).denote (exponentialGate K hK) =
      let Q := finiteSweep K hK (polygonStep q δ j) (polygonCutoff q δ ρ j)
      if j % 2 = 1 then Q else Q⁻¹ := by
    unfold polygonVertexCircuit
    split <;> simp [denote_invertExponentials, denote_sweepCircuit]
  unfold polygonCircuit
  induction polygonVertices q with
  | nil => rfl
  | cons j js ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, StructuredCircuit.denote, hv, ih]

end Semantics

/-- Interpret a structured circuit of native exponentials as a qudit program. -/
def exponentialProgram {S : Qudit} {m : ℕ} (h : Fin m → selfAdjoint (Qudit.Operator S))
    (p : StructuredCircuit (ExponentialGate (Fin m))) : UnitaryProgram S :=
  StraightLine.program (fun g => hamiltonianGate (h g.1) g.2)
    (p.expand fun g => [g])

/-- Qudit interpretation agrees with the unitary product of the skew-adjoint generators. -/
theorem toOperator_exponentialProgram {S : Qudit} {m : ℕ}
    (h : Fin m → selfAdjoint (Qudit.Operator S))
    (p : StructuredCircuit (ExponentialGate (Fin m))) :
    (exponentialProgram h p).toOperator =
      ↑(p.denote
        (exponentialGate (schrodingerGenerator ∘ h)
          (fun i => star_schrodingerGenerator (h i)))) := by
  rw [exponentialProgram, StraightLine.program, UnitaryProgram.toOperator_sequence,
    ← List.map_reverse, List.map_map, StructuredCircuit.denote_expand]
  let K := schrodingerGenerator ∘ h
  let hK (i : Fin m) := star_schrodingerGenerator (h i)
  let act := exponentialGate K hK
  change p.denote (fun g => ((act g : Qudit.Operator S) * 1)) = _
  simp only [mul_one]
  induction p with
  | skip => rfl
  | gate g => rfl
  | seq p q hp hq => simp only [StructuredCircuit.denote, Submonoid.coe_mul, hp, hq]
  | «repeat» n p hp =>
    simp only [StructuredCircuit.denote, hp]
    exact (map_pow (unitary (Qudit.Operator S)).subtype _ n).symm

/-- Specialize the native exponential circuit to qudit Hamiltonian gates. -/
def polygonProgram {S : Qudit} {m : ℕ} (h : Fin m → selfAdjoint (Qudit.Operator S))
    (q : ℕ) (δ ρ : ℝ) : UnitaryProgram S :=
  exponentialProgram h (polygonCircuit m q δ ρ)

/-- Qudit interpretation agrees with the unitary product of the skew-adjoint generators. -/
theorem toOperator_polygonProgram {S : Qudit} {m : ℕ} (h : Fin m → selfAdjoint (Qudit.Operator S))
    (q : ℕ) (δ ρ : ℝ) :
    (polygonProgram h q δ ρ).toOperator =
      ↑((polygonCircuit m q δ ρ).denote
        (exponentialGate (schrodingerGenerator ∘ h)
          (fun i => star_schrodingerGenerator (h i)))) :=
  toOperator_exponentialProgram h _

end

end QuantumProgram
