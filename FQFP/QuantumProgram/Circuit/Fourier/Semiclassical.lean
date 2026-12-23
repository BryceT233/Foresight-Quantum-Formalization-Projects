/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch5/Problem5_2.lean: semiclassical Fourier readout and conditional collapse.
AxQM/Postulates/API/DeferredMeasurementReindex.lean: express equality on whole branches.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Fourier.Readout
public import FQFP.QuantumProgram.Register.Readout
public import FQFP.CQM.Qudit.Measurement.Steering
public import FQFP.CQM.Qudit.Channel.MeasurePrepare

/-! # Semiclassical Fourier readout

Read physical wires from left to right, reporting bits from right to left. Each factor
of the measurement vector is the adjoint of a single-wire phase correction followed by
a Hadamard, applied to the reported bit. Output kets are stored in logical order.
-/

@[expose] public noncomputable section

open scoped TauCeti.DaggerCategory

open CategoryTheory DaggerCategory Qudit Qudit.Qubit Complex
open scoped ComplexConjugate

namespace QuantumProgram.FourierIteration

variable {n : ℕ} [NeZero n]

/-- Feedback from bits strictly to the right of the logical output position. -/
def feedbackAngle (y : Fin n → Fin 2) (k : Fin n) : ℝ :=
  ∑ t ∈ Finset.range (n - 1 - k.val), if y (target n k.val t) = 0 then 0 else angle t

/-- Two transcripts with the same previously reported bits choose the same measurement. -/
lemma feedbackAngle_congr {y z : Fin n → Fin 2} (k : Fin n)
    (h : ∀ j, k < j → y j = z j) : feedbackAngle y k = feedbackAngle z k := by
  apply Finset.sum_congr rfl
  intro t ht
  have hc : control n k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  have hj := control_lt_target (n := n) (k := k.val) (Finset.mem_range.mp ht)
  rw [hc] at hj
  rw [h _ hj]

/-- Local analysis vector for the forward transform. Its phase shift depends only
on the previously reported bits. -/
def feedbackKet (y : Fin n → Fin 2) (k : Fin n) : UnitState Qubit :=
  ((UnitState.ofBasis (ZBasis 2) (y k)).map Qubit.H.asHom).map
    (phaseShift (-feedbackAngle y k)).asHom

/-- The two-outcome measurement chosen by the already reported suffix.
Its basis change is a single phase gate followed by a Hadamard. -/
def feedbackMeasurement (y : Fin n → Fin 2) (k : Fin n) : POVM Qubit (Fin 2) :=
  (POVM.ofBasis (ZBasis 2)).comap
    (Qubit.H.asHom ≫ (phaseShift (-feedbackAngle y k)).asHom)†

lemma feedbackMeasurement_congr {y z : Fin n → Fin 2} (k : Fin n)
    (h : ∀ j, k < j → y j = z j) :
    feedbackMeasurement y k = feedbackMeasurement z k := by
  exact congrArg (fun θ : ℝ => (POVM.ofBasis (ZBasis 2)).comap
    (Qubit.H.asHom ≫ (phaseShift (-θ)).asHom)†) (feedbackAngle_congr k h)

/-- At each step the local factor is exactly the effect selected by the transcript. -/
lemma feedbackMeasurement_op (y : Fin n → Fin 2) (k : Fin n) :
    (feedbackMeasurement y k).op (y k) =
      Operator.outer (feedbackKet y k).val (feedbackKet y k).val := by
  rw [feedbackMeasurement, POVM.op_comap_ofBasis, dagger_dagger]
  rfl

private lemma feedbackKet_coordinate (y : Fin n → Fin 2) (k : Fin n) (x : Fin 2) :
    inner ℂ (ZBasis 2 x) (feedbackKet y k).val =
      conj (inner ℂ (ZBasis 2 x) (phaseState (suffixAngle y k)).val) := by
  have hc : control n k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  have he := partialAngle_full y k.val k.isLt
  rw [hc] at he
  unfold partialAngle partialAngleWith at he
  rw [hc] at he
  rw [feedbackKet, hadamard_basis_phaseState, ← he]
  change inner ℂ _ ((phaseShift _).asHom (phaseState _).val) =
    conj (inner ℂ _ (phaseState ((if y k = 0 then 0 else Real.pi) + feedbackAngle y k)).val)
  rw [phaseShift_phaseState, phaseState_coordinate, phaseState_coordinate]
  split <;> simp [add_mul, exp_add, ← Complex.exp_conj]

/-- Product of local analysis vectors along one classical transcript. -/
def feedbackProduct (y : Fin n → Fin 2) : UnitState (Memory n) :=
  product fun i => feedbackKet y i.rev

/-- Each row of the Fourier transform is the bra of the corresponding feedback product. -/
theorem feedbackProduct_eq (y : Fin n → Fin 2) :
    (feedbackProduct y).val = (qftGate n).hom.adjoint (registerBasis (ZBasis 2) n y) := by
  apply InnerProductSpace.ext_inner_left_basis (registerBasis (ZBasis 2) n).toBasis
  intro x
  change inner ℂ (registerBasis (ZBasis 2) n x) _ = _
  rw [LinearMap.adjoint_inner_right]
  conv_rhs => rw [← inner_conj_symm]
  change _ = conj (inner ℂ (registerBasis (ZBasis 2) n y) (qftOp n (registerBasis (ZBasis 2) n x)))
  rw [qftOp_basis, fourierState_amplitude, mul_right_comm (2 * (Real.pi : ℂ)),
    ← fourierState_amplitude y x]
  simp only [feedbackProduct, fourierState, product, inner_registerBasis_productState,
    feedbackKet_coordinate, map_prod]

/-- The effects are specified entirely by single-qubit measurement vectors. -/
def semiclassicalReadout (n : ℕ) [NeZero n] : POVM (Memory n) (Fin n → Fin 2) where
  op y := Operator.outer (feedbackProduct y).val (feedbackProduct y).val
  positive y := Operator.isPositive_outer _
  sum_op := by
    have h := ((POVM.ofBasis (registerBasis (ZBasis 2) n)).comap (qftGate n)).sum_op
    simp only [POVM.op_comap_ofBasis] at h
    simp only [feedbackProduct_eq]
    exact h

/-- Record the output in computational basis order, absorbing the bit reversal
into the classical record. -/
def semiclassicalInstrument (n : ℕ) [NeZero n] :
    Instrument (Memory n) (Memory n) (Fin n → Fin 2) :=
  (semiclassicalReadout n).measurePrepareInstrument fun y =>
    Density.pure (UnitState.ofBasis (registerBasis (ZBasis 2) n) y)

/-- Equality of the unnormalized branches on arbitrary operators. This includes
zero-probability branches and is stable under subsequent quantum processing. -/
theorem defers_qft (n : ℕ) [NeZero n] :
    (POVM.ofBasis (registerBasis (ZBasis 2) n)).luders.Defers
      (.ofIsometry (qftGate n)) (semiclassicalInstrument n) (Equiv.refl _)
        (fun _ => .id _) := by
  intro y A
  let b := registerBasis (ZBasis 2) n
  let U := (qftGate n).hom
  rw [POVM.luders_ofBasis_branch]
  change inner ℂ (b y) (U (A (U.adjoint (b y)))) • Operator.outer (b y) (b y) =
    (semiclassicalInstrument n).branch y A
  rw [semiclassicalInstrument, POVM.measurePrepareInstrument_branch, ← LinearMap.adjoint_inner_left]
  change _ = (Operator.outer (feedbackProduct y).val (feedbackProduct y).val * A).trace •
    Operator.outer (b y) (b y)
  rw [feedbackProduct_eq, Operator.trace, LinearMap.trace_mul_comm, ← Operator.trace,
    Operator.trace_mul_outer]

theorem probability_semiclassical (ρ : Density (Memory n)) (y : Fin n → Fin 2) :
    (POVM.ofBasis (registerBasis (ZBasis 2) n)).probability (ρ.map (qftGate n)) y =
      (semiclassicalReadout n).probability ρ y := by
  have h := (defers_qft n).probability ρ y
  rw [QuantumChannel.map_ofIsometry, POVM.probability_luders, semiclassicalInstrument,
    POVM.probability_measurePrepareInstrument] at h
  exact h

theorem conditional_semiclassical (ρ : Density (Memory n)) (y : Fin n → Fin 2)
    (hp : 0 < (semiclassicalInstrument n).probability ρ y) :
    (semiclassicalInstrument n).conditional ρ y hp =
      Density.pure (UnitState.ofBasis (registerBasis (ZBasis 2) n) y) := by
  apply Instrument.conditional_eq_of_branch_eq_smul
  exact POVM.measurePrepareInstrument_branch ..

end QuantumProgram.FourierIteration
