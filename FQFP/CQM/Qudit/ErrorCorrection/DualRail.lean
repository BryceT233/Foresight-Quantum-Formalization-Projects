/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/DualRailAmplitudeDamping.lean, as indexed by AxQM/NC/Ch8/Exercise8_23.lean.
dualRailVec and dualRailVec_inner_ketZeroZero become the isometry dualRail and
adjoint_dualRail_vacuum. The four dualRailVec_ampDampMap_* identities and the two
dualRailErrZeroOne and dualRailErrOneZero operators give dualRail_branch and dualRailLoss.
dualRailADChannel_apply_dualRail becomes toSuperoperator_dualRailDamping on all logical
operators, hence also map_dualRailDamping_tensor_id for an arbitrary reference.
dualRailErrCombined_not_completeness becomes not_tracePreserving_combined_dualRailLoss
on the logical input space.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.AmplitudeDamping
public import FQFP.CQM.Qudit.ErrorCorrection.Channel
import FQFP.CQM.Qudit.Channel.KrausComposition
import FQFP.CQM.Qudit.Channel.RankOne
import FQFP.CQM.Qudit.Error.Channel

/-!
# Detecting amplitude damping with a dual-rail code

Nielsen and Chuang, Exercise 8.23, Eqs. (8.113)–(8.115). A logical qubit shares one
excitation between two rails. Independent damping at equal rates leaves the encoded
state intact or sends it to the orthogonal vacuum. The environment distinguishes the
two loss paths. Adding their amplitudes as in Eq. (8.115) violates trace preservation.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory DaggerCategory
open scoped TensorProduct

namespace Qudit

variable {H : Qudit} (b : OrthonormalBasis (Fin 2) ℂ H.state)

/-- Encode the logical basis as `|01⟩` and `|10⟩`, respectively. -/
def dualRail : H ⟶ H ⊗ H :=
  ofHom (b.toBasis.constr ℂ fun i => b i ⊗ₜ[ℂ] b (1 - i))

/-- Each basis codeword has exactly one excitation. -/
theorem dualRail_basis (i : Fin 2) :
    (dualRail b).hom (b i) = b i ⊗ₜ[ℂ] b (1 - i) :=
  b.toBasis.constr_basis ℂ _ i

/-- Dual-rail encoding preserves the inner product. -/
instance isIsometry_dualRail : IsIsometry (dualRail b) := by
  constructor
  apply hom_ext
  change (dualRail b).hom.adjoint ∘ₗ (dualRail b).hom = LinearMap.id
  apply b.toBasis.ext
  intro i
  apply InnerProductSpace.ext_inner_left_basis b.toBasis
  intro j
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    LinearMap.id_apply, dualRail_basis]
  rw [TensorProduct.inner_tmul]
  by_cases h : j = i <;> simp [h, b.inner_eq_ite]

/-- The state with neither rail excited. -/
def dualRailVacuum : UnitState (H ⊗ H) :=
  (UnitState.ofBasis b 0).tensor (UnitState.ofBasis b 0)

/-- The vacuum is orthogonal to the entire code. -/
theorem adjoint_dualRail_vacuum : (dualRail b).hom.adjoint (dualRailVacuum b).val = 0 := by
  apply InnerProductSpace.ext_inner_left_basis b.toBasis
  intro i
  rw [OrthonormalBasis.coe_toBasis, LinearMap.adjoint_inner_right, dualRail_basis,
    dualRailVacuum, UnitState.coe_tensor, UnitState.coe_ofBasis, TensorProduct.inner_tmul]
  fin_cases i <;> simp [b.inner_eq_ite]

namespace QuantumChannel

variable (γ : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)

/-- Loss of the excitation in codeword `i` prepares the same vacuum for either rail. -/
def dualRailLoss (i : Fin 2) : H.state →ₗ[ℂ] (H ⊗ H).state :=
  (Real.sqrt γ : ℂ) • (ket (dualRailVacuum b).val ∘ₗ bra (b i))

/-- The four joint Kraus operators restricted to the code, indexed by which rails decay. -/
theorem dualRail_branch (i j : Fin 2) :
    TensorProduct.map (amplitudeDampingKraus b γ i) (amplitudeDampingKraus b γ j) ∘ₗ
      (dualRail b).hom =
      !![(Real.sqrt (1 - γ) : ℂ) • (dualRail b).hom, dualRailLoss b γ 0;
         dualRailLoss b γ 1, 0] i j := by
  apply b.toBasis.ext
  intro k
  rw [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, dualRail_basis, TensorProduct.map_tmul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [dualRail_basis, amplitudeDampingKraus, dualRailLoss, dualRailVacuum, ket,
      UnitState.coe_ofBasis, b.inner_eq_ite, TensorProduct.tmul_smul, -Complex.coe_smul,
      ← TensorProduct.smul_tmul']

/-- Encoding followed by independent damping of both rails with the same probability. -/
def dualRailDamping (γ : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) : QuantumChannel H (H ⊗ H) :=
  let Φ := amplitudeDamping b γ h₀ h₁
  (Φ.tensor Φ).comp (ofIsometry (dualRail b))

private lemma conjugate_zero {K : Qudit} :
    Superoperator.conjugate (0 : H.state →ₗ[ℂ] K.state) = 0 := by
  ext A
  simp [Superoperator.conjugate_apply]

/-- The two loss probabilities add. The resulting replacement term includes the
input trace, so the equality holds on arbitrary logical operators. -/
theorem toSuperoperator_dualRailDamping :
    (dualRailDamping b γ h₀ h₁).toSuperoperator =
      (γ : ℂ) • (replacement H (Density.pure (dualRailVacuum b))).toSuperoperator +
        ((1 - γ : ℝ) : ℂ) • (ofIsometry (dualRail b)).toSuperoperator := by
  let E := amplitudeDampingKraus b γ
  change Superoperator.tensor (Superoperator.kraus E) (Superoperator.kraus E) ∘ₗ
    Superoperator.conjugate (dualRail b).hom = _
  rw [Superoperator.tensor_kraus, Superoperator.kraus_comp_conjugate, Superoperator.kraus,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [dualRail_branch b γ 0 0, dualRail_branch b γ 0 1, dualRail_branch b γ 1 0,
    dualRail_branch b γ 1 1]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, conjugate_zero, add_zero,
    dualRailLoss, Superoperator.conjugate_smul, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt h₀, Real.mul_self_sqrt (sub_nonneg.mpr h₁)]
  apply LinearMap.ext
  intro A
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Superoperator.conjugate_ket_comp_bra_apply,
    replacement_apply, Density.op_pure, Operator.trace, LinearMap.trace_eq_sum_inner _ b,
    Fin.sum_univ_two, add_smul, smul_add]
  rw [add_assoc, add_comm _ (_ + _)]
  rfl

/-- The logical state survives with probability `1 - γ` and is erased otherwise. -/
theorem map_dualRailDamping (ρ : Density H) :
    (dualRailDamping b γ h₀ h₁).map ρ =
      Density.mix γ h₀ h₁ (Density.pure (dualRailVacuum b)) (ρ.map (dualRail b)) := by
  apply Density.ext
  rw [op_map, toSuperoperator_dualRailDamping, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, replacement_apply, ρ.trace_one, one_smul, Density.op_mix]
  rfl

/-- Even for entangled inputs, loss retains exactly the reference marginal.
The surviving branch preserves all correlations with the reference. -/
theorem map_dualRailDamping_tensor_id {R : Qudit} (ρ : Density (H ⊗ R)) :
    ((dualRailDamping b γ h₀ h₁).tensor (id R)).map ρ =
      Density.mix γ h₀ h₁ ((Density.pure (dualRailVacuum b)).tensor ρ.partialTraceLeft)
        (((ofIsometry (dualRail b)).tensor (id R)).map ρ) := by
  apply Density.ext
  change Superoperator.tensor (dualRailDamping b γ h₀ h₁).toSuperoperator
    (LinearMap.id : Superoperator R R) ρ.op = _
  rw [toSuperoperator_dualRailDamping, ← Superoperator.tensorBilinear_apply, map_add,
    map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    Superoperator.tensorBilinear_apply, Superoperator.tensorBilinear_apply, Density.op_mix,
    Density.op_tensor]
  exact congrArg (fun A => (γ : ℂ) • A + ((1 - γ : ℝ) : ℂ) •
    (((ofIsometry (dualRail b)).tensor (id R)).map ρ).op)
    (replacement_tensor_apply _ (id R) ρ.op)

/-- Coherently merging the loss operators as in Eq. (8.115) introduces a nonzero
off-diagonal term in the completeness sum for every positive decay probability. -/
theorem not_tracePreserving_combined_dualRailLoss (hp : 0 < γ) :
    ¬ (Superoperator.kraus ![(Real.sqrt (1 - γ) : ℂ) • (dualRail b).hom,
      dualRailLoss b γ 0 + dualRailLoss b γ 1]).IsTracePreserving := by
  rw [Superoperator.isTracePreserving_kraus_iff, Fin.sum_univ_two]
  intro h
  have he := congrArg (fun A : Operator H => inner ℂ (b 0) (A (b 1))) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.add_apply,
    LinearMap.comp_apply, inner_add_right, LinearMap.adjoint_inner_right,
    LinearMap.smul_apply, dualRail_basis, inner_smul_left, inner_smul_right] at he
  rw [TensorProduct.inner_tmul] at he
  simp [dualRailLoss, ket, b.inner_eq_ite, -Complex.coe_smul,
    (Real.sqrt_pos.mpr hp).ne', (dualRailVacuum b).ne_zero] at he

/-- No deterministic recovery can correct positive loss. The logical off-diagonal
matrix unit loses trace norm, which no subsequent channel can increase. -/
theorem not_corrects_dualRail (hp : 0 < γ) (D : QuantumChannel (H ⊗ H) (H ⊗ H)) :
    ¬ D.Corrects (dualRail b)
      ((amplitudeDamping b γ h₀ h₁).tensor (amplitudeDamping b γ h₀ h₁)) := by
  intro h
  let X := Operator.outer (b 0) (b 1)
  have ht : X.trace = 0 := by simp [X, Operator.trace_outer, b.inner_eq_ite]
  have hn : LinearMap.traceNorm ((ofIsometry (dualRail b)).toSuperoperator X) = 1 := by
    refine (Superoperator.traceNorm_conjugate_of_isIsometry (dualRail b) X).trans ?_
    simp [X, Operator.traceNorm_outer]
  have hD := D.traceNorm_apply_le ((dualRailDamping b γ h₀ h₁).toSuperoperator X)
  change LinearMap.traceNorm ((D.comp (dualRailDamping b γ h₀ h₁)).toSuperoperator X) ≤ _ at hD
  change D.comp (dualRailDamping b γ h₀ h₁) = ofIsometry (dualRail b) at h
  rw [h, hn, toSuperoperator_dualRailDamping, LinearMap.add_apply, LinearMap.smul_apply,
    replacement_apply, ht, zero_smul, smul_zero, zero_add, LinearMap.smul_apply,
    LinearMap.traceNorm_smul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h₁)] at hD
  exact (sub_lt_self 1 hp).not_ge hD

end QuantumChannel

/-- A nondestructive vacuum test. Outcome zero signals loss, outcome one accepts. -/
def dualRailDetector : Instrument (H ⊗ H) (H ⊗ H) (Fin 2) :=
  let P := (Density.pure (dualRailVacuum b)).op
  Instrument.ofOperators ![P, 1 - P] (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub,
      LinearMap.adjoint_one, P, Density.adjoint_op, ← Module.End.mul_eq_comp,
      sub_mul, mul_sub, one_mul, mul_one, Density.pure_mul_self, sub_self, sub_zero,
      add_sub_cancel])

namespace QuantumChannel

variable (γ : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)

/-- The detection branches as superoperators, valid even when tensored with a reference.
Loss has weight `γ`. Acceptance leaves the encoded state intact with weight `1 - γ`. -/
theorem dualRailDetector_branch (i : Fin 2) :
    (dualRailDetector b).branch i ∘ₗ (dualRailDamping b γ h₀ h₁).toSuperoperator =
      ![(γ : ℂ) • (replacement H (Density.pure (dualRailVacuum b))).toSuperoperator,
        ((1 - γ : ℝ) : ℂ) • (ofIsometry (dualRail b)).toSuperoperator] i := by
  let P := (Density.pure (dualRailVacuum b)).op
  let V := (dualRail b).hom
  have hp : P (dualRailVacuum b).val = (dualRailVacuum b).val := by simp [P]
  have hv : P ∘ₗ V = 0 := by
    ext x
    rw [LinearMap.comp_apply, Density.pure_apply, ← LinearMap.adjoint_inner_left,
      adjoint_dualRail_vacuum, inner_zero_left, zero_smul, LinearMap.zero_apply]
  have hq : (1 - P) ∘ₗ V = V := by rw [LinearMap.sub_comp, hv, sub_zero]; rfl
  have hqv : (1 - P) (dualRailVacuum b).val = 0 := by
    rw [LinearMap.sub_apply, hp, one_apply_eq_self, sub_self]
  have henc (T : Operator (H ⊗ H)) (A : Operator H) :
      Superoperator.conjugate T ((ofIsometry (dualRail b)).toSuperoperator A) =
        Superoperator.conjugate (T ∘ₗ V) A :=
    (LinearMap.congr_fun (Superoperator.conjugate_comp V T) A).symm
  change Superoperator.conjugate (![P, 1 - P] i) ∘ₗ _ = _
  rw [toSuperoperator_dualRailDamping]
  apply LinearMap.ext
  intro A
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    replacement_apply, Density.op_pure, Superoperator.conjugate_outer, henc]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · simp only [Matrix.cons_val_zero, hp, hv, conjugate_zero, LinearMap.zero_apply, smul_zero,
      add_zero, LinearMap.smul_apply, replacement_apply]
    rfl
  · have hz : Operator.outer (0 : (H ⊗ H).state) 0 = 0 := by ext x; simp
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hqv, hq, hz, smul_zero, zero_add]
    rfl

/-- The loss probability is independent of the logical input. -/
theorem probability_dualRailDetector (ρ : Density H) :
    (dualRailDetector b).probability ((dualRailDamping b γ h₀ h₁).map ρ) 0 = γ := by
  rw [Instrument.probability, op_map, ← LinearMap.comp_apply, dualRailDetector_branch,
    Matrix.cons_val_zero, LinearMap.smul_apply, replacement_apply, ρ.trace_one, one_smul,
    Density.trace_smul_op, Complex.ofReal_re]

/-- The detector accepts with the survival probability. -/
theorem probability_dualRailDetector_accept (ρ : Density H) :
    (dualRailDetector b).probability ((dualRailDamping b γ h₀ h₁).map ρ) 1 = 1 - γ := by
  have hs := (dualRailDetector b).sum_probability ((dualRailDamping b γ h₀ h₁).map ρ)
  rw [Fin.sum_univ_two, probability_dualRailDetector] at hs
  linarith

/-- Conditioning on acceptance recovers the exact encoded density state. -/
theorem conditional_dualRailDetector (ρ : Density H) (hp : γ < 1) :
    (dualRailDetector b).conditional ((dualRailDamping b γ h₀ h₁).map ρ) 1
      (by rw [probability_dualRailDetector_accept]; exact sub_pos.mpr hp) = ρ.map (dualRail b) := by
  refine Instrument.conditional_eq_of_branch_eq_smul _ _ _ _ (a := ((1 - γ : ℝ) : ℂ)) ?_
  rw [op_map, ← LinearMap.comp_apply, dualRailDetector_branch, Matrix.cons_val_one]
  rfl

end QuantumChannel

end Qudit
