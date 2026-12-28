/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/InnerProductSpace/DepolarizingTwirl.lean:
sum_conjStarAlgEquiv_depolarizingUnitary becomes signedShift_average. We reuse the
Lüders sign average and replace all permutations by cyclic shifts.
AxQM/Postulates/API/GeneralizedDepolarizingChannel.lean and AxQM/NC/Ch8/Exercise8_19.lean:
genDepolarizingChannel, genDepolarizingKraus and genDepolarizingChannel_isChannel
become depolarizing and depolarizing_apply via FQFP's normalized random unitary Kraus family.
AxQM/NC/Ch9/Exercise9_12.lean: qubitDepolarizingChannel_traceDistance and
qubitDepolarizingChannel_strictlyContractive become traceDistance_depolarizing and
traceDistance_depolarizing_lt in arbitrary nonzero dimension. The Bloch vector computation
qubitDepolarizingChannel_blochState becomes map_depolarizing_bloch.
AxQM/NC/Ch8/Exercise8_18.lean: traceOfPow_genDepolarizingChannel_le becomes
trace_pow_depolarizing_le via spectral majorization and Karamata's inequality.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.MeasurePrepare
public import FQFP.CQM.Qudit.Channel.Process.Classical
public import FQFP.CQM.Qudit.Error.TraceDistance
public import FQFP.CQM.Qudit.Measurement.RandomUnitary
public import FQFP.CQM.Qudit.State.BlochBall
public import FQFP.CQM.Qudit.State.TracePower

/-!
# Depolarizing noise

Nielsen and Chuang, Eq. (8.106) and Exercises 8.18, 8.19, 9.12 and 11.19.
The probability `p` is the probability of replacement by the maximally mixed state.
A uniform sign change removes off-diagonal entries. A uniform cyclic shift then
averages the diagonal. This gives a unitary 1-design with `d * 2^d` labels.
-/

@[expose] public noncomputable section

open Convexity CategoryTheory MonoidalCategory

namespace Qudit.QuantumChannel

variable {H : Qudit} {d : ℕ} [NeZero d]

/-- The unitary sending the basis vector at index `i` to the one at `k + i` modulo `d`. -/
def basisShift (b : OrthonormalBasis (Fin d) ℂ H.state) (k : Fin d) :
    unitary (Operator H) :=
  let e := b.equiv b (Equiv.addLeft k)
  ⟨e.toLinearMap, by
    rw [Unitary.mem_iff, LinearMap.star_eq_adjoint, e.adjoint_toLinearMap_eq_symm]
    constructor <;> ext x <;> simp⟩

/-- Action of a cyclic shift on the chosen basis. -/
theorem basisShift_apply (b : OrthonormalBasis (Fin d) ℂ H.state) (k i : Fin d) :
    (basisShift b k).val (b i) = b (k + i) :=
  OrthonormalBasis.equiv_apply_basis b b (Equiv.addLeft k) i

/-- A basis sign change followed by a cyclic shift. -/
def signedShift (b : OrthonormalBasis (Fin d) ℂ H.state)
    (j : Fin d × (Fin d → Bool)) : unitary (Operator H) :=
  basisShift b j.1 * POVM.signUnitary (POVM.basisResolution b) j.2

private lemma shift_average_outer (b : OrthonormalBasis (Fin d) ℂ H.state) (i : Fin d) :
    (randomUnitaryOfDistribution (.uniform _) (basisShift b)).toSuperoperator
      (Operator.outer (b i) (b i)) = (d : ℂ)⁻¹ • (1 : Operator H) := by
  have he (k : Fin d) : (ofUnitary (basisShift b k)).toSuperoperator (Operator.outer (b i) (b i)) =
      Operator.outer (b (k + i)) (b (k + i)) := by
    exact (Operator.comp_outer_comp_adjoint (basisShift b k).val (b i) (b i)).trans
      (by rw [basisShift_apply])
  rw [toSuperoperator_randomUnitaryOfDistribution, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, he, StdSimplex.weights_uniform, Fintype.card_fin,
    Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.smul_sum]
  congr 1
  exact (Equiv.sum_comp (Equiv.addRight i) (fun j => Operator.outer (b j) (b j))).trans
    (by simpa only [one_apply_eq_self] using Operator.sum_outer_basis b (1 : Operator H))

/-- The uniform signed shifts implement complete depolarization on all operators. -/
theorem signedShift_average (b : OrthonormalBasis (Fin d) ℂ H.state)
    (hd : Module.finrank ℂ H.state ≠ 0) :
    randomUnitaryOfDistribution (.uniform _) (signedShift b) =
      replacement H (Density.maximallyMixed H hd) := by
  have hcomp : randomUnitaryOfDistribution (.uniform _) (signedShift b) =
      (randomUnitaryOfDistribution (.uniform _) (basisShift b)).comp (dephase b) := by
    rw [dephase_eq_luders, ← POVM.ofOrthogonalResolution_basisResolution,
      POVM.luders_toChannel_eq_randomUnitary]
    apply QuantumChannel.ext
    rw [toSuperoperator_comp_randomUnitaryOfDistribution,
      toSuperoperator_randomUnitaryOfDistribution, Fintype.sum_prod_type]
    simp only [StdSimplex.weights_uniform, Fintype.card_prod, Nat.cast_mul, mul_inv,
      signedShift]
  rw [hcomp]
  apply QuantumChannel.ext
  apply Operator.basis_outer_ext b
  intro i j
  change (randomUnitaryOfDistribution _ (basisShift b)).toSuperoperator
    ((dephase b).toSuperoperator _) = _
  rw [dephase_basis_outer, replacement_apply, Operator.trace_outer, b.inner_eq_ite]
  by_cases h : i = j
  · subst j
    simp [shift_average_outer, Module.finrank_eq_card_basis b.toBasis]
  · simp [h, Ne.symm h]

variable (hd : Module.finrank ℂ H.state ≠ 0) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)

/-- Leave the input unchanged with probability `1 - p`, otherwise average signed shifts.
The identity branch is indexed by `none`. -/
def depolarizing (H : Qudit) (hd : Module.finrank ℂ H.state ≠ 0)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : QuantumChannel H H :=
  letI : NeZero (Module.finrank ℂ H.state) := ⟨hd⟩
  let U := signedShift (stdOrthonormalBasis ℂ H.state)
  randomUnitary (fun j => Option.elim j (1 - p) (fun i => p * (StdSimplex.uniform _).weights i))
    (by
      rintro (_ | i)
      · exact sub_nonneg.mpr hp₁
      · exact mul_nonneg hp₀ ((StdSimplex.uniform _).weights_nonneg i))
    (by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, ← Finset.mul_sum,
        StdSimplex.total_of_fintype, mul_one, sub_add_cancel])
    (fun j => Option.elim j 1 U)

/-- A single finite distribution implements the channel on every input. -/
theorem isRandomUnitary_depolarizing : (depolarizing H hd p hp₀ hp₁).IsRandomUnitary := by
  unfold depolarizing randomUnitary
  exact isRandomUnitary_randomUnitaryOfDistribution _ _

/-- Linear extension of the state formula, including the trace factor on arbitrary inputs. -/
theorem depolarizing_apply (A : Operator H) :
    (depolarizing H hd p hp₀ hp₁).toSuperoperator A =
      (p : ℂ) • (A.trace • (Density.maximallyMixed H hd).op) + ((1 - p : ℝ) : ℂ) • A := by
  let : NeZero (Module.finrank ℂ H.state) := ⟨hd⟩
  rw [← replacement_apply, ← signedShift_average (stdOrthonormalBasis ℂ H.state)]
  have he : (ofUnitary (1 : unitary (Operator H))).toSuperoperator A = A := by
    change (1 : Operator H) * A * star 1 = A
    rw [star_one, one_mul, mul_one]
  rw [depolarizing, toSuperoperator_randomUnitary, Fintype.sum_option,
    toSuperoperator_randomUnitaryOfDistribution, add_comm]
  simp only [Option.elim_none, Option.elim_some, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, Complex.ofReal_mul, Finset.smul_sum, smul_smul, he]

/-- Decomposition as a convex combination of superoperators, for use under tensor products. -/
theorem toSuperoperator_depolarizing :
    (depolarizing H hd p hp₀ hp₁).toSuperoperator =
      (p : ℂ) • (replacement H (Density.maximallyMixed H hd)).toSuperoperator +
        ((1 - p : ℝ) : ℂ) • (LinearMap.id : Superoperator H H) := by
  apply LinearMap.ext
  intro A
  rw [depolarizing_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, replacement_apply]

/-- On states the replacement branch has unit trace. -/
theorem map_depolarizing (ρ : Density H) :
    (depolarizing H hd p hp₀ hp₁).map ρ =
      Density.mix p hp₀ hp₁ (Density.maximallyMixed H hd) ρ := by
  apply Density.ext
  rw [op_map, depolarizing_apply, ρ.trace_one, one_smul, Density.op_mix]

/-- Zero replacement probability gives the identity channel. -/
theorem depolarizing_zero : depolarizing H hd 0 le_rfl zero_le_one = id H := by
  apply QuantumChannel.ext
  simp only [toSuperoperator_depolarizing, Complex.ofReal_zero, zero_smul, sub_zero,
    Complex.ofReal_one, one_smul, zero_add]
  rfl

/-- At probability one the output is independent of the input. -/
theorem depolarizing_one :
    depolarizing H hd 1 zero_le_one le_rfl = replacement H (Density.maximallyMixed H hd) := by
  apply QuantumChannel.ext
  simp [toSuperoperator_depolarizing]

/-- Depolarization scales every trace distance by exactly the survival probability. -/
theorem traceDistance_depolarizing (ρ σ : Density H) :
    ((depolarizing H hd p hp₀ hp₁).map ρ).traceDistance
      ((depolarizing H hd p hp₀ hp₁).map σ) = (1 - p) * ρ.traceDistance σ := by
  rw [map_depolarizing, map_depolarizing, Density.traceDistance, Density.op_mix,
    Density.op_mix, add_sub_add_left_eq_sub, ← smul_sub, LinearMap.traceNorm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp₁),
    Density.traceDistance, mul_div_assoc]

/-- Every positive noise probability strictly contracts distinct inputs. -/
theorem traceDistance_depolarizing_lt (hp : 0 < p) {ρ σ : Density H} (hne : ρ ≠ σ) :
    ((depolarizing H hd p hp₀ hp₁).map ρ).traceDistance
      ((depolarizing H hd p hp₀ hp₁).map σ) < ρ.traceDistance σ := by
  rw [traceDistance_depolarizing]
  exact mul_lt_of_lt_one_left (lt_of_le_of_ne (Density.traceDistance_nonneg ..)
    (Ne.symm (mt (Density.traceDistance_eq_zero_iff ..).mp hne))) (sub_lt_self _ hp)

/-- With a possibly entangled reference, replacement retains exactly its marginal. -/
theorem map_depolarizing_tensor_id {K : Qudit} (ρ : Density (H ⊗ K)) :
    ((depolarizing H hd p hp₀ hp₁).tensor (id K)).map ρ =
      Density.mix p hp₀ hp₁ ((Density.maximallyMixed H hd).tensor ρ.partialTraceLeft) ρ := by
  apply Density.ext
  change Superoperator.tensor (depolarizing H hd p hp₀ hp₁).toSuperoperator
    (LinearMap.id : Superoperator K K) ρ.op = _
  rw [toSuperoperator_depolarizing, ← Superoperator.tensorBilinear_apply, map_add, map_smul,
    map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    Superoperator.tensorBilinear_apply, Superoperator.tensorBilinear_apply,
    Superoperator.tensor_id_id, Density.op_mix, Density.op_tensor]
  exact congrArg (fun A => (p : ℂ) • A + ((1 - p : ℝ) : ℂ) • ρ.op)
    (replacement_tensor_apply _ (id K) ρ.op)

/-- After `n` independent applications the trace distance decays geometrically. -/
theorem traceDistance_iterate_depolarizing (ρ σ : Density H) (n : ℕ) :
    ((depolarizing H hd p hp₀ hp₁).map^[n] ρ).traceDistance
      ((depolarizing H hd p hp₀ hp₁).map^[n] σ) = (1 - p) ^ n * ρ.traceDistance σ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', traceDistance_depolarizing,
      ih, pow_succ', mul_assoc]

/-- At positive noise the maximally mixed state is the unique fixed point. -/
theorem map_depolarizing_eq_self_iff (hp : 0 < p) (ρ : Density H) :
    (depolarizing H hd p hp₀ hp₁).map ρ = ρ ↔ ρ = Density.maximallyMixed H hd := by
  have hfix := (isRandomUnitary_depolarizing hd p hp₀ hp₁).isUnital.map_maximallyMixed hd
  refine ⟨fun h => ?_, fun h => h.symm ▸ hfix⟩
  by_contra hne
  have hlt := traceDistance_depolarizing_lt hd p hp₀ hp₁ hp hne
  rw [h, hfix] at hlt
  exact lt_irrefl _ hlt

/-- No natural trace power increases under depolarization, including purity at `k = 2`. -/
theorem trace_pow_depolarizing_le (ρ : Density H) (k : ℕ) :
    (((depolarizing H hd p hp₀ hp₁).map ρ).op ^ k).trace.re ≤ (ρ.op ^ k).trace.re :=
  ((isRandomUnitary_depolarizing hd p hp₀ hp₁).majorize_map ρ).trace_pow_le k

/-- On a qubit the Bloch vector shrinks radially by the survival probability. -/
theorem map_depolarizing_bloch (r : BlochBall) :
    (depolarizing Qubit (by simp [Qubit]) p hp₀ hp₁).map r.density =
      BlochBall.density ⟨(1 - p) • r.val, by
        simpa [BlochBall.mix] using
          (BlochBall.mix p hp₀ hp₁ ⟨0, by simp⟩ r).property⟩ := by
  let origin : BlochBall := ⟨0, by simp⟩
  have he : Density.maximallyMixed Qubit (by simp [Qubit]) = origin.density := by
    apply Density.ext
    apply (LinearMap.toMatrixOrthonormal (ZBasis 2)).injective
    change _ = origin.density.toMatrix _
    rw [BlochBall.toMatrix_density, Density.op_maximallyMixed]
    change LinearMap.toMatrix (ZBasis 2).toBasis (ZBasis 2).toBasis _ = _
    rw [map_smul, LinearMap.toMatrix_one]
    ext i j : 2
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [origin, BlochBall.matrix, Qubit, Matrix.one_apply, Complex.mul_re, Complex.mul_im]
  rw [map_depolarizing, he, ← BlochBall.density_mix]
  congr 1
  apply Subtype.ext
  simp [BlochBall.mix, origin]

end Qudit.QuantumChannel
