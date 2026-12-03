/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Polygon.Schedule
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Prefactor
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Finite and infinite Strang sweeps

At fixed positive auxiliary step, the sweep with a single residual Strang stage and
the partial products without that stage converge to the same unitary. The cutoff bound
retains the double commutator norms from the one-step estimate. This formalizes
`lem:cutoff-selection` in "Product Formulae with Exponentially Improved Overhead".
-/

@[expose] public section

namespace TrotterError

open Filter NormedSpace
open scoped Topology

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {m : ℕ}

/-- The coefficient of the cubic one-step Strang error. -/
def strangErrorConstant (K : Fin m → A) : ℝ :=
  (∑ i, ‖adPow (upperSum K i) 2 (K i)‖) / 12 +
    (∑ i, ‖adPow (K i) 2 (upperSum K i)‖) / 24

/-- The cubic coefficient is nonnegative. -/
theorem strangErrorConstant_nonneg (K : Fin m → A) : 0 ≤ strangErrorConstant K := by
  unfold strangErrorConstant
  positivity

variable [CompleteSpace A] [StarRing A] [CStarRing A] [StarModule ℝ A]
variable (K : Fin m → A) (hK : ∀ i, star (K i) = -K i)

/-- A Strang step with skew-adjoint generators, valued in the unitary group. -/
def suzuki2Unitary (t : ℝ) : unitary A := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  refine ⟨suzuki2 K t, ?_⟩
  rw [suzuki2_eq_eval]
  exact (suzuki2Data m).eval_mem_unitary_of_skewAdjoint K hK t

/-- The underlying operator of a unitary Strang step. -/
@[simp] theorem coe_suzuki2Unitary (t : ℝ) :
    (suzuki2Unitary K hK t : A) = suzuki2 K t := rfl

/-- One step has error at most its double commutator coefficient times the cube of its width. -/
theorem norm_suzuki2_sub_exp_le (hK : ∀ i, star (K i) = -K i) {t : ℝ} (ht : 0 ≤ t) :
    ‖suzuki2 K t - exp (t • ∑ i, K i)‖ ≤ strangErrorConstant K * t ^ 3 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim (suzuki2 K t) (exp _), sub_self, norm_zero]
    exact mul_nonneg (strangErrorConstant_nonneg K) (pow_nonneg ht _)
  · refine (secondOrder_bound m K hK t ht).trans_eq ?_
    unfold strangErrorConstant
    ring

/-- The product of the first `r` Strang cells. Later cells multiply on the left. -/
def sweepPrefix (δ : ℝ) : ℕ → unitary A
  | 0 => 1
  | r + 1 => suzuki2Unitary K hK (sweepWidth δ r) * sweepPrefix δ r

/-- The finite sweep adds a single Strang stage for the entire physical tail. -/
def finiteSweep (δ : ℝ) (r : ℕ) : unitary A :=
  suzuki2Unitary K hK (sweepTail δ r) * sweepPrefix K hK δ r

/-- With no retained cells, the sweep consists of one unit-time Strang step. -/
@[simp] theorem finiteSweep_zero (δ : ℝ) :
    finiteSweep K hK δ 0 = suzuki2Unitary K hK 1 := by simp [finiteSweep, sweepPrefix]

private def sweepExact (t : ℝ) : unitary A := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact ⟨exp (t • ∑ i, K i), exp_smul_mem_unitary_of_skewAdjoint (sum_skewAdjoint K hK) t⟩

private theorem sweepExact_add (x y : ℝ) :
    sweepExact K hK (x + y) = sweepExact K hK x * sweepExact K hK y := by
  apply Subtype.ext
  exact (exp_smul_mul_exp_smul (∑ i, K i) x y).symm

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] in
/-- The errors of two successive unitary factors add in operator norm. -/
theorem unitary_mul_error (a b c d : unitary A) :
    ‖((a * b : unitary A) : A) - (c * d : unitary A)‖ ≤ ‖(a : A) - c‖ + ‖(b : A) - d‖ := by
  change ‖(a : A) * b - (c : A) * d‖ ≤ _
  calc
    _ ≤ ‖(a : A) * b - (a : A) * d‖ + ‖(a : A) * d - (c : A) * d‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = _ := by
      rw [← mul_sub, ← sub_mul, CStarRing.norm_coe_unitary_mul, CStarRing.norm_mul_coe_unitary,
        add_comm]

private theorem cube_add_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 3 + y ^ 3 ≤ (x + y) ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg x) hy, mul_nonneg hx (sq_nonneg y)]

/-- Additional prefix cells approximate the exact evolution of their total physical width. -/
theorem norm_sweepPrefix_sub_exact_le {δ : ℝ} (hδ : 0 ≤ δ) {r s : ℕ} (hrs : r ≤ s) :
    ‖(sweepPrefix K hK δ s : A) -
      exp ((sweepTail δ r - sweepTail δ s) • ∑ i, K i) * sweepPrefix K hK δ r‖ ≤
      strangErrorConstant K * (sweepTail δ r - sweepTail δ s) ^ 3 := by
  change ‖(sweepPrefix K hK δ s : A) -
    (sweepExact K hK (sweepTail δ r - sweepTail δ s) * sweepPrefix K hK δ r : unitary A)‖ ≤ _
  induction s, hrs using Nat.le_induction with
  | base =>
    change ‖(sweepPrefix K hK δ r : A) -
      exp ((sweepTail δ r - sweepTail δ r) • ∑ i, K i) * sweepPrefix K hK δ r‖ ≤ _
    simp
  | succ s hrs ih =>
    have htime : sweepTail δ r - sweepTail δ (s + 1) =
        sweepWidth δ s + (sweepTail δ r - sweepTail δ s) := by
      linarith [sweepWidth_add_sweepTail δ s]
    have hw := sweepWidth_nonneg hδ s
    have ht := sub_nonneg.mpr (antitone_sweepTail hδ hrs)
    rw [htime, sweepExact_add, mul_assoc, sweepPrefix]
    refine (unitary_mul_error ..).trans ?_
    calc
      _ ≤ strangErrorConstant K * sweepWidth δ s ^ 3 +
          strangErrorConstant K * (sweepTail δ r - sweepTail δ s) ^ 3 :=
        add_le_add (norm_suzuki2_sub_exp_le K hK hw) ih
      _ ≤ _ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (cube_add_bound hw ht) (strangErrorConstant_nonneg K)

private theorem norm_finiteSweep_sub_exact_le {δ : ℝ} (hδ : 0 ≤ δ) {r s : ℕ} (hrs : r ≤ s) :
    ‖(finiteSweep K hK δ s : A) -
      ((sweepExact K hK (sweepTail δ r) * sweepPrefix K hK δ r : unitary A) : A)‖ ≤
      strangErrorConstant K * sweepTail δ r ^ 3 := by
  have ht := (sweepTail_pos δ s).le
  have hdiff := sub_nonneg.mpr (antitone_sweepTail hδ hrs)
  have htime : sweepTail δ s + (sweepTail δ r - sweepTail δ s) = sweepTail δ r := by ring
  unfold finiteSweep
  rw [← htime, sweepExact_add, mul_assoc]
  refine (unitary_mul_error ..).trans ?_
  calc
    _ ≤ strangErrorConstant K * sweepTail δ s ^ 3 +
        strangErrorConstant K * (sweepTail δ r - sweepTail δ s) ^ 3 :=
      add_le_add (norm_suzuki2_sub_exp_le K hK ht) (norm_sweepPrefix_sub_exact_le K hK hδ hrs)
    _ ≤ _ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (cube_add_bound ht hdiff) (strangErrorConstant_nonneg K)

/-- Extending a cutoff changes the sweep by at most twice the cubic error of its old tail. -/
theorem norm_finiteSweep_sub_finiteSweep_le {δ : ℝ} (hδ : 0 ≤ δ) {r s : ℕ} (hrs : r ≤ s) :
    ‖(finiteSweep K hK δ s : A) - finiteSweep K hK δ r‖ ≤
      2 * strangErrorConstant K * sweepTail δ r ^ 3 := by
  let exactTail : A := (sweepExact K hK (sweepTail δ r) * sweepPrefix K hK δ r : unitary A)
  refine (norm_sub_le_norm_sub_add_norm_sub _ exactTail _).trans ?_
  rw [norm_sub_rev exactTail (finiteSweep K hK δ r : A), two_mul, add_mul]
  exact add_le_add (norm_finiteSweep_sub_exact_le K hK hδ hrs)
    (norm_finiteSweep_sub_exact_le K hK hδ le_rfl)

/-- The finite normalized sweeps are Cauchy in the operator norm. -/
theorem cauchySeq_finiteSweep {δ : ℝ} (hδ : 0 < δ) :
    CauchySeq (fun r => (finiteSweep K hK δ r : A)) := by
  let B (r : ℕ) := 2 * strangErrorConstant K * sweepTail δ r ^ 3
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa [B] using (tendsto_sweepTail hδ).pow 3 |>.const_mul (2 * strangErrorConstant K)
  refine cauchySeq_of_le_tendsto_0' B (fun r s hrs => ?_) hB
  rw [dist_comm, dist_eq_norm]
  exact norm_finiteSweep_sub_finiteSweep_le K hK hδ.le hrs

/-- The operator-norm limit of normalized sweeps at a positive auxiliary step. -/
def infiniteSweep (δ : ℝ) (hδ : 0 < δ) : unitary A :=
  ⟨limUnder atTop (fun r => (finiteSweep K hK δ r : A)),
    isClosed_unitary.mem_of_tendsto (cauchySeq_finiteSweep K hK hδ).tendsto_limUnder
      (Eventually.of_forall fun r => (finiteSweep K hK δ r).prop)⟩

/-- The finite normalized sweeps converge to the unitary infinite sweep in operator norm. -/
theorem tendsto_finiteSweep {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun r => (finiteSweep K hK δ r : A)) atTop (𝓝 (infiniteSweep K hK δ hδ : A)) :=
  (cauchySeq_finiteSweep K hK hδ).tendsto_limUnder

/-- The unnormalized partial products converge to the same operator-norm limit. -/
theorem tendsto_sweepPrefix {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun r => (sweepPrefix K hK δ r : A)) atTop (𝓝 (infiniteSweep K hK δ hδ : A)) := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hs : ∀ n (G : Fin n → A), Continuous (suzuki2 G) ∧ suzuki2 G 0 = 1 := by
    intro n
    induction n with
    | zero => intro G; simp [suzuki2, continuous_const]
    | succ n ih =>
      intro G
      obtain ⟨hc, hz⟩ := ih (fun i => G i.succ)
      have he : Continuous (fun t : ℝ => exp ((t / 2) • G 0)) :=
        NormedSpace.exp_continuous.comp ((continuous_id.div_const 2).smul continuous_const)
      refine ⟨(he.mul hc).mul he, ?_⟩
      simp [suzuki2, hz]
  have htail := ((hs m K).1.tendsto 0).comp (tendsto_sweepTail hδ)
  rw [(hs m K).2] at htail
  have hp := htail.star.mul (tendsto_finiteSweep K hK hδ)
  rw [star_one, one_mul] at hp
  refine hp.congr fun r => ?_
  change star (suzuki2Unitary K hK (sweepTail δ r) : A) * (finiteSweep K hK δ r : A) = _
  rw [← Unitary.coe_star, ← Submonoid.coe_mul, finiteSweep, Unitary.star_eq_inv,
    inv_mul_cancel_left]

/-- At each cutoff the missing tail contributes at most twice its cubic Strang bound. -/
theorem norm_finiteSweep_sub_infiniteSweep_le {δ : ℝ} (hδ : 0 < δ) (r : ℕ) :
    ‖(finiteSweep K hK δ r : A) - infiniteSweep K hK δ hδ‖ ≤
      2 * strangErrorConstant K * sweepTail δ r ^ 3 := by
  rw [norm_sub_rev]
  apply le_of_tendsto ((tendsto_finiteSweep K hK hδ).sub tendsto_const_nhds).norm
  exact (eventually_ge_atTop r).mono fun _ hrs =>
    norm_finiteSweep_sub_finiteSweep_le K hK hδ.le hrs

/-- The chosen cutoff bounds the error at each polygon vertex by a cube of the tolerance. -/
theorem norm_finiteSweep_polygonCutoff_sub_infiniteSweep_le
    {q j : ℕ} (hj : j ∈ Finset.Ico 1 (2 * q)) {δ ρ : ℝ} (hδ : 0 < δ) (hle : δ ≤ ρ) :
    ‖(finiteSweep K hK (polygonStep q δ j) (polygonCutoff q δ ρ j) : A) -
      infiniteSweep K hK (polygonStep q δ j) (polygonStep_pos hj hδ)‖ ≤
      2 * strangErrorConstant K * polygonTailTolerance q δ ρ ^ 3 := by
  refine (norm_finiteSweep_sub_infiniteSweep_le K hK (polygonStep_pos hj hδ) _).trans ?_
  gcongr
  · positivity [strangErrorConstant_nonneg K]
  · exact (sweepTail_pos ..).le
  · exact sweepTail_polygonCutoff_le hj hδ hle

end

end TrotterError
