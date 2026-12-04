/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

module

public import FQFP.QuantumProgram.PhaseEstimation.Kernel
public import FQFP.QuantumProgram.PhaseEstimation.Budget

/-!
# Finite confidence windows for binary phase estimation

Outcomes are residues modulo the register size. Centering two half-registers around the
phase gives two decreasing tails. Each tail is bounded by a telescoping reciprocal sum.
-/

@[expose] public noncomputable section

namespace QuantumProgram.PhaseEstimation

open Finset

/-- A displacement in turns is accurate up to a whole revolution. -/
def Within (δ x : ℝ) : Prop := ∃ k : ℤ, |x - k| ≤ δ

private lemma within_sub_one (δ x : ℝ) : Within δ (x - 1) ↔ Within δ x := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by push_cast; convert hk using 2; ring⟩
  · rintro ⟨k, hk⟩
    exact ⟨k - 1, by push_cast; convert hk using 2; ring⟩

/-- Contribution of one displacement to the probability of missing the circular window. -/
def missed (q : ℕ) (δ x : ℝ) : ℝ := by
  classical
  exact if Within δ x then 0 else ‖kernel q x‖ ^ 2

private lemma missed_sub_one (q : ℕ) (δ x : ℝ) : missed q δ (x - 1) = missed q δ x := by
  classical
  unfold missed
  rw [within_sub_one, show kernel q (x - 1) = kernel q x by simpa using kernel_sub_int q x 1]

private lemma shift_sum (g : ℤ → ℝ) (q : ℕ) (hg : ∀ a, g (a + q) = g a) (a : ℤ) :
    ∑ k ∈ range q, g (a + k) = ∑ k ∈ range q, g k := by
  let S (x : ℤ) := ∑ k ∈ range q, g (x + k)
  have step (x : ℤ) : S (x + 1) = S x := by
    have h := sum_range_succ' (fun k : ℕ => g (x + k)) q
    rw [sum_range_succ, hg] at h
    simpa only [S, Nat.cast_succ, ← add_assoc, add_right_comm x (1 : ℤ), add_left_inj,
      add_right_cancel_iff, Nat.cast_zero, add_zero] using h.symm
  change S a = _
  induction a using Int.induction_on with
  | zero => simp [S]
  | succ n ih => exact (step _).trans ih
  | pred n ih => exact (step _).symm.trans (by simpa using ih)

/-- Ideal failure probability on the ordinary register labels. -/
def failure (q : ℕ) (φ δ : ℝ) : ℝ := ∑ y ∈ range q, missed q δ (φ - y / q)

private lemma ray_bound {M B q : ℕ} (hB : 0 < B) (hq : 0 < q) (δ : ℝ)
    (hδ : B + 1 ≤ (q : ℝ) * δ) (x : ℕ → ℝ)
    (hx : ∀ k < M, (k : ℝ) ≤ q * |x k| ∧ q * |x k| ≤ k + 1 ∧ |x k| ≤ 1 / 2) :
    ∑ k ∈ range M, missed q δ (x k) ≤ 1 / (4 * B) := by
  let v (k : ℕ) := 1 / (4 * (max B (k - 1) : ℕ) : ℝ)
  have hm (k : ℕ) (hk : k < M) : missed q δ (x k) ≤ v k - v (k + 1) := by
    obtain ⟨hlo, hhi, hhalf⟩ := hx k hk
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    by_cases h : k ≤ B
    · have hgood : Within δ (x k) := ⟨0, by
        simp only [Int.cast_zero, sub_zero]
        exact (mul_le_mul_iff_right₀ hq').mp
          (hhi.trans ((add_le_add (by exact_mod_cast h : (k : ℝ) ≤ B) (le_refl 1)).trans hδ))⟩
      simp only [missed, hgood, ↓reduceIte, v, Nat.succ_sub_one, max_eq_left h,
        max_eq_left (show k - 1 ≤ B by lia), sub_self, le_refl]
    · have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by lia)
      have hkm : (0 : ℝ) < k - 1 := by
        linarith [show (1 : ℝ) < k by exact_mod_cast (show 1 < k by lia)]
      have hx' : x k ≠ 0 := by intro H; simp [H] at hlo; lia
      have hmass : missed q δ (x k) ≤ ‖kernel q (x k)‖ ^ 2 := by
        classical
        unfold missed
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
      refine (hmass.trans (kernel_sq_le hq hx' hhalf)).trans ?_
      calc
        _ ≤ 1 / (4 * (k : ℝ) ^ 2) := by
          gcongr
        _ ≤ v k - v (k + 1) := by
          simp only [v, Nat.succ_sub_one, max_eq_right (show B ≤ k - 1 by lia),
            max_eq_right (show B ≤ k by lia), Nat.cast_sub (show 1 ≤ k by lia), Nat.cast_one]
          field_simp
          nlinarith
  have ht (n : ℕ) : ∑ k ∈ range n, (v k - v (k + 1)) = v 0 - v n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  refine (sum_le_sum fun k hk => hm k (mem_range.mp hk)).trans ?_
  rw [ht]
  simp [v]

/-- Two tails on an even register. A margin of one bin covers the fractional central bin. -/
theorem failure_le {M B : ℕ} (hM : 0 < M) (hB : 0 < B) (φ δ : ℝ)
    (hδ : B + 1 ≤ (2 * M : ℝ) * δ) : failure (2 * M) φ δ ≤ 1 / (2 * B) := by
  let q := 2 * M
  have hq : 0 < q := by dsimp [q]; positivity
  have hr : 0 < (q : ℝ) := by exact_mod_cast hq
  let c : ℤ := ⌊(q : ℝ) * φ⌋
  let g (y : ℤ) := missed q δ (φ - y / q)
  have hg (y : ℤ) : g (y + q) = g y := by
    dsimp [g]
    push_cast
    rw [show φ - ((y : ℝ) + q) / q = (φ - y / q) - 1 by field_simp; ring, missed_sub_one]
  have hcf : (c : ℝ) ≤ q * φ := Int.floor_le _
  have hcf' : (q : ℝ) * φ < c + 1 := Int.lt_floor_add_one _
  have limits (k : ℕ) (hk : k < M) : (k : ℝ) + 1 ≤ (q : ℝ) / 2 := by
    have := (show (k : ℝ) + 1 ≤ M by exact_mod_cast hk)
    simpa [q] using this
  have bound (y : ℕ → ℤ)
      (hy : ∀ k < M, (k : ℝ) ≤ |q * φ - y k| ∧ |q * φ - y k| ≤ k + 1) :
      ∑ k ∈ range M, g (y k) ≤ 1 / (4 * B) := by
    refine ray_bound hB hq δ (by simpa [q] using hδ) _ ?_
    intro k hk
    have he : (q : ℝ) * |φ - (y k : ℝ) / q| = |q * φ - y k| := by
      rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr, mul_sub,
        show (q : ℝ) * (y k / q) = y k by field_simp]
    rw [he]
    obtain ⟨h₁, h₂⟩ := hy k hk
    refine ⟨h₁, h₂, (mul_le_mul_iff_right₀ hr).mp ?_⟩
    rw [he]
    linarith [limits k hk]
  have left := bound (fun k => c - k) (fun k _ => by
    push_cast
    rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])]
    constructor <;> linarith)
  have right := bound (fun k => c + 1 + k) (fun k _ => by
    push_cast
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k])]
    constructor <;> linarith)
  change (∑ k ∈ range q, g k) ≤ _
  rw [← shift_sum g q hg (c - M + 1)]
  unfold q
  rw [two_mul, sum_range_add, ← sum_range_reflect _ M]
  have eqs (k : ℕ) (hk : k ∈ range M) : c - M + 1 + ↑(M - 1 - k) = c - k := by
    have := mem_range.mp hk
    lia
  simp only [Nat.cast_add]
  simp_rw [show ∀ k : ℕ, c - M + 1 + (M + k) = c + 1 + k by intro; ring]
  have e := sum_congr (s₁ := range M) rfl fun k hk => congrArg g (eqs k hk)
  rw [e]
  linarith [left, right, show 1 / (2 * (B : ℝ)) = 1 / (4 * B) + 1 / (4 * B) by ring]

/-- Width of one telescoping tail in bins at the requested ideal failure probability. -/
def tailBins (p : ℝ) : ℕ := ⌈1 / (2 * p)⌉₊

/-- Sufficient integer depth for the two-sided tail bound. -/
def confidenceBits (δ p : ℝ) : ℕ := bitsForSize (((tailBins p : ℝ) + 1) / δ)

lemma confidenceBits_pos {δ p : ℝ} (hd : 0 < δ) (hw : δ ≤ 1 / 2) :
    0 < confidenceBits δ p := by
  have h := le_pow_bitsForSize (((tailBins p : ℝ) + 1) / δ)
  by_contra! hz
  have he : bitsForSize (((tailBins p : ℝ) + 1) / δ) = 0 := Nat.eq_zero_of_le_zero hz
  rw [he, pow_zero, div_le_iff₀ hd] at h
  linarith [Nat.cast_nonneg (α := ℝ) (tailBins p)]

/-- At the selected integer depth the off-grid failure probability is at most `p`. -/
theorem failure_confidenceBits_le {δ p : ℝ} (hd : 0 < δ) (hw : δ ≤ 1 / 2)
    (hp : 0 < p) (φ : ℝ) : failure (2 ^ confidenceBits δ p) φ δ ≤ p := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (confidenceBits_pos (p := p) hd hw).ne'
  have hb : 0 < tailBins p := Nat.ceil_pos.mpr (by positivity)
  have hs := (div_le_iff₀ hd).mp (le_pow_bitsForSize (((tailBins p : ℝ) + 1) / δ))
  change _ ≤ (2 : ℝ) ^ confidenceBits δ p * δ at hs
  rw [hm, pow_succ'] at hs ⊢
  refine (failure_le (by positivity) hb φ δ (by exact_mod_cast hs)).trans ?_
  apply (div_le_iff₀ (by positivity)).mpr
  have h := (div_le_iff₀ (by positivity : 0 < 2 * p)).mp (Nat.le_ceil (1 / (2 * p)))
  simpa [tailBins, mul_comm, mul_assoc, mul_left_comm] using h

/-- The probability of missing the sampled eigenphase, averaged over any spectral distribution. -/
theorem spectral_failure_le {ι : Type*} [Fintype ι] (w φ : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) {δ p : ℝ}
    (hd : 0 < δ) (hδ : δ ≤ 1 / 2) (hp : 0 < p) :
    ∑ i, w i * failure (2 ^ confidenceBits δ p) (φ i) δ ≤ p := by
  calc
    _ ≤ ∑ i, w i * p := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (failure_confidenceBits_le hd hδ hp _) (hw i)
    _ = _ := by rw [← sum_mul, hs, one_mul]

/-- Affine conversion from turns to the energy of the original Hamiltonian. -/
def energy (Λ x : ℝ) : ℝ := Λ * (2 * x - 1)

/-- Inside a guarded spectral window the ordinary register representative decodes unambiguously. -/
theorem energy_error_le {Λ φ y δ : ℝ} (hΛ : 0 ≤ Λ) (hl : δ < φ) (hr : φ < 1 - δ)
    (hy₀ : 0 ≤ y) (hy₁ : y < 1) (h : Within δ (φ - y)) :
    |energy Λ φ - energy Λ y| ≤ 2 * Λ * δ := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨hk₁, hk₂⟩ := abs_le.mp hk
  have hk₀ : k = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by lia)
      linarith
    · have h' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by lia)
      linarith
  subst k
  rw [show energy Λ φ - energy Λ y = (2 * Λ) * (φ - y) by unfold energy; ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Λ)]
  exact mul_le_mul_of_nonneg_left (by simpa using hk) (by positivity)

/-- Leading continuous cost at the paper's small-failure split, before dropping its correction. -/
theorem continuous_phase_model {Λ d P : ℝ} (hd : d ≠ 0) (hp : P ≠ 0) :
    (2 * Real.pi * (Λ * (1 + 2 * P / 3) / (2 * d * (2 * P / 3)))) ^ 2 / (P / 6) =
      (27 * Real.pi ^ 2 / 2) * Λ ^ 2 * (1 + 2 * P / 3) ^ 2 / (d ^ 2 * P ^ 3) := by
  field_simp
  ring

/-- Finite uniform cubic failure scaling for the sufficient depth, including all ceilings.
Here `δ = δE / (2 λ)`, so the corresponding energy dependence is quadratic in `λ / δE`. -/
theorem confidence_rotations_le {δ P : ℝ} (hd : 0 < δ) (hw : δ ≤ 1 / 2)
    (hp : 0 < P) (hP : P ≤ 1) :
    (rotations (allocation (confidenceBits δ (2 * P / 3)) (P / 6)) : ℝ) ≤
      (864 * Real.pi ^ 2 + 12) / (δ ^ 2 * P ^ 3) := by
  let p := 2 * P / 3
  let m := confidenceBits δ p
  let x := ((tailBins p : ℝ) + 1) / δ
  let s := 1 / (δ * P)
  have hs : 1 ≤ s := (le_div_iff₀ (by positivity)).mpr (by
    linarith [mul_le_mul_of_nonneg_left hP hd.le])
  have hx : 1 < x := (lt_div_iff₀ hd).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (tailBins p)])
  have hb : (tailBins p : ℝ) ≤ 3 / (4 * P) + 1 := by
    have := Nat.ceil_lt_add_one (a := 1 / (2 * p)) (by dsimp [p]; positivity)
    calc
      _ ≤ 1 / (2 * p) + 1 := this.le
      _ = _ := by dsimp [p]; ring
  have hx' : x ≤ 3 * s := by
    apply (div_le_iff₀ hd).mpr
    calc
      _ ≤ 3 / (4 * P) + 1 + 1 := by linarith
      _ ≤ 3 / P := by field_simp; linarith
      _ = _ := by dsimp [s]; field_simp
  have hq : (2 : ℝ) ^ m ≤ 6 * s := (pow_bitsForSize_lt hx).le.trans (by linarith)
  have hm : (m : ℝ) ≤ 6 * s := (by exact_mod_cast m.lt_two_pow_self.le : (m : ℝ) ≤ 2 ^ m).trans hq
  have hsw : |2 * ((2 : ℝ) ^ m - 1)| ≤ 12 * s := by
    rw [abs_of_nonneg (by positivity [one_le_pow₀ (n := m) (by norm_num : (1 : ℝ) ≤ 2)])]
    linarith
  have hc := rotations_allocation_le (confidenceBits_pos (p := p) hd hw)
    (show 0 < P / 6 by positivity)
  change _ ≤ (Real.pi * (2 * (2 ^ m - 1))) ^ 2 / (P / 6) + 2 * m at hc
  refine hc.trans ?_
  have hs' : s ≤ s ^ 2 / P := (le_div_iff₀ hp).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hP (by linarith : 0 ≤ s),
      mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ s)])
  calc
    _ ≤ (Real.pi * (12 * s)) ^ 2 / (P / 6) + 2 * (6 * s) := by
      have hnon : 0 ≤ 2 * ((2 : ℝ) ^ m - 1) := by
        positivity [one_le_pow₀ (n := m) (by norm_num : (1 : ℝ) ≤ 2)]
      apply add_le_add _ (mul_le_mul_of_nonneg_left hm (by norm_num))
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le hnon)
        (mul_le_mul_of_nonneg_left (abs_le.mp hsw).2 Real.pi_pos.le) 2
    _ ≤ (864 * Real.pi ^ 2 + 12) * (s ^ 2 / P) := by
      linear_combination 12 * hs'
    _ = _ := by dsimp [s]; ring

end QuantumProgram.PhaseEstimation
