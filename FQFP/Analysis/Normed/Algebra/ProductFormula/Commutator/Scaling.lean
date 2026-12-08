/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.RealScalar
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Commutator.Expansion
public import FQFP.Analysis.Normed.Algebra.ProductFormula.OrderCondition
import FQFP.Analysis.Calculus.ListProd
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Commutator.Basic
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Basic

/-!
# Commutator scaling bridge

The identity `additiveKernel = Σ multiConj − multiConj` expresses the additive kernel
as a sum of conjugations (`artifacts/trotter/refs/TrotterError/rep.tex`, lines 5–12).
The order condition cancels the polynomial terms in their commutator expansions
(`artifacts/trotter/refs/TrotterError/theory.tex`, lines 251–266). Both identities apply to
the anti-Hermitian and general-operator branches of `thm:trotter_error_comm_scaling`.

The ordering-removal estimates bound the multinomial-weighted conjugation scaling by
`p! * Υ^p * αComm p H`, using the product formula's stage permutations.

## Main results

* `αCommConj_sum_le_αComm`: remove ordering restrictions from the commutator coefficient.
* `two_mul_commScaling_div_factorial_le`: normalize the coefficient in the error bounds.
* `additiveKernel_eq_commutatorRemainder_sum`: cancel polynomial terms using the order condition.
-/

@[expose] public section

open scoped RealScalar

namespace TrotterError

open NormedSpace Finset
open scoped BigOperators

variable {Υ Γ : ℕ}
variable {𝔸 : Type*} [NormedRing 𝔸]
variable (P : ProductFormulaData Υ Γ)

/-! ### The tuple of summand indices of the product formula -/

/-- The antidiagonal of multiplicity vectors with total degree `p`. -/
abbrev Antidiag (s p : ℕ) : Type := {q : Fin s → ℕ // q ∈ finAntidiagonal s p}

/-- The `j`-th non-innermost layer index of a multiplicity vector on the antidiagonal. -/
noncomputable def layerAt {n : ℕ} (p : ℕ)
    (q : Antidiag n p) (j : Fin p) : Fin n :=
  (layerIndices q.1)[j.val]'(by
    simp [layerIndices, layersOf_length, mem_finAntidiagonal.mp q.2])

/-- The stage of the `j`-th non-innermost layer. -/
noncomputable def stageOf {Υ Γ : ℕ} (p : ℕ)
    (q : Antidiag (Υ * Γ) p) (j : Fin p) : Fin Υ :=
  (layerAt p q j).divNat

variable (perm : StageOrder Υ Γ)

/-- The tuple `Fin (p + 1) → Fin Γ` realizing `adSequence (perm.summands H) q (H γ)` as
`nestedComm (H ∘ ·)`: entry `0` is `γ` (the innermost `H_γ`), and entry `j + 1` is
`π_υ(γ')` where `(υ, γ')` is the stage/summand of the `j`-th layer. -/
noncomputable def StageOrder.orderedLayers {Υ Γ : ℕ} (perm : StageOrder Υ Γ) (γ : Fin Γ) (p : ℕ)
    (q : Antidiag (Υ * Γ) p) : Fin (p + 1) → Fin Γ :=
  (expandTuple (fun i : Fin (Υ * Γ) => perm (i.divNat) (i.modNat)) q.1 γ) ∘
    Fin.cast (congrArg (· + 1) (mem_finAntidiagonal.mp q.2).symm)

/-- The `(j + 1)`-st entry of `orderedLayers` is the permuted summand of the `j`-th layer. -/
lemma StageOrder.orderedLayers_succ (γ : Fin Γ) (p : ℕ)
    (q : Antidiag (Υ * Γ) p) (j : Fin p) :
    orderedLayers perm γ p q j.succ =
      perm (stageOf p q j) ((layerAt p q j).modNat) := by
  rw [orderedLayers]
  simp only [Function.comp_apply]
  have hq : (∑ i : Fin (Υ * Γ), q.1 i) = p := mem_finAntidiagonal.mp q.2
  have ht : j.val < ∑ i : Fin (Υ * Γ), q.1 i := by
    simp [hq]
  rw [show Fin.cast (congrArg (· + 1) hq.symm) j.succ = ⟨j.val + 1, Nat.succ_lt_succ ht⟩ by
    apply Fin.ext
    simp [Fin.val_cast, Fin.val_succ]]
  rw [expandTuple_succ (fun i : Fin (Υ * Γ) => perm (i.divNat) (i.modNat)) q.1 γ j.val ht]
  simp [layerAt, stageOf, layerIndices]

/-- The entry at position `0` of `orderedLayers` is the innermost summand `γ`. -/
lemma StageOrder.orderedLayers_zero (γ : Fin Γ) (p : ℕ)
    (q : Antidiag (Υ * Γ) p) :
    orderedLayers perm γ p q 0 = γ := by
  rw [orderedLayers]
  simp only [Function.comp_apply]
  rw [show Fin.cast (congrArg (· + 1) (mem_finAntidiagonal.mp q.2).symm)
      (0 : Fin (p + 1)) = (0 : Fin (∑ i : Fin (Υ * Γ), q.1 i + 1)) by
    apply Fin.ext
    simp]
  rw [expandTuple_zero]

/-- `adSequence (perm.summands H) q (H γ)` equals the nested commutator of `H` along the
tuple `orderedLayers`. -/
lemma StageOrder.adSequence_orderedSummands_eq_nestedComm
    [Algebra ℝ 𝔸]
    (H : Fin Γ → 𝔸) (γ : Fin Γ) (p : ℕ) (q : Antidiag (Υ * Γ) p) :
    adSequence (perm.summands H) q.1 (H γ) = nestedComm (H ∘ orderedLayers perm γ p q) := by
  calc
    adSequence (perm.summands H) q.1 (H γ)
        = nestedComm (expandTuple (perm.summands H) q.1 (H γ)) :=
            adSequence_eq_nestedComm_expandTuple (perm.summands H) q.1 (H γ)
    _ = nestedComm (expandTuple
        (H ∘ fun i : Fin (Υ * Γ) => perm (i.divNat) (i.modNat)) q.1 (H γ)) := rfl
    _ = nestedComm (H ∘ expandTuple
        (fun i : Fin (Υ * Γ) => perm (i.divNat) (i.modNat)) q.1 γ) := by
            rw [expandTuple_nat H (fun i : Fin (Υ * Γ) => perm (i.divNat) (i.modNat)) q.1 γ]
    _ = nestedComm (H ∘ orderedLayers perm γ p q) := by
            rw [orderedLayers]
            change nestedComm
              (H ∘ expandTuple (fun i : Fin (Υ * Γ) => perm (i.divNat) (i.modNat)) q.1 γ) =
              nestedComm ((H ∘ expandTuple
                (fun i : Fin (Υ * Γ) => perm (i.divNat) (i.modNat)) q.1 γ) ∘
                Fin.cast (congrArg (· + 1) (mem_finAntidiagonal.mp q.2).symm))
            rw [← nestedComm_cast (mem_finAntidiagonal.mp q.2).symm]

/-- The layer index is determined by the tuple and the stage assignment. -/
lemma StageOrder.layerAt_eq_of_orderedLayers_stageOf (γ : Fin Γ) (p : ℕ)
    (q : Antidiag (Υ * Γ) p) (j : Fin p) :
    layerAt p q j =
      finProdFinEquiv
        (stageOf p q j, (perm (stageOf p q j)).symm (orderedLayers perm γ p q j.succ)) := by
  rw [orderedLayers_succ perm γ p q j]
  have hs : (perm (stageOf p q j)).symm (perm (stageOf p q j) ((layerAt p q j).modNat)) =
      (layerAt p q j).modNat :=
    Equiv.symm_apply_apply (perm (stageOf p q j)) ((layerAt p q j).modNat)
  rw [hs, stageOf, show finProdFinEquiv ((layerAt p q j).divNat, (layerAt p q j).modNat) =
      layerAt p q j by
    simpa [finProdFinEquiv_symm_apply] using (finProdFinEquiv.apply_symm_apply (layerAt p q j))]

/-- The expanded sequence of layer indices determines all multiplicities. -/
lemma layerAt_injective (s q : ℕ) :
    Function.Injective (layerAt (n := s) q) := by
  intro a b hab
  apply Subtype.ext
  funext i
  rw [← layersOf_count a.val i, ← layersOf_count b.val i]
  congr 1
  apply List.ext_getElem
  · simp [layersOf_length, mem_finAntidiagonal.mp a.property, mem_finAntidiagonal.mp b.property]
  · intro j hj _
    have hj' : j < q := by simpa [layersOf_length, mem_finAntidiagonal.mp a.property] using hj
    exact congrFun hab ⟨j, hj'⟩

/-- On the antidiagonal, `q ↦ (orderedLayers q, stageOf q)` is injective. -/
lemma StageOrder.orderedLayers_stageOf_injective (γ : Fin Γ) (p : ℕ) :
    Function.Injective
      (fun q : Antidiag (Υ * Γ) p => (orderedLayers perm γ p q, stageOf p q)) := by
  intro q₁ q₂ h
  have hOL : orderedLayers perm γ p q₁ = orderedLayers perm γ p q₂ := congrArg Prod.fst h
  have hS : stageOf p q₁ = stageOf p q₂ := congrArg Prod.snd h
  apply layerAt_injective (Υ * Γ) p
  funext j
  rw [layerAt_eq_of_orderedLayers_stageOf perm γ p q₁ j,
    layerAt_eq_of_orderedLayers_stageOf perm γ p q₂ j, congrFun hS j, congrFun hOL j.succ]

/-- For a fixed target tuple `γ'`, at most `Υ^p` multiplicity vectors `q` have
`orderedLayers q = γ'`. -/
lemma StageOrder.fiber_card_le (γ : Fin Γ) (p : ℕ)
    (γ' : Fin (p + 1) → Fin Γ) :
    (univ.filter (fun q : Antidiag (Υ * Γ) p => orderedLayers perm γ p q = γ')).card ≤
      (Υ : ℕ) ^ p := by
  let s : Finset (Antidiag (Υ * Γ) p) :=
    univ.filter (fun q => orderedLayers perm γ p q = γ')
  have hinj : Set.InjOn (fun q : Antidiag (Υ * Γ) p => stageOf p q)
      (↑s : Set (Antidiag (Υ * Γ) p)) := by
    intro q₁ hq₁ q₂ hq₂ hstage
    have hOL₁ : orderedLayers perm γ p q₁ = γ' := (mem_filter.mp hq₁).2
    have hOL₂ : orderedLayers perm γ p q₂ = γ' := (mem_filter.mp hq₂).2
    exact orderedLayers_stageOf_injective perm γ p (Prod.ext (hOL₁.trans hOL₂.symm) hstage)
  have hcard : s.card ≤ (univ : Finset (Fin p → Fin Υ)).card := by
    refine card_le_card_of_injOn (fun q => stageOf p q) ?_ hinj
    intro q hq
    simp
  calc
    s.card ≤ (univ : Finset (Fin p → Fin Υ)).card := hcard
    _ = (Υ : ℕ) ^ p := by
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-! ### The ordering-removal bound -/

/-- The multinomial-weighted `α_comm` is bounded by `p!` times the unweighted sum of the norms. -/
lemma αCommConj_le_mul_sum [Algebra ℝ 𝔸] {s : ℕ} (A : Fin s → 𝔸) (B : 𝔸)
    (p : ℕ) :
    αCommConj A B p ≤
      (Nat.factorial p : ℝ) * ∑ q ∈ finAntidiagonal s p, ‖adSequence A q B‖ := by
  rw [αCommConj, mul_sum]
  refine sum_le_sum (fun q hq => ?_)
  have hsum : (∑ i : Fin s, q i) = p := mem_finAntidiagonal.mp hq
  have hle : (Nat.multinomial (univ : Finset (Fin s)) q : ℝ) ≤ (Nat.factorial p : ℝ) := by
    have hnat : Nat.multinomial (univ : Finset (Fin s)) q ≤ Nat.factorial p := by
      simpa [hsum] using multinomial_le_factorial (univ : Finset (Fin s)) q
    exact_mod_cast hnat
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- For each `γ`, the sum over all `q` of the nested-commutator norms is bounded by
`Υ^p · Σ_{γ' : γ'⟨0⟩=γ} ‖nestedComm (H ∘ γ')‖` (the paper's rep.tex:135–137). -/
lemma StageOrder.sum_adSequence_norm_le
    [Algebra ℝ 𝔸]
    (H : Fin Γ → 𝔸) (γ : Fin Γ) (p : ℕ) :
    (∑ q ∈ finAntidiagonal (Υ * Γ) p, ‖adSequence (perm.summands H) q (H γ)‖) ≤
      (Υ : ℝ) ^ p *
        (∑ γ' ∈ univ.filter (fun γ' : Fin (p + 1) → Fin Γ => γ' 0 = γ),
          ‖nestedComm (H ∘ γ')‖) := by
  let g : Antidiag (Υ * Γ) p → Fin (p + 1) → Fin Γ := orderedLayers perm γ p
  let A : Finset (Antidiag (Υ * Γ) p) := (finAntidiagonal (Υ * Γ) p).attach
  let t : Finset (Fin (p + 1) → Fin Γ) := univ.filter (fun γ' => γ' 0 = γ)
  calc
    (∑ q ∈ finAntidiagonal (Υ * Γ) p, ‖adSequence (perm.summands H) q (H γ)‖)
        = ∑ q ∈ A, ‖nestedComm (H ∘ g q)‖ := by
            rw [← sum_attach]
            refine sum_congr rfl (fun q hq => ?_)
            rw [adSequence_orderedSummands_eq_nestedComm]
    _ = ∑ γ' ∈ t, ∑ q ∈ A with g q = γ', ‖nestedComm (H ∘ g q)‖ := by
            rw [sum_fiberwise_of_maps_to (fun q hq => by simp [g, t, orderedLayers_zero])]
    _ = ∑ γ' ∈ t, ∑ q ∈ A with g q = γ', ‖nestedComm (H ∘ γ')‖ := by
            refine sum_congr rfl (fun γ' hγ' => ?_)
            refine sum_congr rfl (fun q hq => ?_)
            rw [(mem_filter.mp hq).2]
    _ ≤ ∑ γ' ∈ t, (Υ : ℝ) ^ p * ‖nestedComm (H ∘ γ')‖ := by
            refine sum_le_sum (fun γ' hγ' => ?_)
            have hcard : (A.filter (fun q => g q = γ')).card ≤ (Υ : ℕ) ^ p := by
              simpa [A, g] using fiber_card_le perm γ p γ'
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (norm_nonneg _)
    _ = (Υ : ℝ) ^ p * (∑ γ' ∈ t, ‖nestedComm (H ∘ γ')‖) := by
            rw [mul_sum]

/-- The sum over innermost summands of the conjugation `α_comm` is at most
`p! · Υ^p · α~_comm`. Each multinomial coefficient is at most `p!`, and each
nested-commutator pattern occurs in at most `Υ^p` stage placements.
This is ordering removal in rep.tex:129-139. -/
theorem StageOrder.αCommConj_sum_le_αComm
    [Algebra ℝ 𝔸]
    (H : Fin Γ → 𝔸) (p : ℕ) :
    (∑ γ : Fin Γ, αCommConj (perm.summands H) (H γ) p) ≤
      (Nat.factorial p : ℝ) * (Υ : ℝ) ^ p * αComm p H := by
  have hfiber :
      (∑ γ : Fin Γ, ∑ γ' ∈ univ.filter (fun γ' : Fin (p + 1) → Fin Γ => γ' 0 = γ),
          ‖nestedComm (H ∘ γ')‖) = ∑ γ' : Fin (p + 1) → Fin Γ, ‖nestedComm (H ∘ γ')‖ := by
    simpa using (sum_fiberwise (univ : Finset (Fin (p + 1) → Fin Γ))
      (fun γ' : Fin (p + 1) → Fin Γ => γ' 0)
      (fun γ' : Fin (p + 1) → Fin Γ => ‖nestedComm (H ∘ γ')‖))
  calc
    (∑ γ : Fin Γ, αCommConj (perm.summands H) (H γ) p)
        ≤ ∑ γ : Fin Γ, (Nat.factorial p : ℝ) *
            (∑ q ∈ finAntidiagonal (Υ * Γ) p,
              ‖adSequence (perm.summands H) q (H γ)‖) := sum_le_sum
              (fun γ hγ => αCommConj_le_mul_sum (perm.summands H) (H γ) p)
    _ = (Nat.factorial p : ℝ) * ∑ γ : Fin Γ,
            (∑ q ∈ finAntidiagonal (Υ * Γ) p,
              ‖adSequence (perm.summands H) q (H γ)‖) := by rw [mul_sum]
    _ ≤ (Nat.factorial p : ℝ) * ∑ γ : Fin Γ,
            ((Υ : ℝ) ^ p *
              (∑ γ' ∈ univ.filter (fun γ' : Fin (p + 1) → Fin Γ => γ' 0 = γ),
                ‖nestedComm (H ∘ γ')‖)) := mul_le_mul_of_nonneg_left
              (sum_le_sum (fun γ hγ => sum_adSequence_norm_le perm H γ p))
              (Nat.cast_nonneg _)
    _ = (Nat.factorial p : ℝ) * ((Υ : ℝ) ^ p *
          (∑ γ : Fin Γ,
            (∑ γ' ∈ univ.filter (fun γ' : Fin (p + 1) → Fin Γ => γ' 0 = γ),
              ‖nestedComm (H ∘ γ')‖))) := by rw [← mul_sum]
    _ = (Nat.factorial p : ℝ) * (Υ : ℝ) ^ p *
          (∑ γ : Fin Γ,
            (∑ γ' ∈ univ.filter (fun γ' : Fin (p + 1) → Fin Γ => γ' 0 = γ),
              ‖nestedComm (H ∘ γ')‖)) := by ring
    _ = (Nat.factorial p : ℝ) * (Υ : ℝ) ^ p *
          (∑ γ' : Fin (p + 1) → Fin Γ, ‖nestedComm (H ∘ γ')‖) := by rw [hfiber]
    _ = (Nat.factorial p : ℝ) * (Υ : ℝ) ^ p * αComm p H := by rw [αComm]

/-- The tuple `Fin (p + 1) → Fin Γ` realizing `adSequence (orderedSummands P H) q (H γ)` as
`nestedComm (H ∘ ·)`: entry `0` is `γ` (the innermost `H_γ`), and entry `j + 1` is
`π_υ(γ')` where `(υ, γ')` is the stage/summand of the `j`-th layer. -/
noncomputable def orderedLayers {Υ Γ : ℕ} (P : ProductFormulaData Υ Γ) (γ : Fin Γ) (p : ℕ)
    (q : Antidiag (Υ * Γ) p) : Fin (p + 1) → Fin Γ :=
  StageOrder.orderedLayers P.perm γ p q

/-- The `(j + 1)`-st entry of `orderedLayers` is the permuted summand of the `j`-th layer. -/
lemma orderedLayers_succ (γ : Fin Γ) (p : ℕ)
    (q : Antidiag (Υ * Γ) p) (j : Fin p) :
    orderedLayers P γ p q j.succ =
      P.perm (stageOf p q j) ((layerAt p q j).modNat) :=
  StageOrder.orderedLayers_succ P.perm γ p q j

/-- The entry at position `0` of `orderedLayers` is the innermost summand `γ`. -/
lemma orderedLayers_zero (γ : Fin Γ) (p : ℕ)
    (q : Antidiag (Υ * Γ) p) :
    orderedLayers P γ p q 0 = γ :=
  StageOrder.orderedLayers_zero P.perm γ p q

/-- `adSequence (orderedSummands P H) q (H γ)` equals the nested commutator of `H` along the
tuple `orderedLayers`. -/
lemma adSequence_orderedSummands_eq_nestedComm
    [Algebra ℝ 𝔸]
    (H : Fin Γ → 𝔸) (γ : Fin Γ) (p : ℕ) (q : Antidiag (Υ * Γ) p) :
    adSequence (orderedSummands P H) q.1 (H γ) = nestedComm (H ∘ orderedLayers P γ p q) :=
  StageOrder.adSequence_orderedSummands_eq_nestedComm P.perm H γ p q

/-- The layer index is determined by the tuple and the stage assignment. -/
lemma layerAt_eq_of_orderedLayers_stageOf (γ : Fin Γ) (p : ℕ)
    (q : Antidiag (Υ * Γ) p) (j : Fin p) :
    layerAt p q j =
      finProdFinEquiv
        (stageOf p q j, (P.perm (stageOf p q j)).symm (orderedLayers P γ p q j.succ)) :=
  StageOrder.layerAt_eq_of_orderedLayers_stageOf P.perm γ p q j

/-- On the antidiagonal, `q ↦ (orderedLayers q, stageOf q)` is injective. -/
lemma orderedLayers_stageOf_injective (γ : Fin Γ) (p : ℕ) :
    Function.Injective
      (fun q : Antidiag (Υ * Γ) p => (orderedLayers P γ p q, stageOf p q)) :=
  StageOrder.orderedLayers_stageOf_injective P.perm γ p

/-- For a fixed target tuple `γ'`, at most `Υ^p` multiplicity vectors `q` have
`orderedLayers q = γ'`. -/
lemma fiber_card_le (γ : Fin Γ) (p : ℕ)
    (γ' : Fin (p + 1) → Fin Γ) :
    (univ.filter (fun q : Antidiag (Υ * Γ) p => orderedLayers P γ p q = γ')).card ≤
      (Υ : ℕ) ^ p :=
  StageOrder.fiber_card_le P.perm γ p γ'

/-- For each `γ`, the sum over all `q` of the nested-commutator norms is bounded by
`Υ^p · Σ_{γ' : γ'⟨0⟩=γ} ‖nestedComm (H ∘ γ')‖` (the paper's rep.tex:135–137). -/
lemma sum_adSequence_norm_le
    [Algebra ℝ 𝔸]
    (H : Fin Γ → 𝔸) (γ : Fin Γ) (p : ℕ) :
    (∑ q ∈ finAntidiagonal (Υ * Γ) p, ‖adSequence (orderedSummands P H) q (H γ)‖) ≤
      (Υ : ℝ) ^ p *
        (∑ γ' ∈ univ.filter (fun γ' : Fin (p + 1) → Fin Γ => γ' 0 = γ),
          ‖nestedComm (H ∘ γ')‖) :=
  StageOrder.sum_adSequence_norm_le P.perm H γ p

/-- The sum over innermost summands of the conjugation `α_comm` is at most
`p! · Υ^p · α~_comm`. Each multinomial coefficient is at most `p!`, and each
nested-commutator pattern occurs in at most `Υ^p` stage placements.
This is ordering removal in rep.tex:129-139. -/
theorem αCommConj_sum_le_αComm
    [Algebra ℝ 𝔸]
    (H : Fin Γ → 𝔸) (p : ℕ) :
    (∑ γ : Fin Γ, αCommConj (orderedSummands P H) (H γ) p) ≤
      (Nat.factorial p : ℝ) * (Υ : ℝ) ^ p * αComm p H :=
  StageOrder.αCommConj_sum_le_αComm P.perm H p

/-- Ordering removal applied to the stage permutations in multiplication order. -/
lemma sum_αCommConj_orderedSummandsEval_le
    [Algebra ℝ 𝔸] (H : Fin Γ → 𝔸) (p : ℕ) :
    (∑ γ : Fin Γ, αCommConj (orderedSummandsEval P H) (H γ) p) ≤
      (Nat.factorial p : ℝ) * (Υ : ℝ) ^ p * αComm p H :=
  StageOrder.αCommConj_sum_le_αComm (StageOrder.inEvalOrder P.perm) H p

/-- The commuting-scaling coefficient `2 Υ Σ_γ α_γ / p!` is bounded by `2 Υ^{p+1} α~_comm`
(rep.tex:96-113): the last algebraic step shared by all four commuting-scaling bounds. -/
lemma two_mul_commScaling_div_factorial_le
    [Algebra ℝ 𝔸] (H : Fin Γ → 𝔸) (p : ℕ) :
    (2 * (Υ : ℝ) * (∑ γ : Fin Γ, αCommConj (orderedSummandsEval P H) (H γ) p)) /
        (Nat.factorial p : ℝ) ≤ 2 * (Υ : ℝ) ^ (p + 1) * αComm p H := by
  have h := sum_αCommConj_orderedSummandsEval_le P H p
  have hpf : 0 < (Nat.factorial p : ℝ) := by positivity
  rw [pow_succ, div_le_iff₀ hpf]
  nlinarith

end TrotterError

namespace TrotterError

open NormedSpace Asymptotics Finset
open TrotterError.List
open ProductFormulaData
open scoped Topology BigOperators algebraMap

variable {Υ Γ : ℕ}
variable {𝔸 : Type*} [NormedRing 𝔸]
variable (P : ProductFormulaData Υ Γ)

/-! ### M5 bridge: `additiveKernel` is a sum of `multiConj` at `-τ` -/

/-- A `multiConj` whose `A` sequence is `gen ∘ l.get` equals the `List.prod`-form
`(l.reverse.map (exp (τ • gen ·))).prod * B * (l.map (exp (-τ • gen ·))).prod`. -/
lemma multiConj_ofFn_get [NormedAlgebra ℝ 𝔸] {ι : Type*}
    (l : List ι) (gen : ι → 𝔸) (B : 𝔸) (τ : ℝ) :
    multiConj (fun k : Fin l.length => gen (l.get k)) B τ =
      (l.reverse.map (fun j => exp (τ • gen j))).prod * B *
        (l.map (fun j => exp (-τ • gen j))).prod := by
  unfold multiConj
  simp only [List.get_eq_getElem]
  rw [List.ofFn_getElem_eq_map l (fun j => exp (τ • gen j)),
    List.ofFn_getElem_eq_map l (fun j => exp (-τ • gen j)), List.map_reverse]

/-- Each additive-kernel summand is the `multiConj` of its suffix generators at `-τ`
(rep.tex:9, the `(υ,γ)`-th term of `𝒯`). -/
lemma additiveKernel_summand_eq_multiConj
    [NormedAlgebra ℝ 𝔸] (H : Fin Γ → 𝔸) (i : Fin Υ × Fin Γ) (τ : ℝ) :
    invStrictSuffixFactorProd P H i τ * P.generator H i * strictSuffixFactorProd P H i τ
      = multiConj (suffixGenerators P H i) (P.generator H i) (-τ) := by
  unfold invStrictSuffixFactorProd strictSuffixFactorProd factorProdOver suffixGenerators
  rw [multiConj_ofFn_get ((evalIndexList Υ Γ).drop ((evalIndexList Υ Γ).idxOf i + 1))
    (fun j => P.generator H j) (P.generator H i) (-τ)]
  simp [ProductFormulaData.evalFactor]

/-- The full-product term of `additiveKernel` is the `multiConj` of all generators at `-τ`
(rep.tex:10). -/
lemma additiveKernel_full_eq_multiConj
    [NormedAlgebra ℝ 𝔸] (H : Fin Γ → 𝔸) (τ : ℝ) :
    factorProdOver P H (-τ) ((evalIndexList Υ Γ).reverse) * (∑ γ : Fin Γ, H γ) *
        factorProdOver P H τ (evalIndexList Υ Γ)
      = multiConj (orderedGenerators P H) (∑ γ : Fin Γ, H γ) (-τ) := by
  unfold factorProdOver orderedGenerators
  rw [multiConj_ofFn_get (evalIndexList Υ Γ) (fun j => P.generator H j) (∑ γ : Fin Γ, H γ) (-τ)]
  simp [ProductFormulaData.evalFactor]

/-- `additiveKernel P H τ = Σ_i multiConj A_i (gen_i) (-τ) − multiConj A_all (ΣH) (-τ)`
(rep.tex:5-12, the bridge to the commutator expansion). -/
lemma additiveKernel_eq_sum_multiConj
    [NormedAlgebra ℝ 𝔸] (H : Fin Γ → 𝔸) (τ : ℝ) :
    additiveKernel P H τ =
      (∑ i : Fin Υ × Fin Γ,
        multiConj (suffixGenerators P H i) (P.generator H i) (-τ))
        - multiConj (orderedGenerators P H) (∑ γ : Fin Γ, H γ) (-τ) := by
  unfold additiveKernel
  congr 1
  · apply sum_congr rfl
    intro i _
    exact additiveKernel_summand_eq_multiConj P H i τ
  · exact additiveKernel_full_eq_multiConj P H τ

/-! ### R2: order-condition cancellation -/

/-- The commutator remainder `𝒞(τ)` is `O(τ^p)` as `τ → 0` (the exponential factor tends to
`1`). -/
lemma commutatorRemainder_isBigO {s} [NormedAlgebra ℚ 𝔸]
    [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] (A : Fin s → 𝔸) (B : 𝔸) (p : ℕ) :
    (fun τ : ℝ => ‖commutatorRemainder A B p τ‖) =O[𝓝 (0 : ℝ)] (fun τ : ℝ => τ ^ p) := by
  let g : ℝ → ℝ := fun τ => αCommConj A B p * |τ| ^ p / (Nat.factorial p : ℝ) *
    Real.exp (2 * |τ| * ∑ i : Fin s, ‖A i‖)
  have hle : (fun τ : ℝ => ‖commutatorRemainder A B p τ‖) =O[𝓝 (0 : ℝ)] g := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards with τ
    have hg_nonneg : 0 ≤ g τ := mul_nonneg
      (div_nonneg (mul_nonneg (αCommConj_nonneg A B p)
        (pow_nonneg (abs_nonneg τ) p)) (Nat.cast_nonneg _)) (le_of_lt (Real.exp_pos _))
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hg_nonneg, one_mul]
    simpa [g] using norm_commutatorRemainder_le A B p τ
  have hpow : (fun τ : ℝ => |τ| ^ p) =O[𝓝 (0 : ℝ)] (fun τ : ℝ => τ ^ p) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards with τ
    rw [one_mul]
    exact le_of_eq (by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg τ) p), Real.norm_eq_abs (τ ^ p),
        abs_pow τ p])
  have hexp : (fun τ : ℝ => Real.exp (2 * |τ| * ∑ i : Fin s, ‖A i‖)) =O[𝓝 (0 : ℝ)]
      (fun _ => (1 : ℝ)) := by
    simpa [Real.norm_eq_abs] using
      (isBigO_norm_one_of_continuous (F := fun τ : ℝ => Real.exp (2 * |τ| * ∑ i : Fin s, ‖A i‖))
        (by fun_prop))
  have hg : g =O[𝓝 (0 : ℝ)] (fun τ : ℝ => τ ^ p) := by
    have hprod : (fun τ : ℝ => |τ| ^ p * Real.exp (2 * |τ| * ∑ i : Fin s, ‖A i‖))
        =O[𝓝 (0 : ℝ)] (fun τ : ℝ => τ ^ p * (1 : ℝ)) := hpow.mul hexp
    have hprod' : (fun τ : ℝ => |τ| ^ p * Real.exp (2 * |τ| * ∑ i : Fin s, ‖A i‖))
        =O[𝓝 (0 : ℝ)] (fun τ : ℝ => τ ^ p) :=
      hprod.congr_right (fun τ => by simp)
    exact (hprod'.const_mul_left (αCommConj A B p / (Nat.factorial p : ℝ))).congr_left
      (fun τ => by ring)
  exact hle.trans hg

/-- Coefficient of `(-τ)^q` in the additive kernel, before taking operator norms. -/
noncomputable def additiveKernelCoeff [NormedAlgebra ℝ 𝔸] (H : Fin Γ → 𝔸) (q : ℕ) : 𝔸 :=
  (∑ i : Fin Υ × Fin Γ, conjCoeff (suffixGenerators P H i) (P.generator H i) q)
    - conjCoeff (orderedGenerators P H) (∑ γ, H γ) q

/-- Integral remainder of the additive kernel, with the original conjugations in place. -/
noncomputable def additiveKernelRemainder [NormedAlgebra ℝ 𝔸] (H : Fin Γ → 𝔸)
    (m : ℕ) (τ : ℝ) : 𝔸 :=
  (∑ i : Fin Υ × Fin Γ, commutatorRemainder (suffixGenerators P H i) (P.generator H i) m (-τ))
    - commutatorRemainder (orderedGenerators P H) (∑ γ, H γ) m (-τ)

/-- Finite expansion of the additive kernel at an arbitrary positive truncation degree. -/
theorem additiveKernel_expansion [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (H : Fin Γ → 𝔸) {m : ℕ} (hm : 1 ≤ m) (τ : ℝ) :
    additiveKernel P H τ = (∑ q ∈ range m, (-τ) ^ q • additiveKernelCoeff P H q) +
      additiveKernelRemainder P H m τ := by
  cases ‹NormedAlgebra ℝ 𝔸› using NormedAlgebra.real_induction
  have sm (r : ℝ) (x : 𝔸) : r • x = x * (r : 𝔸) :=
    (Algebra.smul_def r x).trans (Algebra.commutes r x)
  rw [additiveKernel_eq_sum_multiConj]
  simp only [commutatorExpansion_conj _ _ m _ hm, sum_add_distrib, additiveKernelCoeff,
    sm, map_pow, sub_mul, sum_mul, sum_sub_distrib,
    additiveKernelRemainder]
  rw [sum_comm (s := univ) (t := range m)]
  abel

/-- The order condition annihilates each coefficient strictly below the order. -/
theorem additiveKernelCoeff_eq_zero_of_lt [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]
    (H : Fin Γ → 𝔸) {p : ℕ} (hp : 1 ≤ p) (h_order : P.IsOrderOf p H) {q : ℕ} (hq : q < p) :
    additiveKernelCoeff P H q = 0 := by
  cases ‹NormedAlgebra ℝ 𝔸› using NormedAlgebra.real_induction
  let T := additiveKernelCoeff P H
  let poly : ℝ → 𝔸 := fun σ => ∑ j ∈ range p, T j * (σ ^ j : 𝔸)
  let remSum : ℝ → 𝔸 := fun σ =>
    ∑ i : Fin Υ × Fin Γ, commutatorRemainder (suffixGenerators P H i) (P.generator H i) p σ
  let remAll : ℝ → 𝔸 := fun σ =>
    commutatorRemainder (orderedGenerators P H) (∑ γ : Fin Γ, H γ) p σ
  have h_expand (τ : ℝ) : additiveKernel P H τ = poly (-τ) + remSum (-τ) - remAll (-τ) := by
    rw [additiveKernel_expansion P H hp, additiveKernelRemainder, add_sub_assoc]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [Algebra.smul_def, Algebra.commutes, map_pow]
  have hkernel : additiveKernel P H =O[𝓝 (0 : ℝ)] (fun τ : ℝ => τ ^ p) :=
    ((errorOrderCond_additive_iff P p H).mp h_order).of_norm_left
  have hrem_i (i : Fin Υ × Fin Γ) :
      (fun τ : ℝ => commutatorRemainder (suffixGenerators P H i) (P.generator H i) p (-τ))
        =O[𝓝 (0 : ℝ)] (fun τ : ℝ => τ ^ p) :=
    isBigO_comp_neg_pow_iff.mpr
      (commutatorRemainder_isBigO (suffixGenerators P H i) (P.generator H i) p).of_norm_left
  have hremSum : (fun τ : ℝ => remSum (-τ)) =O[𝓝 (0 : ℝ)] (fun τ : ℝ => τ ^ p) := by
    simpa only [remSum, Finset.sum_fn] using
      IsBigO.sum (s := (univ : Finset (Fin Υ × Fin Γ))) (fun i _ => hrem_i i)
  have hremAll : (fun τ : ℝ => remAll (-τ))
      =O[𝓝 (0 : ℝ)] (fun τ : ℝ => τ ^ p) :=
    isBigO_comp_neg_pow_iff.mpr
      (commutatorRemainder_isBigO (orderedGenerators P H) (∑ γ : Fin Γ, H γ) p).of_norm_left
  have hpoly_neg : (fun τ : ℝ => poly (-τ)) =O[𝓝 (0 : ℝ)] (fun τ : ℝ => τ ^ p) := by
    refine ((hkernel.sub hremSum).add hremAll).congr_left fun τ => ?_
    rw [h_expand τ]
    abel
  exact (polynomial_isBigO_iff_coeffs_zero p T).mp
    (isBigO_comp_neg_pow_iff.mp hpoly_neg).norm_left q hq

/-- `thm:trotter_error_order_cond` cancellation step (theory.tex:258-264): under the order condition
`P.IsOrderOf p H`, the additive kernel is exactly the difference of the commutator remainders. -/
lemma additiveKernel_eq_commutatorRemainder_sum
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]
    (H : Fin Γ → 𝔸) (p : ℕ) (hp : 1 ≤ p) (h_order : P.IsOrderOf p H) (τ : ℝ) :
    additiveKernel P H τ =
      (∑ i : Fin Υ × Fin Γ,
        commutatorRemainder (suffixGenerators P H i) (P.generator H i) p (-τ))
        - commutatorRemainder (orderedGenerators P H) (∑ γ, H γ) p (-τ) := by
  rw [additiveKernel_expansion P H hp]
  have hz : ∑ q ∈ range p, (-τ) ^ q • additiveKernelCoeff P H q = 0 :=
    sum_eq_zero fun q hq ↦ by
      rw [additiveKernelCoeff_eq_zero_of_lt P H hp h_order (mem_range.mp hq), smul_zero]
  rw [hz, zero_add]
  rfl

end TrotterError
