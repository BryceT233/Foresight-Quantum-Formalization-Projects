/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/ErrorCorrectionDiscretization.lean: simultaneous correction
of an error family and closure under linear combinations.
AxQM/Postulates/API/QuantumErrorCorrection.lean: the compressed error products.
Here the code is specified by its encoding isometry.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Operator
public import FQFP.Analysis.InnerProductSpace.GramFamily

/-!
# Error families on a quantum code

An isometry `V` encodes a logical system in a physical one. A recovery family
corrects a set of errors if each pair of a recovery branch and an error acts
as a scalar on the encoded vectors. The scalar is independent of the logical
input. No completeness assumption is needed to pass to the span of the errors.
-/

@[expose] public section

open CategoryTheory DaggerCategory
open scoped ComplexConjugate

namespace Qudit

variable {L H : Qudit} {ι κ τ : Type*}

/-- Each recovered error acts as a scalar on the code. A single recovery family
must work for all errors simultaneously. -/
def CorrectsErrors (V : L ⟶ H) (E : ι → Operator H) (R : κ → Operator H) : Prop :=
  ∀ k i, ∃ c : ℂ, R k ∘ₗ E i ∘ₗ V.hom = c • V.hom

/-- The Knill–Laflamme condition. Each pairwise error product compresses to a
scalar operator on the logical system. The errors need not form a channel. -/
def KnillLaflamme (V : L ⟶ H) (E : ι → Operator H) : Prop :=
  ∀ i j, ∃ c : ℂ, (E i ∘ₗ V.hom).adjoint ∘ₗ (E j ∘ₗ V.hom) = c • LinearMap.id

variable {V : L ⟶ H} {E : ι → Operator H} {R : κ → Operator H}

/-- A fixed recovery corrects any family drawn from the complex span of the errors. -/
theorem CorrectsErrors.of_mem_span (h : CorrectsErrors V E R) {F : τ → Operator H}
    (hF : ∀ j, F j ∈ Submodule.span ℂ (Set.range E)) : CorrectsErrors V F R := by
  intro k j
  have hj := hF j
  generalize F j = A at hj ⊢
  induction hj using Submodule.span_induction with
  | mem e he =>
    obtain ⟨i, rfl⟩ := he
    exact h k i
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [LinearMap.add_comp, LinearMap.comp_add, ha, hb, add_smul]⟩
  | smul a x _ hx =>
    obtain ⟨b, hb⟩ := hx
    exact ⟨a * b, by rw [LinearMap.smul_comp, LinearMap.comp_smul, hb, smul_smul]⟩

/-- The number of recombined errors and their coefficients may be chosen freely. -/
theorem CorrectsErrors.linearCombination [Fintype ι] (h : CorrectsErrors V E R)
    (u : τ → ι → ℂ) : CorrectsErrors V (fun j => ∑ i, u j i • E i) R :=
  h.of_mem_span fun _ => Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- The same branch equations on the physical space, with the code projector
`V V†` in place of the encoding isometry. -/
theorem correctsErrors_iff_projector (V : L ⟶ H) [IsIsometry V]
    (E : ι → Operator H) (R : κ → Operator H) :
    CorrectsErrors V E R ↔
      let P := V.hom ∘ₗ V.hom.adjoint
      ∀ k i, ∃ c : ℂ, R k ∘ₗ E i ∘ₗ P = c • P := by
  constructor
  · intro h P k i
    obtain ⟨c, hc⟩ := h k i
    refine ⟨c, ?_⟩
    simpa only [P, LinearMap.comp_assoc, LinearMap.smul_comp] using
      congrArg (· ∘ₗ V.hom.adjoint) hc
  · intro h k i
    obtain ⟨c, hc⟩ := h k i
    refine ⟨c, ?_⟩
    simpa only [LinearMap.comp_assoc, LinearMap.smul_comp,
      hom_adjoint_comp_of_isIsometry, LinearMap.comp_id] using congrArg (· ∘ₗ V.hom) hc

/-- The error images have the same logical inner products up to a scalar that
depends only on the two error labels. -/
theorem knillLaflamme_iff_inner (V : L ⟶ H) (E : ι → Operator H) :
    KnillLaflamme V E ↔ ∀ i j, ∃ c : ℂ, ∀ x y : L.state,
      inner ℂ (E i (V.hom x)) (E j (V.hom y)) = c * inner ℂ x y := by
  have he (i j : ι) (x y : L.state) :
      inner ℂ (E i (V.hom x)) (E j (V.hom y)) =
        inner ℂ x (((E i ∘ₗ V.hom).adjoint ∘ₗ (E j ∘ₗ V.hom)) y) := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    rfl
  constructor
  · intro h i j
    obtain ⟨c, hc⟩ := h i j
    exact ⟨c, fun x y => by rw [he, hc, LinearMap.smul_apply, inner_smul_right]; rfl⟩
  · intro h i j
    obtain ⟨c, hc⟩ := h i j
    refine ⟨c, LinearMap.ext fun y => ext_inner_left ℂ fun x => ?_⟩
    rw [← he, hc, LinearMap.smul_apply, inner_smul_right]
    rfl

/-- A trace-preserving recovery supplies the Knill–Laflamme coefficients as
the Gram entries of its branch amplitudes. -/
theorem CorrectsErrors.knillLaflamme [Fintype κ] [IsIsometry V] (h : CorrectsErrors V E R)
    (hn : ∑ k, (R k).adjoint ∘ₗ R k = 1) : KnillLaflamme V E := by
  choose c hc using h
  apply (knillLaflamme_iff_inner V E).mpr
  intro i j
  refine ⟨∑ k, conj (c k i) * c k j, fun x y => ?_⟩
  rw [(LinearMap.sum_adjoint_comp_eq_one_iff_inner R).mp hn, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have he' (a : ι) (u : L.state) : R k (E a (V.hom u)) = c k a • V.hom u :=
    LinearMap.congr_fun (hc k a) u
  rw [he', he', inner_smul_left, inner_smul_right, inner_map_map_of_isIsometry, mul_assoc]

end Qudit
