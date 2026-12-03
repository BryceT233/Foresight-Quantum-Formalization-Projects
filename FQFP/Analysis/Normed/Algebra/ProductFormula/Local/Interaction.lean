/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Commutator.Growth

/-!
# Finite local interaction decompositions

Support refers to a finite set of sites. The locality of a sum bounds individual
supports, while its site strength sums the norms incident on each site.
-/

@[expose] public noncomputable section

namespace TrotterError

open Finset
attribute [local instance] LieRing.ofAssociativeRing
variable {N : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- Operator subalgebras on sets of sites, with commuting actions on disjoint supports. -/
structure LocalAlgebras (N : ℕ) (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] where
  /-- Operators supported within a specified set. -/
  onSites : Finset (Fin N) → Subalgebra ℂ A
  /-- Adding sites preserves supportedness. -/
  mono : Monotone onSites
  /-- Disjoint operator algebras commute. -/
  commute : ∀ {s t}, Disjoint s t → ∀ {x}, x ∈ onSites s → ∀ {y}, y ∈ onSites t → Commute x y

namespace LocalAlgebras

/-- Linear combinations of operators supported on at most `k` sites. -/
def localSpace (D : LocalAlgebras N A) (k : ℕ) : Submodule ℂ A :=
  Submodule.span ℂ {x | ∃ s : Finset (Fin N), s.card ≤ k ∧ x ∈ D.onSites s}

/-- A term is local at any upper bound on the size of its support. -/
theorem mem_localSpace (D : LocalAlgebras N A) {x : A} {s : Finset (Fin N)} {k : ℕ}
    (hs : s.card ≤ k) (hx : x ∈ D.onSites s) : x ∈ D.localSpace k :=
  Submodule.subset_span ⟨s, hs, hx⟩

end LocalAlgebras

/-- A specified finite decomposition into Hermitian local terms. -/
structure Interaction [StarRing A] (D : LocalAlgebras N A) where
  /-- Labels distinguish separate interactions even when their supports coincide. -/
  Label : Type
  [finiteLabel : Fintype Label]
  /-- Support of each term. -/
  support : Label → Finset (Fin N)
  /-- Full-system operator for a term. -/
  term : Label → A
  /-- The operator acts only on its declared support. -/
  supported : ∀ i, term i ∈ D.onSites (support i)
  /-- Every term is Hermitian. -/
  hermitian : ∀ i, star (term i) = term i

attribute [instance] Interaction.finiteLabel

namespace Interaction

variable [StarRing A] {D : LocalAlgebras N A}

/-- The operator represented by the interaction. -/
def total (P : Interaction D) : A := ∑ i, P.term i

/-- Total incident norm at a site. -/
def strength (P : Interaction D) (a : Fin N) : ℝ :=
  ∑ i, if a ∈ P.support i then ‖P.term i‖ else 0

/-- The two bounds attached to a local decomposition. -/
def Bounded (P : Interaction D) (k : ℕ) (g : ℝ) : Prop :=
  (∀ i, (P.support i).card ≤ k) ∧ ∀ a, P.strength a ≤ g

/-- The total is Hermitian. -/
theorem star_total (P : Interaction D) : star P.total = P.total := by
  simp [total, star_sum, P.hermitian]

/-- Locality holds also for the full sum. -/
theorem total_mem (P : Interaction D) {k : ℕ} (hk : ∀ i, (P.support i).card ≤ k) :
    P.total ∈ D.localSpace k :=
  Submodule.sum_mem _ fun i _ ↦ D.mem_localSpace (hk i) (P.supported i)

/-- The total norm meeting a given support is bounded by the sum of its site strengths. -/
theorem overlap_le (P : Interaction D) (s : Finset (Fin N)) {g : ℝ}
    (hg : ∀ a, P.strength a ≤ g) :
    ∑ i, (if Disjoint s (P.support i) then 0 else ‖P.term i‖) ≤ s.card * g := by
  classical
  calc
    _ ≤ ∑ i, ∑ a ∈ s, if a ∈ P.support i then ‖P.term i‖ else 0 := by
      apply sum_le_sum
      intro i _
      split
      · exact sum_nonneg fun _ _ ↦ by positivity
      · rename_i h
        obtain ⟨a, ha, hi⟩ := Finset.not_disjoint_iff.mp h
        simpa [hi] using (single_le_sum (f := fun a ↦ if a ∈ P.support i then ‖P.term i‖ else 0)
          (fun _ _ ↦ by positivity) ha)
    _ = ∑ a ∈ s, P.strength a := sum_comm
    _ ≤ ∑ _a ∈ s, g := sum_le_sum fun a _ ↦ hg a
    _ = _ := by simp

/-- Disjoint nonempty supports inject the labels into the sites. -/
theorem card_le_sites (P : Interaction D) (hne : ∀ i, (P.support i).Nonempty)
    (hd : Pairwise fun i j ↦ Disjoint (P.support i) (P.support j)) : Fintype.card P.Label ≤ N := by
  classical
  let f (i : P.Label) := (hne i).choose
  have hf i : f i ∈ P.support i := (hne i).choose_spec
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hij
    exact disjoint_left.mp (hd hij) (hf i) (h ▸ hf j)
  simpa using Fintype.card_le_of_injective f hinj

/-- A disjoint layer of contractions has per-site strength at most one. -/
theorem strength_le_one (P : Interaction D) (hd : Pairwise fun i j ↦ Disjoint (P.support i)
    (P.support j)) (hn : ∀ i, ‖P.term i‖ ≤ 1) (a : Fin N) : P.strength a ≤ 1 := by
  classical
  by_cases h : ∃ i, a ∈ P.support i
  · obtain ⟨i, hi⟩ := h
    unfold strength
    rw [sum_eq_single i]
    · simpa [hi] using hn i
    · intro j _ hj
      simp [disjoint_left.mp (hd hj.symm) hi]
    · simp
  · simp [strength, not_exists.mp h]

end Interaction
end TrotterError
