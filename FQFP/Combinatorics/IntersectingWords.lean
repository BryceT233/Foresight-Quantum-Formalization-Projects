/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting words without isolated positions

In a word of even length with no isolated letter, half of the positions can be chosen
so that every other position touches one of them. This counts ordered products even
when overlapping letters do not commute.
-/

public section

open Finset

namespace Finset

private theorem exists_half_dominating {m : ℕ} (R : Fin (2 * m) → Fin (2 * m) → Prop)
    (hs : ∀ {i j}, R i j → R j i) (hn : ∀ i, ∃ j, j ≠ i ∧ R i j) :
    ∃ s : Finset (Fin (2 * m)), s.card = m ∧ ∀ i ∉ s, ∃ j ∈ s, R i j := by
  classical
  let independent (s : Finset (Fin (2 * m))) := ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ R i j
  let fam := univ.filter independent
  have hne : fam.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [independent]⟩⟩
  obtain ⟨s, hsf, hmax⟩ := exists_max_image fam card hne
  have hind := (mem_filter.mp hsf).2
  have hdom (i) (hi : i ∉ s) : ∃ j ∈ s, R i j := by
    by_contra h
    push Not at h
    have hnew : independent (insert i s) := by
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha'
      · exact h b (mem_of_mem_insert_of_ne hb hab.symm)
      · rcases mem_insert.mp hb with rfl | hb'
        · exact fun hr ↦ h a ha' (hs hr)
        · exact hind a ha' b hb' hab
    have := hmax (insert i s) (mem_filter.mpr ⟨mem_univ _, hnew⟩)
    simp [card_insert_of_notMem hi] at this
  have hcomp (i) (hi : i ∉ sᶜ) : ∃ j ∈ sᶜ, R i j := by
    obtain ⟨j, hji, hij⟩ := hn i
    exact ⟨j, mem_compl.mpr (fun hj ↦ hind i (by simpa using hi) j hj hji.symm hij), hij⟩
  have small : ∃ t : Finset (Fin (2 * m)), t.card ≤ m ∧ ∀ i ∉ t, ∃ j ∈ t, R i j := by
    by_cases h : s.card ≤ m
    · exact ⟨s, h, hdom⟩
    · exact ⟨sᶜ, by rw [card_compl, Fintype.card_fin]; lia, hcomp⟩
  obtain ⟨t, ht, hdom'⟩ := small
  obtain ⟨u, htu, _, hu⟩ := exists_subsuperset_card_eq (subset_univ t) ht
    (by simp; lia : m ≤ (univ : Finset (Fin (2 * m))).card)
  refine ⟨u, hu, fun i hi ↦ ?_⟩
  obtain ⟨j, hj, hj'⟩ := hdom' i fun h ↦ hi (htu h)
  exact ⟨j, htu hj, hj'⟩

/-- Count words of length `2m` whose every position has a distinct neighboring position.
The neighborhood may include the letter itself, and `d` bounds its cardinality. -/
theorem card_words_without_isolated_le {α : Type*} [Fintype α] [DecidableEq α]
    (near : α → Finset α) (hs : ∀ a b, a ∈ near b → b ∈ near a) {d : ℕ}
    (hd : ∀ a, (near a).card ≤ d) (m : ℕ) :
    let good (w : Fin (2 * m) → α) := ∀ i, ∃ j, j ≠ i ∧ w i ∈ near (w j)
    (univ.filter good).card ≤ (4 * Fintype.card α * m * d) ^ m := by
  classical
  intro good
  let masks := (univ : Finset (Fin (2 * m))).powersetCard m
  let covered (s : Finset (Fin (2 * m))) (w : Fin (2 * m) → α) :=
    ∀ i ∉ s, ∃ j ∈ s, w i ∈ near (w j)
  have hcover : univ.filter good ⊆ masks.biUnion (fun s ↦ univ.filter (covered s)) := by
    intro w hw
    obtain ⟨s, hc, h⟩ := exists_half_dominating (fun i j ↦ w i ∈ near (w j))
      (fun {i j} hij ↦ hs _ _ hij) (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hc⟩,
      mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have hmask (s) (hs' : s ∈ masks) : (univ.filter (covered s)).card ≤
      Fintype.card α ^ m * (m * d) ^ m := by
    have hc := (mem_powersetCard.mp hs').2
    let neigh (v : s → α) := s.attach.biUnion (fun i ↦ near (v i))
    have hc' (v : s → α) : (neigh v).card ≤ m * d := by
      simpa [neigh, hc] using card_biUnion_le_card_mul s.attach (fun i ↦ near (v i)) d
        (fun i _ ↦ hd (v i))
    let restrictWord (w : Fin (2 * m) → α) (i : s) := w i
    have hlocal (w : ↥(univ.filter (covered s))) (i : ↥sᶜ) :
        w.val i ∈ neigh (restrictWord w.val) := by
      obtain ⟨j, hj, h⟩ := (mem_filter.mp w.property).2 i (mem_compl.mp i.property)
      exact mem_biUnion.mpr ⟨⟨j, hj⟩, mem_attach .., h⟩
    let encode (w : ↥(univ.filter (covered s))) : Σ v : s → α, ↥sᶜ → ↥(neigh v) :=
      ⟨restrictWord w.val, fun i ↦ ⟨w.val i, hlocal w i⟩⟩
    have hencode : Function.Injective encode := by
      intro v w h
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ s
      · exact congrFun (congrArg Sigma.fst h) ⟨i, hi⟩
      · let j : ↥sᶜ := ⟨i, mem_compl.mpr hi⟩
        exact congrArg (fun t ↦ (t.2 j).val) h
    have hc2 : sᶜ.card = m := by
      rw [card_compl, Fintype.card_fin, hc]
      lia
    calc
      _ = Fintype.card ↥(univ.filter (covered s)) := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (Σ v : s → α, ↥sᶜ → ↥(neigh v)) :=
        Fintype.card_le_of_injective encode hencode
      _ = ∑ v : s → α, (neigh v).card ^ m := by
        simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_coe, hc2]
      _ ≤ ∑ _v : s → α, (m * d) ^ m := sum_le_sum fun v _ ↦ Nat.pow_le_pow_left (hc' v) m
      _ = _ := by simp [hc]
  have hmasks : masks.card ≤ 2 ^ (2 * m) := by
    dsimp only [masks]
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_le_two_pow (2 * m) m
  calc
    _ ≤ _ := card_le_card hcover
    _ ≤ masks.card * (Fintype.card α ^ m * (m * d) ^ m) :=
      card_biUnion_le_card_mul _ _ _ hmask
    _ ≤ 2 ^ (2 * m) * (Fintype.card α ^ m * (m * d) ^ m) := by gcongr
    _ = _ := by rw [pow_mul]; simp only [mul_pow]; ring

end Finset
