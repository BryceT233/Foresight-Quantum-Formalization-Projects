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
    by_contra! h
    have hnew : independent (insert i s) := by
      intro a ha b hb hab
      by_cases hai : a = i
      · subst a
        exact h b (mem_of_mem_insert_of_ne hb hab.symm)
      · have ha' := mem_of_mem_insert_of_ne ha hai
        by_cases hbi : b = i
        · subst b
          exact fun hr ↦ h a ha' (hs hr)
        · exact hind a ha' b (mem_of_mem_insert_of_ne hb hbi) hab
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
    let encode (v : s → α) : ↥(neigh v) ↪ Fin (m * d) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hc' v) |>.some
    let restrictWord (w : Fin (2 * m) → α) (i : s) := w i
    have hlocal (w : ↥(univ.filter (covered s))) (i : ↥sᶜ) :
        w.val i ∈ neigh (restrictWord w.val) := by
      obtain ⟨j, hj, h⟩ := (mem_filter.mp w.property).2 i (mem_compl.mp i.property)
      exact mem_biUnion.mpr ⟨⟨j, hj⟩, mem_attach .., h⟩
    let f (w : ↥(univ.filter (covered s))) : (s → α) × (↥sᶜ → Fin (m * d)) :=
      (restrictWord w.val, fun i ↦ encode _ ⟨w.val i, hlocal w i⟩)
    have hf : Function.Injective f := by
      intro v w h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      change restrictWord v.val = restrictWord w.val at h1
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ s
      · exact congrFun h1 ⟨i, hi⟩
      · let j : ↥sᶜ := ⟨i, mem_compl.mpr hi⟩
        have h := congrFun h2 j
        change encode (restrictWord v.val) _ = encode (restrictWord w.val) _ at h
        have decode {a b : s → α} (e : a = b) (x : ↥(neigh a)) (y : ↥(neigh b))
            (hxy : encode a x = encode b y) : x.val = y.val := by
          subst b
          exact congrArg Subtype.val ((encode a).injective hxy)
        exact decode h1 _ _ h
    have h := Fintype.card_le_of_injective f hf
    have hc2 : sᶜ.card = m := by rw [card_compl, Fintype.card_fin, hc]; lia
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      hc, hc2] using h
  have hmasks : masks.card ≤ 2 ^ (2 * m) := by
    have h : masks ⊆ (univ : Finset (Fin (2 * m))).powerset := fun _ h ↦
      mem_powerset.mpr (mem_powersetCard.mp h).1
    simpa using card_le_card h
  calc
    _ ≤ _ := card_le_card hcover
    _ ≤ masks.card * (Fintype.card α ^ m * (m * d) ^ m) :=
      card_biUnion_le_card_mul _ _ _ hmask
    _ ≤ 2 ^ (2 * m) * (Fintype.card α ^ m * (m * d) ^ m) := by gcongr
    _ = _ := by rw [pow_mul]; simp only [mul_pow]; ring

end Finset
