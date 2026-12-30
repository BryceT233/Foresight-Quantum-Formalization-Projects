/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/StabilizerIndependence.lean: independent_iff_linearIndependent_of_hom
and stabilizerGenerators_independent_iff_checkRow_linearIndependent become
independent_signedCheck_iff. We use products of involutions in the operator monoid.
AxQM/Concrete/StabilizerGeneratorFlip.lean: pauliString_conj and
exists_pauliString_conj_flip become conjugate_toOperator and exists_conjugate_checks.
The latter allows all signs to be specified simultaneously.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.LinearAlgebra.Matrix.PauliSymplectic
public import FQFP.QuantumProgram.Circuit.PauliString.Stabilizer

/-!
# Stabilizer generators on a qubit register

Nielsen and Chuang, Propositions 10.3 and 10.4. The generators may include minus
signs. Since each squares to one, their finite products already include inverses.
The exclusion of minus identity is needed only to recover the exact scalar phase
from a row relation.
-/

@[expose] public noncomputable section

open Qudit Qudit.PauliString

namespace QuantumProgram.PauliString

variable {n : ℕ} {ι : Type*}

/-- The register operator of a word is an involution. -/
theorem toOperator_mul_self (p : Fin n → Fin 4) : toOperator p * toOperator p = 1 := by
  simpa only [observable_val] using observable_mul_self p

/-- A Pauli word acts nontrivially even on the empty register. -/
theorem toOperator_ne_zero (p : Fin n → Fin 4) : toOperator p ≠ 0 := by
  intro h
  have he := toOperator_mul_self p
  let v := registerBasis (ZBasis 2) n 0
  have hv : v ≠ 0 := (registerBasis (ZBasis 2) n).orthonormal.ne_zero 0
  rw [h, zero_mul] at he
  exact hv (LinearMap.congr_fun he.symm v)

/-- Binary commutation rule on register operators. -/
theorem exchange (p q : Fin n → Fin 4) :
    toOperator p * toOperator q = checkSign (checkSymplectic (checkRow p) (checkRow q)) •
      (toOperator q * toOperator p) := by
  have he : mulIndex p q = mulIndex q p := checkRow_bijective.injective (by
    rw [checkRow_mulIndex, checkRow_mulIndex, add_comm])
  rw [toOperator_mul, toOperator_mul, he, ← mul_smul, ← productPhase,
    ← productPhase, productPhase_swap]

/-- Conjugation by a word fixes or negates another word according to the pairing. -/
theorem conjugate_toOperator (p q : Fin n → Fin 4) :
    toOperator p * toOperator q * (toOperator p).adjoint =
      checkSign (checkSymplectic (checkRow p) (checkRow q)) • toOperator q := by
  rw [adjoint_toOperator, exchange, smul_mul_assoc, mul_assoc, toOperator_mul_self, mul_one]

/-- Proposition 10.4 for an arbitrary set of requested flips, including a singleton. -/
theorem exists_conjugate_checks (g : ι → Fin n → Fin 4)
    (hi : LinearIndependent (ZMod 2) fun i => checkRow (g i)) (s : ι → ZMod 2) :
    ∃ p, ∀ i, toOperator p * toOperator (g i) * (toOperator p).adjoint =
      checkSign (s i) • toOperator (g i) := by
  obtain ⟨p, rfl⟩ := exists_syndrome g hi s
  exact ⟨p, fun i => conjugate_toOperator p (g i)⟩

/-- Register observable with a specified sign. Its positive eigenspace is the
sector selected by the corresponding bit in the unsigned measurement. -/
def signedCheck (p : Fin n → Fin 4) (b : Bool) : Operator (RegisterSpace n) :=
  (if b then -1 else 1 : ℂ) • toOperator p

/-- Every signed generator is its own inverse. -/
theorem signedCheck_mul_self (p : Fin n → Fin 4) (b : Bool) :
    signedCheck p b * signedCheck p b = 1 := by
  cases b <;> simp [signedCheck, toOperator_mul_self]

/-- A row in the span can be realized by a product of the selected checks,
with a possible fourth-root phase. -/
theorem exists_product_of_mem_span (g : ι → Fin n → Fin 4) (b : ι → Bool) (s : Set ι)
    {p : Fin n → Fin 4} (hp : checkRow p ∈
      Submodule.span (ZMod 2) ((fun i => checkRow (g i)) '' s)) :
    ∃ c : ℂ, c ^ 4 = 1 ∧ c • toOperator p ∈
      Submonoid.closure ((fun i => signedCheck (g i) (b i)) '' s) := by
  let S := Submonoid.closure ((fun i => signedCheck (g i) (b i)) '' s)
  have hz : ∃ q : Fin n → Fin 4, checkRow q = 0 ∧
      ∃ c : ℂ, c ^ 4 = 1 ∧ c • toOperator q ∈ S :=
    ⟨0, rfl, 1, one_pow _, by rw [toOperator_zero, one_smul]; exact S.one_mem⟩
  suffices ∃ q : Fin n → Fin 4, checkRow q = checkRow p ∧
      ∃ c : ℂ, c ^ 4 = 1 ∧ c • toOperator q ∈ S by
    obtain ⟨q, hq, he⟩ := this
    exact checkRow_bijective.injective hq ▸ he
  generalize checkRow p = w at hp ⊢
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨g i, rfl, if b i then -1 else 1, by split <;> norm_num,
      Submonoid.subset_closure ⟨i, hi, rfl⟩⟩
  | zero => exact hz
  | add x y _ _ hx hy =>
    obtain ⟨q, rfl, a, ha, hq⟩ := hx
    obtain ⟨r, rfl, c, hc, hr⟩ := hy
    refine ⟨mulIndex q r, checkRow_mulIndex q r, a * c * productPhase q r,
      by rw [mul_pow, mul_pow, ha, hc, productPhase_pow_four, one_mul, one_mul], ?_⟩
    have he := S.mul_mem hq hr
    rw [smul_mul_assoc, mul_smul_comm, toOperator_mul, smul_smul, smul_smul] at he
    exact he
  | smul a x _ hx =>
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) a with rfl | rfl
    · rw [zero_smul]; exact hz
    · rw [one_smul]; exact hx

private lemma scalar_eq_one {S : Submonoid (Operator (RegisterSpace n))} (hn : -1 ∉ S)
    {c : ℂ} (hc : c ^ 4 = 1) (hm : c • (1 : Operator (RegisterSpace n)) ∈ S) : c = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, sq_eq_one_iff] at hc
  rcases hc with h | h
  · exact (sq_eq_one_iff.mp h).resolve_right (fun he => hn (by simpa [he] using hm))
  · have hs := S.mul_mem hm hm
    rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, ← sq, h, neg_one_smul] at hs
    exact (hn hs).elim

/-- In a stabilizer excluding minus identity, membership up to phase determines
membership with the correct sign. This works for any subfamily of generators. -/
theorem signedCheck_mem_closure_of_mem_span
    {S : Submonoid (Operator (RegisterSpace n))} (hn : -1 ∉ S)
    (g : ι → Fin n → Fin 4) (b : ι → Bool) (s : Set ι)
    (hs : (fun i => signedCheck (g i) (b i)) '' s ⊆ S)
    {p : Fin n → Fin 4} {a : Bool} (hg : signedCheck p a ∈ S)
    (hp : checkRow p ∈ Submodule.span (ZMod 2) ((fun i => checkRow (g i)) '' s)) :
    signedCheck p a ∈ Submonoid.closure ((fun j => signedCheck (g j) (b j)) '' s) := by
  obtain ⟨c, hc, hm⟩ := exists_product_of_mem_span g b s hp
  have hh : c • toOperator p ∈ S := Submonoid.closure_le.mpr hs hm
  let d : ℂ := if a then -1 else 1
  have hs : (c * d) • (1 : Operator (RegisterSpace n)) ∈ S := by
    have he := S.mul_mem hh hg
    rw [signedCheck, smul_mul_assoc, mul_smul_comm, smul_smul, toOperator_mul_self] at he
    exact he
  have he := scalar_eq_one hn (c := c * d) (by
    rw [mul_pow, hc, one_mul]
    unfold d
    split <;> norm_num) hs
  have hd : d * d = 1 := by unfold d; split <;> simp
  have hcd : c = d := by rw [← mul_one c, ← hd, ← mul_assoc, he, one_mul]
  rw [hcd] at hm
  exact hm

/-- Proposition 10.3. If the generated stabilizer excludes minus identity,
no signed generator is a product of the others iff the binary rows are independent. -/
theorem independent_signedCheck_iff (g : ι → Fin n → Fin 4) (b : ι → Bool)
    (hn : -1 ∉ Submonoid.closure (Set.range fun i => signedCheck (g i) (b i))) :
    (∀ i, signedCheck (g i) (b i) ∉ Submonoid.closure
      ((fun j => signedCheck (g j) (b j)) '' (Set.univ \ {i}))) ↔
      LinearIndependent (ZMod 2) (fun i => checkRow (g i)) := by
  constructor
  · intro h
    rw [linearIndependent_iff_notMem_span]
    intro i hi
    exact h i (signedCheck_mem_closure_of_mem_span hn g b _
      (Set.Subset.trans (Set.image_subset_range _ _) Submonoid.subset_closure)
      (Submonoid.subset_closure ⟨i, rfl⟩) hi)
  · intro hi i hm
    classical
    obtain ⟨p, hp⟩ := exists_syndrome g hi (Pi.single i 1)
    have hcomm : Commute (toOperator p) (signedCheck (g i) (b i)) := by
      generalize signedCheck (g i) (b i) = A at hm ⊢
      induction hm using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨j, hj, rfl⟩ := hx
        apply Commute.smul_right
        have h0 : checkSymplectic (checkRow p) (checkRow (g j)) = 0 := by
          change syndrome g p j = 0
          rw [hp, Pi.single_eq_of_ne hj.2]
        exact (exchange p (g j)).trans (by simp [checkSign, h0])
      | one => exact Commute.one_right _
      | mul _ _ _ _ h₁ h₂ => exact h₁.mul_right h₂
    have h1 : checkSymplectic (checkRow p) (checkRow (g i)) = 1 := by
      change syndrome g p i = 1
      rw [hp, Pi.single_eq_same]
    have he := hcomm.eq
    rw [signedCheck, mul_smul_comm, smul_mul_assoc] at he
    have hne : (if b i then -1 else 1 : ℂ) ≠ 0 := by split <;> simp
    have hc := smul_right_injective _ hne he
    have hf := conjugate_toOperator p (g i)
    rw [hc, adjoint_toOperator, mul_assoc, toOperator_mul_self, mul_one, h1,
      checkSign, ite_eq_right one_ne_zero, neg_one_smul] at hf
    exact (toOperator_ne_zero (g i)) ((smul_eq_zero.mp (show (2 : ℂ) • toOperator (g i) = 0 by
      rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact hf)).resolve_left two_ne_zero)

end QuantumProgram.PauliString
