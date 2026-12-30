/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/PauliNormalizerGateCountSynthesis.lean and AxQM/NC/Ch10/Theorem10_6.lean:
isPauliNormalizer_eq_smul_cliffordCircuit_bigO becomes IsPauliNormalizer.synthesis.
We replace the first-wire reduction by interpolation on independent Pauli rows,
using the native FQFP gate list and an explicit uniform bound of 144 n².
AxQM/NC/Ch10/Problem10_3_EncodingStabilizer.lean and
AxQM/Concrete/PauliStringEncodingStandardForm.lean: encodingCircuit_conj_pauliString
and encodingCircuit_standardForm_achievable motivate exists_stabilizer_encoder.
We prove reachability directly for commuting rows, without a block representation.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.PauliString.Alignment
import FQFP.QuantumProgram.Circuit.PauliString.Equivalence

/-!
# Quadratic Clifford synthesis

Nielsen and Chuang, Theorem 10.6. For each new generator, the two images of a
dual Pauli give anticommuting partners compatible with the earlier generators.
At most four quarter turns align that generator including its sign. Matching
the 2n local generators determines the unitary up to a common scalar phase.
-/

public section

open Qudit Qudit.PauliString Complex

namespace QuantumProgram.PauliString

local notation "Op" n => Operator (RegisterSpace n)
local notation "act" => Unitary.conjStarAlgAut ℂ _

variable {n : ℕ} {U V : unitary (Op n)} {A B : Op n}

private lemma commute_images {P X : Op n} (hp : IsPauliMultiple P) (hx : IsPauliMultiple X)
    (he : act U X = act V X) : Commute (act U P * act V P) (act U X) := by
  rcases hp.commute_or_anticommute hx with h | h
  · exact (h.map (act U)).mul_left (he.symm ▸ h.map (act V))
  · have hu := congrArg (act U) h
    have hv := congrArg (act V) h
    rw [map_mul, map_neg, map_mul] at hu hv
    rw [← he] at hv
    rw [Commute, SemiconjBy, mul_assoc, hv, mul_neg, ← mul_assoc, hu, neg_mul, neg_neg, mul_assoc]

private lemma exists_partner {ι : Type*} (g : ι → Fin n → Fin 4)
    (hi : LinearIndependent (ZMod 2) fun i => checkRow (g i)) (i : ι) :
    ∃ p, toOperator p * toOperator (g i) = -(toOperator (g i) * toOperator p) ∧
      ∀ j, j ≠ i → Commute (toOperator p) (toOperator (g j)) := by
  classical
  obtain ⟨p, hp⟩ := exists_syndrome g hi (Pi.single i 1)
  refine ⟨p, ?_, fun j hj => ?_⟩
  · have h1 : checkSymplectic (checkRow p) (checkRow (g i)) = 1 :=
      (congrFun hp i).trans (Pi.single_eq_same ..)
    rw [exchange, h1, checkSign, ite_eq_right one_ne_zero, neg_one_smul]
  · have h0 : checkSymplectic (checkRow p) (checkRow (g j)) = 0 :=
      (congrFun hp j).trans (Pi.single_eq_of_ne hj _)
    exact (exchange p (g j)).trans (by simp [checkSign, h0])

/-- Align independent words with specified targets. At a new index the product
of the target with the current image must commute with each aligned target.
A dual partner lets us rotate without disturbing those earlier targets. -/
private theorem interpolate_targets {ι : Type*}
    (g : ι → Fin n → Fin 4) (hi : LinearIndependent (ZMod 2) fun i => checkRow (g i))
    (T : ι → Op n) (ht : ∀ i, IsPauliMultiple (T i)) (hsq : ∀ i, T i * T i = 1)
    (hpair : ∀ i j (V : unitary (Op n)), act V (toOperator (g j)) = T j →
      Commute (T i * act V (toOperator (g i))) (T j))
    (hdual : ∀ i, ∃ D, IsPauliMultiple D ∧ D * T i = -(T i * D) ∧
      ∀ j, j ≠ i → Commute D (T j))
    (s : Finset ι) :
    ∃ V : unitary (Op n), IsPauliNormalizer V ∧ HasCliffordCircuit V.val (72 * n * s.card) ∧
      ∀ i ∈ s, act V (toOperator (g i)) = T i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, fun p => ?_, ?_, by simp⟩
    · simpa only [map_one, StarAlgEquiv.one_apply] using isPauliMultiple_toOperator p
    · rw [Finset.card_empty, mul_zero]; exact HasCliffordCircuit.one
  | @insert i s hni ih =>
    obtain ⟨V, hv, cost, agree⟩ := ih
    obtain ⟨p, ha, hc⟩ := exists_partner g hi i
    obtain ⟨D, hd, hda, hdc⟩ := hdual i
    let S := T '' (s : Set ι)
    have hne (j) (hj : j ∈ s) : j ≠ i := fun e => hni (e ▸ hj)
    have hs (Z) (hz : Z ∈ S) : Commute (T i * act V (toOperator (g i))) Z := by
      obtain ⟨j, hj, rfl⟩ := hz
      exact hpair i j V (agree j hj)
    have hcs (Z) (hz : Z ∈ S) : Commute (act V (toOperator p)) Z := by
      obtain ⟨j, hj, rfl⟩ := hz
      rw [← agree j hj]
      exact (hc j (hne j hj)).map _
    have hds (Z) (hz : Z ∈ S) : Commute D Z := by
      obtain ⟨j, hj, rfl⟩ := hz
      exact hdc j (hne j hj)
    obtain ⟨W, hw, cw, he, hf⟩ := exists_align (hv (g i)) (ht i)
      (by rw [← map_mul, toOperator_mul_self, map_one]) (hsq i) hs
      (hv p) hd (by rw [← map_mul, ha, map_neg, map_mul]) hda hcs hds
    refine ⟨W * V, hw.mul hv, (cw.mul cost).mono ?_, fun j hj => ?_⟩
    · rw [Finset.card_insert_of_notMem hni, Nat.mul_succ, add_comm]
    · rw [Unitary.conjStarAlgAut_mul_apply]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact he
      · rw [agree j hj]
        exact hf _ ⟨j, hj, rfl⟩

/-- Simultaneously synthesize the action on any independent collection of
Pauli words. The words need not commute. -/
theorem IsPauliNormalizer.interpolate (hu : IsPauliNormalizer U) {ι : Type*}
    (g : ι → Fin n → Fin 4) (hi : LinearIndependent (ZMod 2) fun i => checkRow (g i))
    (s : Finset ι) :
    ∃ V : unitary (Op n), IsPauliNormalizer V ∧ HasCliffordCircuit V.val (72 * n * s.card) ∧
      ∀ i ∈ s, act V (toOperator (g i)) = act U (toOperator (g i)) := by
  refine interpolate_targets g hi (fun i => act U (toOperator (g i))) (fun i => hu _)
    (fun i => by rw [← map_mul, toOperator_mul_self, map_one]) ?_ ?_ s
  · intro i j V he
    exact commute_images (isPauliMultiple_toOperator _) (isPauliMultiple_toOperator _) he.symm
  · intro i
    obtain ⟨p, ha, hc⟩ := exists_partner g hi i
    exact ⟨_, hu p, by rw [← map_mul, ha, map_neg, map_mul], fun j hj => (hc j hj).map _⟩

private lemma independent_sites (n : ℕ) :
    LinearIndependent (ZMod 2) (fun i : Fin n × Bool =>
      checkRow (singleSite i.1 (if i.2 then 3 else 1))) := by
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨i, b⟩
  have he := congrFun hc i
  rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single i] at he
  · rw [Fintype.sum_bool] at he
    cases b
    · simpa [checkRow, singleSite] using congrArg Prod.fst he
    · simpa [checkRow, singleSite] using congrArg Prod.snd he
  · intro j _ hj
    simp [checkRow, singleSite, Ne.symm hj]
  · simp

/-- Every n-qubit Pauli normalizer is, up to global phase, a circuit of at most
144 n² Hadamard, S and CNOT gates on those same wires. -/
theorem IsPauliNormalizer.synthesis (hu : IsPauliNormalizer U) :
    HasCliffordCircuit U.val (144 * n ^ 2) := by
  obtain ⟨V, _, cost, h⟩ := hu.interpolate
    (fun i : Fin n × Bool => singleSite i.1 (if i.2 then 3 else 1)) (independent_sites n)
    Finset.univ
  let f (W : unitary (Op n)) : UnitaryProgram (RegisterSpace n) :=
    .gateHom .whole (unitaryHom W)
  have he : (f U).AgreeOnPauliGenerators (f V) :=
    ⟨fun i => (h (i, false) (Finset.mem_univ _)).symm,
      fun i => (h (i, true) (Finset.mem_univ _)).symm⟩
  obtain ⟨c, hc, hphase⟩ := he.exists_phase
  change U.val = c • V.val at hphase
  obtain ⟨gs, hg, hk, a, ha, hv⟩ := cost
  refine ⟨gs, hg, ?_, c * a, by rw [norm_mul, hc, ha, one_mul], ?_⟩
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hk
    exact hk.trans_eq (by ring)
  · rw [hphase, hv, smul_smul]

private lemma commute_singleSite_z (i j : Fin n) :
    Commute (toOperator (singleSite i 3)) (toOperator (singleSite j 3)) := by
  have hz (k l : Fin n) : (checkRow (singleSite k 3) l).1 = 0 := by
    by_cases h : l = k <;> simp [singleSite, checkRow, h]
  exact (exchange _ _).trans (by simp [checkSign, checkSymplectic_apply, hz])

/-- Nielsen and Chuang, Problem 10.3, without a standard form requirement.
On any chosen m wires the local Z generators are sent to the prescribed
independent commuting signed words, with at most 72 n m native gates.
The other wires can hold arbitrary logical input. -/
theorem exists_stabilizer_encoder {m : ℕ} (w : Fin m ↪ Fin n)
    (g : Fin m → Fin n → Fin 4) (b : Fin m → Bool)
    (hi : LinearIndependent (ZMod 2) fun i => checkRow (g i))
    (hc : ∀ i j, Commute (toOperator (g i)) (toOperator (g j))) :
    ∃ gs : List (CliffordT.Instruction n), (∀ u ∈ gs, IsHSCNOT u) ∧ gs.length ≤ 72 * n * m ∧
      ∀ i, CliffordT.denote gs * toOperator (singleSite (w i) 3) * star (CliffordT.denote gs) =
        signedCheck (g i) (b i) := by
  let z := fun i => singleSite (w i) 3
  let T := fun i => signedCheck (g i) (b i)
  have hz : LinearIndependent (ZMod 2) fun i => checkRow (z i) :=
    (independent_sites n).comp (fun i => (w i, true))
      (fun _ _ h => w.injective (congrArg Prod.fst h))
  have ht (i) : IsPauliMultiple (T i) :=
    ⟨g i, if b i then -1 else 1, by split <;> simp, rfl⟩
  have hpair (i j) (V : unitary (Op n)) (he : act V (toOperator (z j)) = T j) :
      Commute (T i * act V (toOperator (z i))) (T j) := by
    apply Commute.mul_left
    · exact ((hc i j).smul_left _).smul_right _
    · rw [← he]
      exact (commute_singleSite_z _ _).map _
  have hdual (i) : ∃ D, IsPauliMultiple D ∧ D * T i = -(T i * D) ∧
      ∀ j, j ≠ i → Commute D (T j) := by
    obtain ⟨p, ha, hp⟩ := exists_partner g hi i
    refine ⟨_, isPauliMultiple_toOperator p, ?_, fun j hj => (hp j hj).smul_right _⟩
    simp only [T, signedCheck, mul_smul_comm, smul_mul_assoc, ha, smul_neg]
  obtain ⟨V, _, ⟨gs, hg, hk, c, hnorm, hv⟩, h⟩ :=
    interpolate_targets z hz T ht (fun i => signedCheck_mul_self _ _) hpair hdual Finset.univ
  refine ⟨gs, hg, by simpa using hk, fun i => ?_⟩
  have he := h i (Finset.mem_univ _)
  rw [Unitary.conjStarAlgAut_apply, hv, star_smul, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    hnorm, one_pow, Complex.ofReal_one, one_smul] at he
  exact he

end QuantumProgram.PauliString
