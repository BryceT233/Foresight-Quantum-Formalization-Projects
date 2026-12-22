/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-
Physlib reference for the proposed maximally entangled input criterion.
leanprover-community/physlib @ adccea9195c7c347a5f8cde1ddf6874f89ea6a9a
QuantumInfo/Channels/CPTP.lean

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.EntanglementBreaking.Antidegradable
public import FQFP.CQM.Qudit.Channel.Process.Classical

/-!
# Measure-and-prepare and rank-one Kraus representations

In output-first Choi coordinates, a product decomposition gives a measurement by
transposing each weighted reference operator in the input basis. The output factors
are the prepared states. An empty outcome set represents every channel with zero input.

The rank-one criterion follows by refining the measurement and the prepared states.
Both representations characterize entanglement-breaking channels.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct ComplexOrder

namespace Qudit.QuantumChannel

noncomputable section

variable {H K : Qudit} {ι : Type*} [Fintype ι]

/-- Exactly the channels with zero-dimensional input have an empty-outcome representation.
The empty preparation family exists even when the output has no density states. -/
theorem exists_empty_measurePrepare_iff (Φ : QuantumChannel H K) :
    (∃ M : POVM H (Fin 0), Φ = M.measurePrepare (fun i => i.elim0)) ↔
      Module.finrank ℂ H.state = 0 := by
  constructor
  · rintro ⟨M, _⟩
    by_contra hn
    simpa using M.sum_probability (Density.maximallyMixed H hn)
  · intro hH
    have : Subsingleton H.state := Module.finrank_zero_iff.mp hH
    let M : POVM H (Fin 0) := ⟨Fin.elim0, fun i => i.elim0, Subsingleton.elim _ _⟩
    exact ⟨M, QuantumChannel.ext (Subsingleton.elim _ _)⟩

/-- A channel breaks entanglement exactly when it has a finite measure-and-prepare
representation. Empty outcome sets are allowed, so no dimension assumptions are needed. -/
theorem isEntanglementBreaking_iff_exists_measurePrepare (Φ : QuantumChannel H K) :
    Φ.IsEntanglementBreaking ↔
      ∃ (α : Type) (_ : Fintype α) (M : POVM H α) (σ : α → Density K), Φ = M.measurePrepare σ := by
  constructor
  · intro hΦ
    by_cases hH : 0 < Module.finrank ℂ H.state
    · let b := stdOrthonormalBasis ℂ H.state
      exact exists_measurePrepare_of_isSeparable_choiState b hH (hΦ.isSeparable_choiState b hH)
    · obtain ⟨M, he⟩ := (exists_empty_measurePrepare_iff Φ).mpr (by lia)
      exact ⟨Fin 0, inferInstance, M, _, he⟩
  · rintro ⟨α, _, M, σ, rfl⟩
    exact M.isEntanglementBreaking_measurePrepare σ

/-- A channel breaks entanglement exactly when a finite classical measurement register
can simulate it by deterministic postprocessing. An empty register covers zero input. -/
theorem isEntanglementBreaking_iff_exists_outcomeChannel (Φ : QuantumChannel H K) :
    Φ.IsEntanglementBreaking ↔ ∃ (ι : Type) (_ : Fintype ι) (R : Qudit)
      (b : OrthonormalBasis ι ℂ R.state) (M : POVM H ι),
      CQM.IsDegradableTo (M.outcomeChannel b).asHom Φ.asHom := by
  rw [isEntanglementBreaking_iff_exists_measurePrepare]
  constructor
  · rintro ⟨ι, _, M, σ, h⟩
    let b := (ZBasis (Fintype.card ι)).reindex (Fintype.equivFin ι).symm
    exact ⟨ι, inferInstance, _, b, M, (M.isDegradableTo_iff_exists_measurePrepare b Φ).mpr ⟨σ, h⟩⟩
  · rintro ⟨ι, _, R, b, M, h⟩
    obtain ⟨σ, hσ⟩ := (M.isDegradableTo_iff_exists_measurePrepare b Φ).mp h
    exact ⟨ι, inferInstance, M, σ, hσ⟩

/-- On a positive-dimensional input, testing the normalized Choi state in a single
orthonormal basis characterizes entanglement breaking. -/
theorem isEntanglementBreaking_iff_isSeparable_choiState (Φ : QuantumChannel H K)
    (b : OrthonormalBasis ι ℂ H.state) (hH : 0 < Module.finrank ℂ H.state) :
    Φ.IsEntanglementBreaking ↔ (Φ.choiState b hH).IsSeparable :=
  ⟨fun h => h.isSeparable_choiState b hH, fun h =>
    (isEntanglementBreaking_iff_exists_measurePrepare Φ).mpr
      (exists_measurePrepare_of_isSeparable_choiState b hH h)⟩

end

end Qudit.QuantumChannel

/-!
## Rank-one Kraus representations

Refining both positive factors in each measure-and-prepare branch gives Kraus operators
`ket u ∘ₗ bra v`. Discarding the zero operators leaves a finite family of exact rank one.
Conversely, the image line of each rank-one operator supplies the pure prepared state.
This is the rank-one criterion of Horodecki, Shor and Ruskai, Theorem 4 (D).
-/

namespace Qudit

noncomputable section

variable {H K : Qudit} {ι : Type*} [Fintype ι]

/-- Removing zero Kraus operators preserves their sum of conjugations. -/
lemma Superoperator.kraus_subtype_ne_zero (f : ι → H.state →ₗ[ℂ] K.state)
    [DecidablePred (fun i => f i ≠ 0)] :
    kraus (fun i : {i // f i ≠ 0} => f i.val) = kraus f := by
  classical
  unfold kraus
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => f i ≠ 0)) (fun _ => by simp)
    (fun i => conjugate (f i))]
  apply Finset.sum_filter_of_ne
  intro i _ hconj hf
  apply hconj
  rw [hf]
  ext A x
  simp [conjugate_apply]

/-- Refining the effects and the prepared densities into outer squares gives a finite
Kraus family in which every operator has one-dimensional range. -/
theorem POVM.exists_rankOne_kraus_measurePrepare (M : POVM H ι) (σ : ι → Density K) :
    ∃ (n : ℕ) (f : Fin n → H.state →ₗ[ℂ] K.state),
      (M.measurePrepare σ).toSuperoperator = Superoperator.kraus f ∧
        ∀ i, Module.finrank ℂ (LinearMap.range (f i)) = 1 := by
  classical
  choose v hv using fun a => Operator.exists_sum_outer_of_isPositive (M.op a) (M.positive a)
  choose u hu using fun a => Operator.exists_sum_outer_of_isPositive (σ a).op (σ a).positive
  let β := ι × Fin (Module.finrank ℂ H.state) × Fin (Module.finrank ℂ K.state)
  let g (t : β) := ket (u t.1 t.2.2) ∘ₗ bra (v t.1 t.2.1)
  have hsum : (M.measurePrepare σ).toSuperoperator = Superoperator.kraus g := by
    ext A : 1
    rw [M.measurePrepare_apply]
    simp only [Superoperator.kraus, LinearMap.sum_apply, β, Fintype.sum_prod_type, g,
      Superoperator.conjugate_ket_comp_bra, hv, hu, Finset.sum_mul, Operator.trace, map_sum,
      Finset.sum_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  let e := (Fintype.equivFin {t // g t ≠ 0}).symm
  refine ⟨_, fun i => g (e i).val, hsum.trans ?_, fun i => ?_⟩
  · rw [← Superoperator.kraus_subtype_ne_zero g]
    exact (e.sum_comp (fun t => Superoperator.conjugate (g t.val))).symm
  · let t := (e i).val
    have hne : InnerProductSpace.rankOne ℂ (u t.1 t.2.2) (v t.1 t.2.1) ≠ 0 :=
      fun h => (e i).property (congrArg ContinuousLinearMap.toLinearMap h)
    obtain ⟨hu₀, hv₀⟩ := not_or.mp (mt InnerProductSpace.rankOne_eq_zero.mpr hne)
    exact Module.rank_eq_one_iff_finrank_eq_one.mp (InnerProductSpace.rank_rankOne hu₀ hv₀)

/-- A rank-one map factors through the unit ket spanning its range. -/
lemma exists_unitState_ket_comp_bra_of_finrank_range_eq_one (f : H.state →ₗ[ℂ] K.state)
    (hf : Module.finrank ℂ (LinearMap.range f) = 1) :
    ∃ u : UnitState K, f = ket u.val ∘ₗ bra (f.adjoint u.val) := by
  let b := stdOrthonormalBasis ℂ (LinearMap.range f)
  let j : Fin (Module.finrank ℂ (LinearMap.range f)) := ⟨0, by lia⟩
  let u : UnitState K := ⟨(b j).val, inner_self_eq_one_of_norm_eq_one (b.norm_eq_one j)⟩
  refine ⟨u, LinearMap.ext fun x => ?_⟩
  have hmem := LinearMap.mem_range_self f x
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hf (b j).property u.ne_zero] at hmem
  obtain ⟨c, hc : c • u.val = f x⟩ := Submodule.mem_span_singleton.mp hmem
  simp only [LinearMap.comp_apply, bra_apply, hom_ket_apply, LinearMap.adjoint_inner_left,
    ← hc, inner_smul_right, u.inner_self, mul_one]

namespace QuantumChannel

/-- Each Kraus operator of rank one supplies a POVM outcome and a pure prepared state,
with the same index as the given Kraus family. -/
theorem exists_measurePrepare_of_rankOne_kraus (Φ : QuantumChannel H K)
    (f : ι → H.state →ₗ[ℂ] K.state) (he : Φ.toSuperoperator = Superoperator.kraus f)
    (hr : ∀ i, Module.finrank ℂ (LinearMap.range (f i)) = 1) :
    ∃ (M : POVM H ι) (u : ι → UnitState K),
      (∀ i, M.op i = (f i).adjoint ∘ₗ f i) ∧
        Φ = M.measurePrepare (fun i => Density.pure (u i)) := by
  choose u hu using fun i => exists_unitState_ket_comp_bra_of_finrank_range_eq_one (f i) (hr i)
  let M : POVM H ι :=
    ⟨fun i => (f i).adjoint ∘ₗ f i, fun i => LinearMap.isPositive_adjoint_comp_self _,
      (Superoperator.isTracePreserving_kraus_iff f).mp (he ▸ Φ.tracePreserving)⟩
  refine ⟨M, u, fun _ => rfl, QuantumChannel.ext (LinearMap.ext fun A => ?_)⟩
  rw [he, Superoperator.kraus_apply, M.measurePrepare_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Superoperator.conjugate (f i) A = Operator.trace (((f i).adjoint ∘ₗ f i) * A) • _
  rw [← Superoperator.trace_conjugate, hu i, Superoperator.conjugate_ket_comp_bra,
    ← Density.op_pure, Density.trace_smul_op]

/-- A channel breaks entanglement exactly when it admits a finite Kraus representation
by operators of rank one. The empty family is allowed. -/
theorem isEntanglementBreaking_iff_exists_rankOne_kraus (Φ : QuantumChannel H K) :
    Φ.IsEntanglementBreaking ↔ ∃ (n : ℕ) (f : Fin n → H.state →ₗ[ℂ] K.state),
      Φ.toSuperoperator = Superoperator.kraus f ∧
        ∀ i, Module.finrank ℂ (LinearMap.range (f i)) = 1 := by
  constructor
  · intro h
    obtain ⟨α, _, M, σ, rfl⟩ := (isEntanglementBreaking_iff_exists_measurePrepare Φ).mp h
    exact M.exists_rankOne_kraus_measurePrepare σ
  · rintro ⟨n, f, he, hr⟩
    obtain ⟨M, u, _, rfl⟩ := Φ.exists_measurePrepare_of_rankOne_kraus f he hr
    exact M.isEntanglementBreaking_measurePrepare _

/-- A channel is represented by an empty Kraus family exactly in input dimension zero. -/
theorem eq_empty_kraus_iff [IsEmpty ι] (Φ : QuantumChannel H K)
    (f : ι → H.state →ₗ[ℂ] K.state) :
    Φ.toSuperoperator = Superoperator.kraus f ↔ Module.finrank ℂ H.state = 0 := by
  constructor
  · intro he
    have h := Φ.tracePreserving (1 : Operator H)
    simpa [he, Superoperator.kraus, Operator.trace, eq_comm] using h
  · intro hz
    have : Subsingleton H.state := Module.finrank_zero_iff.mp hz
    exact Subsingleton.elim _ _

/-- In an exact rank-one representation the index type is forced to be empty for zero
input, and trace preservation forces an index to exist for positive-dimensional input. -/
theorem isEmpty_iff_finrank_eq_zero_of_rankOne_kraus (Φ : QuantumChannel H K)
    (f : ι → H.state →ₗ[ℂ] K.state) (he : Φ.toSuperoperator = Superoperator.kraus f)
    (hr : ∀ i, Module.finrank ℂ (LinearMap.range (f i)) = 1) :
    IsEmpty ι ↔ Module.finrank ℂ H.state = 0 := by
  refine ⟨fun _ => (Φ.eq_empty_kraus_iff f).mp he, fun hz => ⟨fun i => ?_⟩⟩
  have h := (f i).finrank_range_le
  simp [hr i, hz] at h

end QuantumChannel

end

end Qudit
