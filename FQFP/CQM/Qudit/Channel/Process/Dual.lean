/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Process.Environment

/-!
# Heisenberg duality of completely positive processes

The dual is characterized by the trace pairing on all operators. Its construction uses
Kraus completeness, but uniqueness makes the result independent of that representation.
It defines a dagger on `CPQudit`. Trace preservation is dual to unitality.

## Main definitions and results

* `Qudit.CPMap.dual`: the Heisenberg dual of a completely positive map.
* `Qudit.CPMap.trace_dual`: duality for the bilinear trace pairing.
* `Qudit.CPMap.dual_toSuperoperator_eq_kraus`: Kraus operators for the dual.
* `Qudit.CPMap.dual_dual`: duality is involutive.
* `Qudit.CPMap.isTracePreserving_iff_dual_one`: trace preservation is unitality of the dual.
* `Qudit.QuantumChannel.pullbackEffect_comp`: pullbacks compose in reverse channel order.
-/

@[expose] public section

open scoped TauCeti.DaggerCategory

open CategoryTheory MonoidalCategory DaggerCategory

namespace Qudit

noncomputable section

namespace Superoperator

/-- A global unit-modulus phase disappears in CP semantics. -/
lemma conjugate_smul_of_norm_eq_one {H K : Qudit} (f : H.state →ₗ[ℂ] K.state)
    (c : ℂ) (hc : ‖c‖ = 1) : conjugate (c • f) = conjugate f := by
  ext A x
  simp only [conjugate_apply, map_smulₛₗ, LinearMap.comp_apply,
    LinearMap.smul_apply, smul_smul, RingHom.id_apply]
  rw [mul_comm, Complex.mul_conj', hc]
  simp

/-- Moving a pure process across the trace pairing takes its adjoint. -/
lemma trace_conjugate_adjoint {H K : Qudit} (f : H.state →ₗ[ℂ] K.state)
    (A : Operator H) (B : Operator K) :
    (conjugate f.adjoint B * A).trace = (B * conjugate f A).trace := by
  simpa only [conjugate_apply, LinearMap.adjoint_adjoint, Module.End.mul_eq_comp,
    LinearMap.comp_assoc] using
    (LinearMap.trace_comp_comm' f.adjoint (B ∘ₗ f ∘ₗ A)).symm

/-- Adjoint Kraus operators give the dual of a finite Kraus process. -/
lemma trace_kraus_adjoint {H K : Qudit} {ι : Type*} [Fintype ι]
    (f : ι → H.state →ₗ[ℂ] K.state) (A : Operator H) (B : Operator K) :
    (kraus (fun i => (f i).adjoint) B * A).trace = (B * kraus f A).trace := by
  simp only [kraus, LinearMap.sum_apply, Finset.sum_mul, Finset.mul_sum, Operator.trace, map_sum]
  exact Finset.sum_congr rfl fun i _ => trace_conjugate_adjoint (f i) A B

end Superoperator

namespace CPMap

variable {H K : Qudit}

/-- The full-matrix CP condition is equivalent to positive Choi data in any chosen
orthonormal coordinates. No claim about general Frobenius algebra objects is made. -/
def choiPositiveEquiv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H.state) :
    CPMap H K ≃ {Φ : Superoperator H K // (Superoperator.choi b Φ).IsPositive} where
  toFun f := ⟨f.toSuperoperator, f.completelyPositive.choi_positive b⟩
  invFun f := ⟨f.val, (Superoperator.isCompletelyPositive_iff_choi_positive b f.val).mpr f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every CP process has a CP trace-pairing dual. -/
lemma exists_dual (f : CPMap H K) :
    ∃ g : CPMap K H, ∀ A B,
      (g.toSuperoperator B * A).trace = (B * f.toSuperoperator A).trace := by
  obtain ⟨n, a, ha⟩ := f.completelyPositive.exists_kraus
  refine ⟨⟨Superoperator.kraus (fun i => (a i).adjoint),
    Superoperator.isCompletelyPositive_kraus _⟩, ?_⟩
  intro A B
  rw [ha]
  exact Superoperator.trace_kraus_adjoint a A B

/-- The Heisenberg dual, uniquely determined by the trace pairing. -/
def dual (f : CPMap H K) : CPMap K H := f.exists_dual.choose

/-- The defining trace-pairing identity, for arbitrary operators. -/
lemma trace_dual (f : CPMap H K) (A : Operator H) (B : Operator K) :
    (f.dual.toSuperoperator B * A).trace = (B * f.toSuperoperator A).trace :=
  f.exists_dual.choose_spec A B

/-- Pairing with the dual at one computes the trace of the output. -/
lemma trace_dual_one (f : CPMap H K) (A : Operator H) :
    (f.dual.toSuperoperator 1 * A).trace = (f.toSuperoperator A).trace := by
  rw [trace_dual, one_mul]

/-- The trace pairing characterizes the dual among all linear maps on operators. -/
lemma dual_toSuperoperator_eq_iff (f : CPMap H K) (g : Superoperator K H) :
    f.dual.toSuperoperator = g ↔ ∀ A B, (g B * A).trace = (B * f.toSuperoperator A).trace := by
  constructor
  · rintro rfl
    exact f.trace_dual
  · intro h
    apply LinearMap.ext
    intro B
    exact Operator.ext_trace fun A ↦ (f.trace_dual A B).trans (h A B).symm

/-- Characterize the dual without reference to a chosen Kraus decomposition. -/
lemma dual_eq_iff (f : CPMap H K) (g : CPMap K H) :
    f.dual = g ↔ ∀ A B,
      (g.toSuperoperator B * A).trace = (B * f.toSuperoperator A).trace := by
  rw [CPMap.ext_iff, dual_toSuperoperator_eq_iff]

/-- Taking the Heisenberg dual takes the adjoint of each Kraus operator. -/
lemma dual_toSuperoperator_eq_kraus {ι : Type*} [Fintype ι] (f : CPMap H K)
    {a : ι → H.state →ₗ[ℂ] K.state} (ha : f.toSuperoperator = Superoperator.kraus a) :
    f.dual.toSuperoperator = Superoperator.kraus (fun i ↦ (a i).adjoint) := by
  apply (f.dual_toSuperoperator_eq_iff _).mpr
  rw [ha]
  exact Superoperator.trace_kraus_adjoint a

/-- Taking the Heisenberg dual twice returns the original CP process. -/
@[simp]
lemma dual_dual (f : CPMap H K) : f.dual.dual = f := by
  apply (dual_eq_iff _ _).mpr
  intro B A
  rw [Operator.trace, LinearMap.trace_mul_comm]
  exact (f.trace_dual A B).symm.trans (LinearMap.trace_mul_comm ℂ _ _)

/-- The identity process is self-dual. -/
lemma dual_id (H : Qudit) : (id H).dual = id H :=
  (dual_eq_iff _ _).mpr fun _ _ => rfl

/-- Duality reverses the order of composition. -/
lemma dual_comp {L : Qudit} (g : CPMap K L) (f : CPMap H K) :
    (g.comp f).dual = f.dual.comp g.dual := by
  apply (dual_eq_iff _ _).mpr
  intro A B
  exact (f.trace_dual A (g.dual.toSuperoperator B)).trans (g.trace_dual (f.toSuperoperator A) B)

/-- The trace pairing factors on product operators, so duality preserves tensor products. -/
lemma dual_tensor {L M : Qudit} (f : CPMap H K) (g : CPMap L M) :
    (f.tensor g).dual = f.dual.tensor g.dual := by
  apply (dual_eq_iff _ _).mpr
  intro A B
  induction A using Operator.tensor_induction_on with
  | hadd X Y hX hY =>
    simpa only [Operator.trace, map_add, mul_add] using congrArg₂ (· + ·) hX hY
  | htensor X Y =>
    induction B using Operator.tensor_induction_on with
    | hadd U V hU hV =>
      simpa only [Operator.trace, map_add, add_mul] using congrArg₂ (· + ·) hU hV
    | htensor U V =>
      simp only [CPMap.tensor, Superoperator.tensor_apply, Operator.tensor_mul_tensor,
        Operator.trace_tensor, f.trace_dual, g.trace_dual]

/-- Trace preservation is equivalent to unitality of the Heisenberg dual. -/
lemma isTracePreserving_iff_dual_one (f : CPMap H K) :
    f.toSuperoperator.IsTracePreserving ↔ f.dual.toSuperoperator 1 = 1 := by
  simp only [Operator.ext_iff_trace_mul_right, f.trace_dual_one, one_mul,
    Superoperator.IsTracePreserving]

end CPMap

/-- The Heisenberg dual of a quantum channel preserves the identity operator. -/
lemma QuantumChannel.dual_one {H K : Qudit} (Φ : QuantumChannel H K) :
    Φ.toCPMap.dual.toSuperoperator 1 = 1 :=
  Φ.toCPMap.isTracePreserving_iff_dual_one.mp Φ.tracePreserving

/-- Pull a bounded effect on the output system back to the input system. -/
def QuantumChannel.pullbackEffect {H K : Qudit} (Φ : QuantumChannel H K)
    (E : Set.Icc (0 : Operator K) 1) : Set.Icc (0 : Operator H) 1 :=
  ⟨Φ.toCPMap.dual.toSuperoperator E, Φ.toCPMap.dual.map_nonneg E.property.1,
    (Φ.toCPMap.dual.monotone E.property.2).trans_eq Φ.dual_one⟩

namespace CPQudit

instance : DaggerCategory CPQudit where
  dagger f := f.dual
  dagger_comp f g := g.dual_comp f
  dagger_id H := CPMap.dual_id H.toQudit
  dagger_dagger f := f.dual_dual

/-- The CP dagger extends the pure adjoint. -/
lemma dagger_pure {H K : Qudit} (f : H ⟶ K) : (pure.map f)† = pure.map f† := by
  apply (CPMap.dual_eq_iff _ _).mpr
  intro A B
  exact Superoperator.trace_conjugate_adjoint f.hom A B

/-- The adjoint of discarding prepares the unnormalized identity operator. -/
lemma dagger_discard_apply (H : CPQudit) (B : Operator (of ℂ)) :
    (discard H)†.toSuperoperator B = B.trace • (1 : Operator H.toQudit) := by
  apply Operator.ext_trace
  intro A
  change ((discard H).dual.toSuperoperator B * A).trace = _
  rw [(discard H).trace_dual]
  change (B * Superoperator.discard H.toQudit A).trace = _
  rw [Superoperator.discard_apply]
  simp only [mul_smul_comm, mul_one, smul_mul_assoc, one_mul, Operator.trace, map_smul,
    smul_eq_mul, mul_comm]

/-- The Heisenberg dual respects independent tensor products. -/
lemma dagger_tensor {H K L M : CPQudit} (f : H ⟶ K) (g : L ⟶ M) :
    (f ⊗ₘ g)† = f† ⊗ₘ g† :=
  f.dual_tensor g

/-- The pure functor takes unitary processes to unitary CP processes. -/
instance isUnitary_pure {H K : Qudit} (f : H ⟶ K) [IsUnitary f] :
    IsUnitary (pure.map f) where
  comp_dagger_eq_id := by
    rw [dagger_pure, ← pure.map_comp, IsIsometry.comp_dagger_eq_id, pure.map_id]
  dagger_comp_eq_id := by
    rw [dagger_pure, ← pure.map_comp, IsUnitary.dagger_comp_eq_id, pure.map_id]

instance : MonoidalDaggerCategory CPQudit where
  dagger_tensor := dagger_tensor
  isUnitary_associator H K L := isUnitary_pure (α_ H.toQudit K.toQudit L.toQudit).hom
  isUnitary_leftUnitor H := isUnitary_pure (λ_ H.toQudit).hom
  isUnitary_rightUnitor H := isUnitary_pure (ρ_ H.toQudit).hom

instance : SymmetricMonoidalDaggerCategory CPQudit where
  isUnitary_braiding H K := isUnitary_pure (β_ H.toQudit K.toQudit).hom

/-- A pure process preserves the trace exactly when it is an isometry. -/
lemma isCausal_pure_iff {H K : Qudit} (f : H ⟶ K) :
    IsCausal (pure.map f) ↔ IsIsometry f :=
  separatesPure.isCausal_map_iff f

end CPQudit

namespace QuantumChannel

variable {H K L : Qudit}

/-- Pullback along the identity channel fixes every bounded effect. -/
lemma pullbackEffect_id (H : Qudit) (E : Set.Icc (0 : Operator H) 1) :
    (id H).pullbackEffect E = E :=
  Subtype.ext (congrArg (fun f => f.toSuperoperator E.val) (CPMap.dual_id H))

/-- Pulling an effect back along a composite pulls it back along the second channel first. -/
lemma pullbackEffect_comp (Ψ : QuantumChannel K L) (Φ : QuantumChannel H K)
    (E : Set.Icc (0 : Operator L) 1) :
    (Ψ.comp Φ).pullbackEffect E = Φ.pullbackEffect (Ψ.pullbackEffect E) :=
  Subtype.ext (congrArg (fun f => f.toSuperoperator E.val) (Ψ.toCPMap.dual_comp Φ.toCPMap))

end QuantumChannel

end

end Qudit
