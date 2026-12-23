/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.PauliString.Tomography
public import FQFP.CQM.Qudit.Channel.Process.Preparation
import FQFP.CQM.Qudit.State.Spectral.Basic

/-!
# Local Pauli readout

Each setting chooses a single product basis. The expectation of any compatible word
is a weighted sum over the same joint outcome distribution, even for entangled inputs.
-/

@[expose] public noncomputable section

open Qudit Qudit.PauliString
open scoped TensorProduct

namespace QuantumProgram.PauliString

variable {n : ℕ}

/-- Single-qubit Pauli observable with labels in the order I, X, Y, Z. -/
def siteObservable (m : Fin 4) : Observable Qubit :=
  ⟨(pauli m).toLin (ZBasis 2).toBasis (ZBasis 2).toBasis, by
    change ((pauli m).toLin _ _).adjoint = _
    have h : (pauli m).conjTranspose = pauli m := by
      ext i j
      rw [Matrix.conjTranspose_apply, pauli_conj_apply]
    rw [← Matrix.toLin_conjTranspose, h]⟩

private lemma inner_toLin {H : Qudit} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H.state) (M : Matrix ι ι ℂ) (i j : ι) :
    inner ℂ (b i) (M.toLin b.toBasis b.toBasis (b j)) = M i j := by
  rw [← LinearMap.toMatrixOrthonormal_apply_apply b]
  exact congrArg (fun A => A i j) (LinearMap.toMatrix_toLin b.toBasis b.toBasis M)

/-- Split the first factor off a Pauli word in register order. -/
lemma toOperator_succ (g : Fin (n + 1) → Fin 4) :
    toOperator g = Operator.tensor (siteObservable (g 0)).val (toOperator (Fin.tail g)) := by
  let b := registerBasis (ZBasis 2) (n + 1)
  apply b.toBasis.ext
  intro y
  apply InnerProductSpace.ext_inner_left_basis b.toBasis
  intro x
  have hc : inner ℂ (b x) (toOperator g (b y)) = pauliString g x y :=
    inner_toLin b (pauliString g) x y
  rw [OrthonormalBasis.coe_toBasis, hc, pauliString_apply, Fin.prod_univ_succ]
  have hb (z : Fin (n + 1) → Fin 2) :
      b z = ZBasis 2 (z 0) ⊗ₜ[ℂ] registerBasis (ZBasis 2) n (Fin.tail z) := by
    change (((ZBasis 2).tensorProduct (registerBasis (ZBasis 2) n)).reindex
      (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2))) z = _
    rw [OrthonormalBasis.reindex_apply, OrthonormalBasis.tensorProduct_apply]
    rfl
  rw [hb, hb]
  refine Eq.symm ((TensorProduct.inner_tmul ℂ (ZBasis 2 (x 0))
    ((siteObservable (g 0)).val (ZBasis 2 (y 0))) (registerBasis (ZBasis 2) n (Fin.tail x))
    (toOperator (Fin.tail g) (registerBasis (ZBasis 2) n (Fin.tail y)))).trans ?_)
  exact congrArg₂ (· * ·) (inner_toLin (ZBasis 2) (pauli (g 0)) (x 0) (y 0))
    (inner_toLin (registerBasis (ZBasis 2) n) (pauliString (Fin.tail g)) (Fin.tail x) (Fin.tail y))

/-- Each bit labels one eigenvector of the local X, Y or Z observable. -/
def readoutBasis : {n : ℕ} → (Fin n → Fin 3) →
    OrthonormalBasis (Fin n → Fin 2) ℂ (RegisterSpace n).state
  | 0, _ => registerBasis (ZBasis 2) 0
  | n + 1, s =>
    let b := (siteObservable (s 0).succ).eigenbasis.reindex (finCongr (finrank_std 2))
    (b.tensorProduct (readoutBasis (Fin.tail s))).reindex
      (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2))

/-- Joint outcome measurement of a local Pauli setting. -/
def readout (s : Fin n → Fin 3) : POVM (RegisterSpace n) (Fin n → Fin 2) :=
  POVM.ofBasis (readoutBasis s)

/-- Multiply the local eigenvalues only over the nonidentity sites of the word. -/
def score (s : Fin n → Fin 3) (g : Fin n → Fin 4) (x : Fin n → Fin 2) : ℝ :=
  ∏ i, if g i = 0 then 1 else
    (siteObservable (s i).succ).eigenvalue ((finCongr (finrank_std 2)).symm (x i))

/-- The readout basis simultaneously diagonalizes all compatible words. -/
lemma apply_readoutBasis {s : Fin n → Fin 3} {g : Fin n → Fin 4}
    (h : Observes s g) (x : Fin n → Fin 2) :
    toOperator g (readoutBasis s x) = (score s g x : ℂ) • readoutBasis s x := by
  induction n with
  | zero =>
    have hg : g = 0 := Subsingleton.elim _ _
    rw [hg, toOperator_zero]
    simp [score]
  | succ n ih =>
    have hb : readoutBasis s x =
        (siteObservable (s 0).succ).eigenbasis ((finCongr (finrank_std 2)).symm (x 0)) ⊗ₜ[ℂ]
          readoutBasis (Fin.tail s) (Fin.tail x) := by
      let b := (siteObservable (s 0).succ).eigenbasis.reindex (finCongr (finrank_std 2))
      change ((b.tensorProduct (readoutBasis (Fin.tail s))).reindex
        (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2))) x = _
      dsimp only [b]
      rw [OrthonormalBasis.reindex_apply, OrthonormalBasis.tensorProduct_apply,
        OrthonormalBasis.reindex_apply]
      rfl
    rw [toOperator_succ, score, Fin.prod_univ_succ, hb]
    refine Operator.tensor_apply_of_eigenvectors ?_ (ih (s := Fin.tail s) (g := Fin.tail g)
      (fun i => h i.succ) (Fin.tail x))
    rcases h 0 with hz | he
    · rw [hz, ite_eq_left rfl]
      simp only [siteObservable, show pauli 0 = 1 from rfl, Matrix.toLin_one, LinearMap.id_apply,
        Complex.ofReal_one, one_smul]
    · rw [he, ite_eq_right (Fin.succ_ne_zero _)]
      exact Observable.apply_eigenbasis _ _

/-- One measured distribution gives every Pauli expectation covered by the setting. -/
theorem expectation_eq_sum_readout {s : Fin n → Fin 3} {g : Fin n → Fin 4}
    (h : Observes s g) (ρ : Density (RegisterSpace n)) :
    (observable g).expectation ρ = ∑ x, score s g x * (readout s).probability ρ x := by
  rw [Observable.expectation, observable_val, Density.expectation, Density.expectationComplex,
    Operator.trace, LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ (readoutBasis s)]
  simp only [mul_apply_eq_comp, apply_readoutBasis h, map_smul, inner_smul_right, Complex.re_sum,
    Complex.re_ofReal_mul, readout, POVM.probability_ofBasis]

/-- Joint Born probabilities for a complete family of settings determine the input state. -/
theorem TomographyComplete.density_ext_readout {T : Finset (Fin n → Fin 3)}
    (hT : TomographyComplete T) {ρ σ : Density (RegisterSpace n)}
    (h : ∀ s ∈ T, ∀ x, (readout s).probability ρ x = (readout s).probability σ x) :
    ρ = σ := by
  refine hT.density_ext fun s hs g hg => ?_
  rw [expectation_eq_sum_readout hg, expectation_eq_sum_readout hg]
  simp only [h s hs]

/-- On every pure input, compare the channels by the joint distributions of the local
Pauli measurements on their outputs. -/
theorem TomographyComplete.channel_ext_readout {H : Qudit} {T : Finset (Fin n → Fin 3)}
    (hT : TomographyComplete T) {Φ Ψ : QuantumChannel H (RegisterSpace n)}
    (h : ∀ v : UnitState H, ∀ s ∈ T, ∀ x,
      (readout s).probability (Φ.map (Density.pure v)) x =
        (readout s).probability (Ψ.map (Density.pure v)) x) :
    Φ = Ψ :=
  QuantumChannel.ext_map_pure fun v => hT.density_ext_readout (h v)

/-- A complete input family and a complete set of output settings suffice together. -/
theorem TomographyComplete.channel_ext_preparations {H : Qudit} {ι : Type*}
    {v : ι → UnitState H} (hv : UnitState.IsTomographicallyComplete v)
    {T : Finset (Fin n → Fin 3)} (hT : TomographyComplete T)
    {Φ Ψ : QuantumChannel H (RegisterSpace n)}
    (h : ∀ i, ∀ s ∈ T, ∀ x,
      (readout s).probability (Φ.map (Density.pure (v i))) x =
        (readout s).probability (Ψ.map (Density.pure (v i))) x) : Φ = Ψ :=
  QuantumChannel.ext_map_preparations hv fun i => hT.density_ext_readout (h i)

/-- The register preparations in a fixed order, indexed independently of
the output register and of the unknown channel. -/
def processPreparation (m : ℕ) : Fin (4 ^ m) → UnitState (RegisterSpace m) :=
  let b := (registerBasis (ZBasis 2) m).reindex finFunctionFinEquiv
  let e : Fin (2 ^ m) × Fin (2 ^ m) ≃ Fin (4 ^ m) :=
    finProdFinEquiv.trans (finCongr (by rw [← mul_pow]; rfl))
  UnitState.tomographyPreparation b ∘ e.symm

/-- The indexed register preparations span the input operator space. -/
theorem processPreparation_complete (m : ℕ) :
    UnitState.IsTomographicallyComplete (processPreparation m) := by
  unfold processPreparation
  exact (UnitState.tomographyPreparation_complete _).comp_surjective (Equiv.surjective _)

/-- A fixed family of 4^m pure inputs distinguishes all m-to-n qubit channels using
the 3^n local settings. The probabilities are exact, with no sampling assumption. -/
theorem exists_process_tomography (m n : ℕ) :
    ∃ v : Fin (4 ^ m) → UnitState (RegisterSpace m),
      ∀ Φ Ψ : QuantumChannel (RegisterSpace m) (RegisterSpace n),
        (∀ i s x, (readout s).probability (Φ.map (Density.pure (v i))) x =
          (readout s).probability (Ψ.map (Density.pure (v i))) x) → Φ = Ψ :=
  ⟨processPreparation m, fun _ _ h =>
    tomographyComplete_univ.channel_ext_preparations (processPreparation_complete m)
      (fun i s _ x => h i s x)⟩

end QuantumProgram.PauliString
