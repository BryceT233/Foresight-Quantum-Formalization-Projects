/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/StabilizerCodeDimension.lean: stabilizerProduct_trace_mul_of_notMem,
stabilizerProduct_trace and stabilizedSubspace_finrank_mul. The trace argument here
uses jointProjector on register operators and applies to every sign string.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.LinearAlgebra.Matrix.PauliProduct
public import FQFP.CQM.Qudit.Measurement.Commuting
public import FQFP.QuantumProgram.Circuit.PauliString.Tomography

/-!
# Stabilizer sectors on qubit registers

Nielsen and Chuang, Proposition 10.5. Independent binary check rows halve the
trace at each step. For commuting checks this counts the dimension of each
joint eigenspace, including the code space at the all-false syndrome.
-/

@[expose] public noncomputable section

open Qudit Qudit.PauliString

namespace QuantumProgram.PauliString

variable {n m : ℕ}

/-- Products on the register retain the product of the single-site phases. -/
theorem toOperator_mul (g h : Fin n → Fin 4) :
    toOperator g * toOperator h =
      (∏ i, pauliMulPhase (g i) (h i)) • toOperator (mulIndex g h) := by
  let b := (registerBasis (ZBasis 2) n).toBasis
  apply (LinearMap.toMatrix b b).injective
  simp only [LinearMap.toMatrix_mul, map_smul, toOperator, b, LinearMap.toMatrix_toLin,
    pauliString_mul]

/-- Every Pauli observable admits a binary sign readout. -/
theorem observable_mul_self (g : Fin n → Fin 4) :
    (observable g).val * (observable g).val = 1 := by
  let b := (registerBasis (ZBasis 2) n).toBasis
  apply (LinearMap.toMatrix b b).injective
  simp only [observable_val, LinearMap.toMatrix_mul, toOperator, b, LinearMap.toMatrix_toLin,
    pauliString_mul_self, LinearMap.toMatrix_one]

variable (g : Fin m → Fin n → Fin 4) (b : Fin m → Bool)

/-- Projector for the syndrome b when the checks commute. -/
abbrev syndromeProjector : Operator (RegisterSpace n) :=
  Observable.jointProjector (fun i => observable (g i)) b

/-- Split off the first binary check in a joint syndrome projector. -/
theorem syndromeProjector_succ (f : Fin (m + 1) → Fin n → Fin 4)
    (c : Fin (m + 1) → Bool) :
    syndromeProjector f c = (2 : ℂ)⁻¹ • (syndromeProjector (Fin.tail f) (Fin.tail c) +
      (if c 0 then -1 else 1 : ℂ) •
        (syndromeProjector (Fin.tail f) (Fin.tail c) * toOperator (f 0))) := by
  rw [syndromeProjector, Observable.jointProjector, Observable.signProjector, observable_val,
    mul_smul_comm, mul_add, mul_one, mul_smul_comm]
  rfl

private theorem trace_toOperator (h : Fin n → Fin 4) :
    (toOperator h).trace = if h = 0 then (2 : ℂ) ^ n else 0 := by
  let e := (registerBasis (ZBasis 2) n).toBasis
  rw [Operator.trace, LinearMap.trace_eq_matrix_trace ℂ e]
  simp only [toOperator, e, LinearMap.toMatrix_toLin, pauliString_trace]

/-- A Pauli word outside the binary row span has zero trace against each sector. -/
theorem trace_syndromeProjector_mul_of_notMem (h : Fin n → Fin 4)
    (hh : checkRow h ∉ Submodule.span (ZMod 2) (Set.range fun i => checkRow (g i))) :
    (syndromeProjector g b * toOperator h).trace = 0 := by
  induction m generalizing h with
  | zero =>
    have hn : h ≠ 0 := by
      rintro rfl
      apply hh
      rw [show checkRow (0 : Fin n → Fin 4) = 0 from rfl]
      exact Submodule.zero_mem _
    rw [syndromeProjector, Observable.jointProjector, one_mul, trace_toOperator, ite_eq_right hn]
  | succ m ih =>
    have sub : Submodule.span (ZMod 2) (Set.range fun i : Fin m => checkRow (g i.succ)) ≤
        Submodule.span (ZMod 2) (Set.range fun i => checkRow (g i)) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨i.succ, rfl⟩
    have hz := ih (Fin.tail g) (Fin.tail b) h (fun e => hh (sub e))
    have hw := ih (Fin.tail g) (Fin.tail b) (mulIndex (g 0) h) (by
      intro e
      apply hh
      have he := sub e
      rw [checkRow_mulIndex] at he
      simpa using Submodule.sub_mem _ he (Submodule.subset_span ⟨0, rfl⟩))
    rw [syndromeProjector_succ, smul_mul_assoc, add_mul, smul_mul_assoc, mul_assoc,
      toOperator_mul, mul_smul_comm]
    simp only [Operator.trace, map_smul, map_add] at hz hw ⊢
    rw [hz, hw, smul_zero, smul_zero, add_zero, smul_zero]

/-- Independent binary rows give trace 2^n / 2^m for every syndrome. -/
theorem trace_syndromeProjector_mul_pow
    (hi : LinearIndependent (ZMod 2) (fun i => checkRow (g i))) :
    (syndromeProjector g b).trace * 2 ^ m = (2 : ℂ) ^ n := by
  induction m with
  | zero =>
    rw [syndromeProjector, Observable.jointProjector, pow_zero, mul_one, ← toOperator_zero,
      trace_toOperator, ite_eq_left rfl]
  | succ m ih =>
    have hz := trace_syndromeProjector_mul_of_notMem (Fin.tail g) (Fin.tail b) (g 0) (by
      intro e
      apply hi.notMem_span 0
      refine Submodule.span_mono ?_ e
      rintro _ ⟨i, rfl⟩
      exact ⟨i.succ, Fin.succ_ne_zero i, rfl⟩)
    have ht := ih (Fin.tail g) (Fin.tail b) (hi.comp Fin.succ (Fin.succ_injective m))
    rw [syndromeProjector_succ, Operator.trace, map_smul, map_add, map_smul]
    unfold Operator.trace at hz ht
    rw [hz, smul_zero, add_zero, smul_eq_mul, pow_succ, ← ht]
    ring

/-- The syndrome describes exactly the intersection of the indicated eigenspaces. -/
theorem range_syndromeProjector
    (hc : ∀ i j, Commute (toOperator (g i)) (toOperator (g j))) :
    LinearMap.range (syndromeProjector g b) =
      ⨅ i, Module.End.eigenspace (toOperator (g i)) (if b i then -1 else 1 : ℂ) := by
  ext v
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  simpa only [observable_val] using
    Observable.mem_range_jointProjector_iff (fun i => observable (g i)) b
      (fun i => observable_mul_self (g i)) (by simpa only [observable_val] using hc) v

/-- Each of the 2^m joint eigenspaces of independent commuting checks has the
same dimension. The multiplicative form includes m = 0 and n = 0. -/
theorem finrank_range_syndromeProjector_mul
    (hc : ∀ i j, Commute (toOperator (g i)) (toOperator (g j)))
    (hi : LinearIndependent (ZMod 2) (fun i => checkRow (g i))) :
    Module.finrank ℂ (LinearMap.range (syndromeProjector g b)) * 2 ^ m = 2 ^ n := by
  have hp : IsStarProjection (syndromeProjector g b) :=
    Observable.isStarProjection_jointProjector _ _ (fun i => observable_mul_self (g i))
      (by simpa only [observable_val] using hc)
  have ht := trace_syndromeProjector_mul_pow g b hi
  have proj := (LinearMap.isProj_range_iff_isIdempotentElem _).mpr hp.isIdempotentElem
  rw [Operator.trace, proj.trace] at ht
  exact_mod_cast ht

/-- Nielsen and Chuang, Proposition 10.5, for the simultaneous +1 eigenspace. -/
theorem finrank_stabilizerCode {k : ℕ} (hk : k ≤ n) (f : Fin (n - k) → Fin n → Fin 4)
    (hc : ∀ i j, Commute (toOperator (f i)) (toOperator (f j)))
    (hi : LinearIndependent (ZMod 2) (fun i => checkRow (f i))) :
    Module.finrank ℂ ↥(⨅ i, Module.End.eigenspace (toOperator (f i)) 1) = 2 ^ k := by
  have h := finrank_range_syndromeProjector_mul f (fun _ => false) hc hi
  rw [range_syndromeProjector _ _ hc] at h
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (n - k) by positivity)
  simpa [← pow_add, Nat.add_sub_of_le hk] using h

end QuantumProgram.PauliString
