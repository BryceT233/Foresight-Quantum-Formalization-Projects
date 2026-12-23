/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine
public import FQFP.QuantumProgram.Circuit.StraightLine.Pass

/-!
# Operator-norm budgets for straight-line optimization

Rational upper bounds let the optimizer decide budget acceptance without evaluating an
operator norm. Each candidate carries its bound through sequencing and exact postprocessing.
-/

@[expose] public section

open Qudit

namespace QuantumProgram.StraightLine

variable {G : Type*} {H : Qudit} {act : G → UnitaryProgram H}

/-- Operator-norm error bounded by a nonnegative rational certificate. -/
def Within (act : G → UnitaryProgram H) (ε : ℚ≥0) (ys xs : List G) : Prop :=
  ‖denote act ys - denote act xs‖ ≤ (ε : ℝ)

namespace Within

variable {xs ys zs us vs : List G} {ε δ : ℚ≥0}

/-- Exact operator identities have zero error. -/
theorem of_exact (h : denote act ys = denote act xs) : Within act 0 ys xs := by
  simp [Within, h]

/-- An unused part of a budget may be carried forward. -/
theorem mono (h : Within act ε ys xs) (hle : ε ≤ δ) : Within act δ ys xs :=
  le_trans h (by exact_mod_cast hle)

/-- Error bounds add along successive replacements. -/
theorem trans (h : Within act ε zs ys) (k : Within act δ ys xs) :
    Within act (ε + δ) zs xs := by
  exact_mod_cast (norm_sub_le_norm_sub_add_norm_sub _ (denote act ys) _).trans (add_le_add h k)

/-- Errors of independently rewritten consecutive blocks add in execution order. -/
theorem append (h : Within act ε ys xs) (k : Within act δ vs us) :
    Within act (ε + δ) (ys ++ vs) (xs ++ us) := by
  unfold Within
  rw [denote_append, denote_append, add_comm ε δ]
  exact_mod_cast (TrotterError.unitary_mul_error
    (program act vs).unitaryOperator (program act ys).unitaryOperator
    (program act us).unitaryOperator (program act xs).unitaryOperator).trans (add_le_add k h)

/-- An exact prefix and suffix preserve the local error budget. -/
theorem inContext (h : Within act ε ys xs) (pre post : List G) :
    Within act ε (pre ++ ys ++ post) (pre ++ xs ++ post) := by
  simpa using (((of_exact (act := act) (xs := pre) rfl).append h).append
    (of_exact (act := act) (xs := post) rfl))

/-- Expand two implementations of one plan, charging the certified error of each block
as often as it runs. The budget can be computed without building either list. -/
theorem expand {Gate : Type*} (c : StructuredCircuit Gate) {new old : Gate → List G}
    {price : Gate → ℚ≥0} (h : ∀ g, Within act (price g) (new g) (old g)) :
    Within act (c.weightedCost price) (c.expand new) (c.expand old) := by
  unfold Within
  rw [denote_expand act old]
  exact (denote_expand_error_le act new (fun g => program act (old g))
    (fun g => price g) h c).trans_eq
      (c.map_weightedCost (NNRat.castHom ℝ).toAddMonoidHom price).symm

/-- Repeating a replacement charges its certified budget once per copy. -/
theorem replicate (h : Within act ε ys xs) (k : ℕ) :
    Within act (k * ε) (List.replicate k ys).flatten (List.replicate k xs).flatten := by
  rw [← nsmul_eq_mul]
  exact expand (.repeat k (.gate ())) (new := fun _ => ys) (old := fun _ => xs)
    (price := fun _ => ε) (fun _ => h)

end Within

/-- A candidate and its certified upper bound relative to the source circuit. -/
structure Approximation (act : G → UnitaryProgram H) (xs : List G) where
  /-- Replacement instructions. -/
  gates : List G
  /-- Certified error charged for this candidate. -/
  used : ℚ≥0
  /-- Operator-norm certificate. -/
  sound : Within act used gates xs

namespace Approximation

variable {xs : List G}

/-- Assemble certified block replacements into one candidate for the entire plan. -/
def expand {Gate : Type*} (c : StructuredCircuit Gate) (emit : Gate → List G)
    (a : ∀ g, Approximation act (emit g)) : Approximation act (c.expand emit) :=
  ⟨c.expand (fun g => (a g).gates), c.weightedCost (fun g => (a g).used),
    Within.expand c (fun g => (a g).sound)⟩

/-- Lift an exact pass result at zero cost. -/
def exactResult (ys : List G) (h : denote act ys = denote act xs) : Approximation act xs :=
  ⟨ys, 0, Within.of_exact h⟩

/-- Charge the sum of both bounds when optimizing a candidate further. -/
def andThen (a : Approximation act xs) (b : Approximation act a.gates) : Approximation act xs :=
  ⟨b.gates, b.used + a.used, b.sound.trans a.sound⟩

/-- Apply an exact pass after an approximation without changing the charged bound. -/
def postprocess (a : Approximation act xs)
    (p : Pass (List G) (fun ys xs => denote act ys = denote act xs)) : Approximation act xs :=
  ⟨p.run a.gates, a.used, by simpa only [Within, p.sound a.gates] using a.sound⟩

end Approximation

/-- Try bounded-error head rewrites on the optimized suffix. A miss or an unaffordable hit
retains the gate and all previously accepted changes. -/
def optimizeApproxRules (rule : ∀ g tail, Option (Approximation act (g :: tail))) (budget : ℚ≥0) :
    (xs : List G) → {a : Approximation act xs // a.used ≤ budget}
  | [] => ⟨.exactResult [] rfl, zero_le⟩
  | g :: xs =>
    let tail := optimizeApproxRules rule budget xs
    let keep : Approximation act (g :: xs) :=
      ⟨g :: tail.val.gates, tail.val.used, by
        simpa using (Within.of_exact (act := act) (xs := [g]) rfl).append tail.val.sound⟩
    match rule g tail.val.gates with
    | none => ⟨keep, tail.property⟩
    | some hit =>
      let a := keep.andThen hit
      if h : a.used ≤ budget then ⟨a, h⟩ else ⟨keep, tail.property⟩

/-- Keep a certified candidate within budget, falling back to the original at zero charge. -/
def optimizeApprox (candidate : ∀ xs, Approximation act xs) (budget : ℚ≥0) (xs : List G) :
    {a : Approximation act xs // a.used ≤ budget} :=
  let a := candidate xs
  if h : a.used ≤ budget then ⟨a, h⟩
  else ⟨.exactResult xs rfl, zero_le⟩

/-- A budget-checked optimizer as a pass, also usable with whole-circuit depth acceptance. -/
def approximatePass (candidate : ∀ xs, Approximation act xs) (budget : ℚ≥0) :
    Pass (List G) (Within act budget) where
  run xs := (optimizeApprox candidate budget xs).val.gates
  sound xs := by
    let a := optimizeApprox candidate budget xs
    exact a.val.sound.mono a.property

end QuantumProgram.StraightLine
