/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Lie.BCH.StrangClock
public import FQFP.Algebra.Lie.BCH.LogarithmWords

/-!
# Labelled Strang stages

Keep the physical index separate from its rational half weight. Both the
schedule and the scalar coefficient of a physical word then depend only on
the number and order of the generators.
-/

@[expose] public section

namespace TrotterError

open FQFP

/-- An occurrence of a physical generator with its clock speed and physical scale. -/
structure SweepLetter (ι : Type*) where
  /-- Direction of motion along the clock. -/
  speed : ℚ
  /-- Coefficient of the indexed generator at this occurrence. -/
  scale : ℚ
  /-- Position in the physical splitting. -/
  index : ι
  deriving DecidableEq

namespace SweepLetter

variable {ι A : Type*} [Ring A] [Algebra ℚ A]

/-- The nonempty labelled Strang schedule, starting at signed speed `b`. -/
def schedule (b : ℚ) (i : ι) : List ι → List (SweepLetter ι)
  | [] => [⟨b, 1, i⟩]
  | j :: l =>
    let p : SweepLetter ι := ⟨b, (2 : ℚ)⁻¹, i⟩
    p :: schedule (-b) j l ++ [p]

/-- Realizing each indexed occurrence gives exactly the weighted clock stages. -/
theorem map_schedule (H : ι → A) (b : ℚ) (i : ι) (l : List ι) :
    (schedule b i l).map (fun p ↦ (p.speed, p.scale • H p.index)) =
      strangClockStages b ((i :: l).map H) := by
  induction l generalizing i b with
  | nil => simp [schedule, strangClockStages]
  | cons j l ih =>
    simpa [schedule, strangClockStages, List.map_append] using
      congrArg (fun t ↦ (b, (2 : ℚ)⁻¹ • H i) :: t ++ [(b, (2 : ℚ)⁻¹ • H i)]) (ih (-b) j)

/-- Speed has constant magnitude and every physical weight has magnitude at most one. -/
theorem bounds_schedule (b : ℚ) (i : ι) (l : List ι) {p : SweepLetter ι}
    (hp : p ∈ schedule b i l) : |p.speed| = |b| ∧ |p.scale| ≤ 1 := by
  induction l generalizing b i with
  | nil =>
    obtain rfl : p = ⟨b, 1, i⟩ := by simpa [schedule] using hp
    norm_num
  | cons j l ih =>
    simp only [schedule, List.cons_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hin | rfl
    · norm_num
    · simpa using ih (-b) j hin
    · norm_num

/-- Physical scalar weights can be pulled out of a nested commutator simultaneously. -/
theorem rightBracket_scale {κ : Type*} (weight : κ → ℚ) (idx : κ → ι) (H : ι → A) (w : List κ) :
    rightBracket (fun p ↦ weight p • H (idx p)) w =
      (w.map weight).prod • rightBracket H (w.map idx) := by
  match w with
  | [] => simp [rightBracket]
  | [i] => simp [rightBracket]
  | i :: j :: w =>
    change ⁅weight i • H (idx i), rightBracket _ (j :: w)⁆ = _
    rw [rightBracket_scale weight idx H (j :: w)]
    simp only [List.map_cons, List.prod_cons, rightBracket, ← smul_smul]
    simp [Ring.lie_def, smul_sub, smul_comm (weight i)]

end SweepLetter

end TrotterError

