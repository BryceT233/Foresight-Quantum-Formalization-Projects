/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Parametric.EulerAngles

/-!
# Symbolic Euler parameters for single-wire circuits

A word records gates in execution order by appending to its prefix. Its four output angles
share this word. Circuit construction needs only syntax; the exact real interpretation
multiplies two complex coordinates per gate and extracts the Euler angles at the end.
-/

@[expose] public section

open Complex
open scoped ComplexConjugate

namespace QuantumProgram.Parametric

/-- Parameters of the six-instruction Euler circuit in the native H and phase basis. -/
inductive EulerComponent where
  | scalar | first | middle | last

mutual
  /-- Exact phase syntax, including angles obtained by single-wire resynthesis. -/
  inductive PhaseAngle where
    | radians (a : ℝ)
    | piMul (q : ℚ)
    | halfPi
    | negHalfPi
    | sum (a b : PhaseAngle)
    | euler (part : EulerComponent) (word : EulerWord)

  /-- A single-wire word with its scalar phases, built in execution order. -/
  inductive EulerWord where
    | nil
    | hadamard (prefixWord : EulerWord)
    | phase (prefixWord : EulerWord) (angle : PhaseAngle)
    | scalar (prefixWord : EulerWord) (angle : PhaseAngle)
end

/-- A scalar angle and the two complex coordinates of the determinant-one part. -/
structure EulerCoordinates where
  /-- Scalar angle. -/
  angle : ℝ
  /-- Bottom-right matrix entry after removing the scalar. -/
  z : ℂ
  /-- Top-right matrix entry after removing the scalar and multiplying by i. -/
  w : ℂ

namespace EulerCoordinates

/-- Coordinates of two consecutive words, with the first argument executed first. -/
def thenGate (p q : EulerCoordinates) : EulerCoordinates :=
  ⟨p.angle + q.angle, q.z * p.z - conj q.w * p.w, conj q.z * p.w + q.w * p.z⟩

/-- Hadamard has determinant minus one and contributes a scalar quarter turn. -/
noncomputable def hadamard : EulerCoordinates :=
  ⟨Real.pi / 2, I * (Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹⟩

/-- Coordinates of a native phase shift. -/
noncomputable def phase (a : ℝ) : EulerCoordinates := ⟨a / 2, exp ((a / 2 : ℝ) * I), 0⟩

/-- Fold the scalar of the middle X rotation into the one emitted scalar gate. -/
noncomputable def parameter (p : EulerCoordinates) (part : EulerComponent) : ℝ :=
  let e := EulerAngles.ofCoordinates p.angle p.z p.w
  match part with
  | .scalar => e.global - e.middle / 2
  | .first => e.first
  | .middle => e.middle
  | .last => e.last

end EulerCoordinates

mutual
  /-- Interpret an exact phase expression in radians. -/
  noncomputable def PhaseAngle.value : PhaseAngle → ℝ
    | .radians a => a
    | .piMul q => q * Real.pi
    | .halfPi => Real.pi / 2
    | .negHalfPi => -Real.pi / 2
    | .sum a b => a.value + b.value
    | .euler part word => word.coordinates.parameter part

  /-- Compute a word's phase-exact two-coordinate representation. -/
  noncomputable def EulerWord.coordinates : EulerWord → EulerCoordinates
    | .nil => ⟨0, 1, 0⟩
    | .hadamard w => w.coordinates.thenGate .hadamard
    | .phase w a => w.coordinates.thenGate (.phase a.value)
    | .scalar w a => {w.coordinates with angle := w.coordinates.angle + a.value}
end

end QuantumProgram.Parametric
