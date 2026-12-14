/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/MeasuredQftOuterStep.lean: replace terminal wire swaps by classical relabelling.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Fourier.Operator
public import FQFP.CQM.Qudit.Measurement.POVM

/-! # Computational readout of the forward Fourier circuit -/

@[expose] public noncomputable section

open CategoryTheory Qudit

namespace QuantumProgram.FourierIteration

/-- The forward Fourier stages with the terminal swaps omitted. -/
def stagesProgram (n : ℕ) [NeZero n] : UnitaryProgram (Memory n) :=
  .gatePrefix (stageProgram n) n

/-- At computational readout the mirror gates can be implemented by reversing the reported word. -/
theorem probability_qftGate_eq_stages (n : ℕ) [NeZero n] (ρ : Density (Memory n))
    (y : Fin n → Fin 2) :
    (POVM.ofBasis (registerBasis (ZBasis 2) n)).probability (ρ.map (qftGate n)) y =
      (POVM.ofBasis (registerBasis (ZBasis 2) n)).probability
        (ρ.map (stagesProgram n).denoteHom) (y ∘ Fin.rev) := by
  let R := UnitaryProgram.gatePrefix (mirrorGate n) (n / 2)
  let b := registerBasis (ZBasis 2) n
  have hm : R.denoteHom.hom (b (y ∘ Fin.rev)) = b y := by
    rw [registerBasis_apply, registerBasis_apply]
    change (UnitaryProgram.gatePrefix (mirrorGate n) (n / 2)).toOperator
      (product (fun i => UnitState.ofBasis (ZBasis 2) (y i.rev))).val =
        (product (fun i => UnitState.ofBasis (ZBasis 2) (y i))).val
    simpa only [Function.comp_def, Fin.rev_rev] using
      mirrorPrefix_product (fun i => UnitState.ofBasis (ZBasis 2) (y i.rev))
  have hg : qftGate n = (stagesProgram n).denoteHom ≫ R.denoteHom := by
    apply Qudit.hom_ext
    exact (qftCirOp_eq_qftOp n).symm
  simp only [hg, Density.map_comp, POVM.probability_ofBasis]
  change (inner ℂ (b y) (((ρ.map (stagesProgram n).denoteHom).map R.denoteHom).op (b y))).re = _
  rw [← hm, Density.op_map_apply]
  rw [inner_map_map_of_isIsometry]

end QuantumProgram.FourierIteration
