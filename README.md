# Foresight Quantum Formalization Projects (FQFP)

FQFP is a Lean 4 library developed by a research group at Shanghai Fuxi Quantum Technology Co., Ltd.
It builds on Mathlib and [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/v4.37.0).
The modules under `FQFP/` are organized by mathematical
subject, following roughly the same layout as Mathlib.

## Project history

Bingyu Xia started this repository to formalize the opening chapters of
Chris Heunen and Jamie Vicary’s [*Categorical Quantum Mechanics: An Introduction*][cqm].

We later used DeepSeek V4 Pro through the DeepSeek harness to formalize
the product-formula error bounds in [*A Theory of Trotter Error*][childs] by
Andrew M. Childs, Yuan Su, Minh C. Tran, Nathan Wiebe, and Shuchen Zhu.
During that work, we incorporated selected results from two of Jue Xu’s Lean 4
repositories. [Lean-BCH][bch] formalizes the Baker-Campbell-Hausdorff formula
in complete normed algebras and gives explicit bounds on the remainder.
[Lean-Trotter][trotter] proves convergence rates and error bounds for the
Lie-Trotter product formula, Strang splitting, and the fourth-order Suzuki formula.

This work grew into [TrotterZoo][trotterzoo], described in
[*TrotterZoo: A Lean 4 Library for Product Formulas*][trotterzoo-paper]
by Bingyu Xia, Jue Xu, and Yue Wang. Its [catalog][trotter-catalog] links
product-formula results to their assumptions, formalization status, source
papers, and corresponding Lean declarations in FQFP.

We adapted the basic quantum information interfaces in [`FQFP/CQM/Qudit`](FQFP/CQM/Qudit)
from [Physlib’s `QuantumInfo` library][quantuminfo]. The core interfaces in
[`FQFP/QuantumProgram`](FQFP/QuantumProgram) come from
[`qedia/quantum-formal-verification`][qfv] and
[Google DeepMind’s `formal-quantum-computation`][fqc].

Several quantum information and algorithm results adapt [AxQMLib][axqm] to
FQFP's existing states, channels, instruments and programs. Each adapted file
records its sources and the upstream revision.

[axqm]: https://github.com/Axiomatic-AI/AxQMLib/tree/1bc3602193961227cad4f5fd3ae794fb584c05b6
[cqm]: https://www.cs.ox.ac.uk/files/7051/notes.pdf
[childs]: https://arxiv.org/abs/1912.08854
[bch]: https://github.com/Jue-Xu/Lean-BCH
[trotter]: https://github.com/Jue-Xu/Lean-Trotter
[trotterzoo]: https://github.com/BryceT233/TrotterZoo
[trotterzoo-paper]: https://arxiv.org/abs/2611.27359
[trotter-catalog]: https://brycet233.github.io/TrotterZoo/
[quantuminfo]: https://github.com/leanprover-community/physlib/tree/master/QuantumInfo
[qfv]: https://github.com/qedia/quantum-formal-verification
[fqc]: https://github.com/google-deepmind/formal-quantum-computation/tree/main

## Build and use

Install [Elan](https://github.com/leanprover/elan), then clone and build FQFP.
Elan selects the Lean version recorded in [`lean-toolchain`](lean-toolchain).

```sh
git clone https://github.com/BryceT233/Foresight-Quantum-Formalization-Projects.git FQFP
cd FQFP
lake exe cache get
lake cache get --package=TauCeti --mappings-only
lake build FQFP
```

The first cache command downloads Mathlib files for the revision pinned in
[`lake-manifest.json`](lake-manifest.json). The optional second command lets Lake
fetch TauCeti artifacts on demand. The build uses selected modules for trace ideals,
projections and the [Fourier transform](FQFP/QuantumProgram/Circuit/Fourier/DFT.lean).

FQFP’s theorems use only Lean’s standard axioms `propext`, `Classical.choice`,
and `Quot.sound`. To inspect a result, save the following as `Example.lean` in
the repository root and run `lake env lean Example.lean`. The first command
after the import prints the theorem’s statement and the second lists its axioms.

```lean
import FQFP.CQM.Qudit.Channel.QDrift

#check Qudit.qDriftStep_eq_ofUnitary_of_single
#print axioms Qudit.qDriftStep_eq_ofUnitary_of_single
```

<details>
<summary>Updating imports after module consolidation</summary>

The moves in this table preserve declaration names. For individual imports, keep the
`FQFP.` prefix and the module group, then replace the old suffix with the new one.
For example, `import FQFP.Algebra.Word.Table` now includes the definitions
and compatibility lemmas. These moves do not affect files that use `import FQFP`.

| Module group under `FQFP` | Previous suffixes | Current suffix |
| --- | --- | --- |
| `Algebra.Word` | `CentralBinaryTable` | [`CentralTable`](FQFP/Algebra/Word/CentralTable.lean) |
| `Algebra.Word` | `Table.Defs`, `Compatibility` | [`Table`](FQFP/Algebra/Word/Table.lean) |
| `Analysis.Normed.Algebra.BCH` | `RemainderQuartic`, `RemainderQuintic` | [`LowDegreeRemainder`](FQFP/Analysis/Normed/Algebra/BCH/LowDegreeRemainder.lean) |
| `Analysis.Normed.Algebra.BCH` | `RemainderSextic`, `RemainderSeptic`, `RemainderOctic`, `RemainderNonic` | [`HigherDegreeRemainder`](FQFP/Analysis/Normed/Algebra/BCH/HigherDegreeRemainder.lean) |
| `Analysis.Normed.Algebra.BCH` | `SymmetricQuintic`, `SymmetricSeptic` | [`SymmetricRemainder`](FQFP/Analysis/Normed/Algebra/BCH/SymmetricRemainder.lean) |
| `Analysis.Normed.Algebra.ProductFormula.Sweep` | `CellCoefficients`, `CellRemainder` | [`CellMatching`](FQFP/Analysis/Normed/Algebra/ProductFormula/Sweep/CellMatching.lean) |
| `Analysis.Normed.Algebra.ProductFormula.Sweep` | `WordBound` | [`PhysicalWords`](FQFP/Analysis/Normed/Algebra/ProductFormula/Sweep/PhysicalWords.lean) |
| `Analysis.Normed.Algebra.ProductFormula.Symmetric` | `SepticCenteredLocalError` | [`SepticLocalError`](FQFP/Analysis/Normed/Algebra/ProductFormula/Symmetric/SepticLocalError.lean) |
| `CQM.Qudit.Channel.EntanglementBreaking` | `RankOneKraus` | [`MeasurePrepare`](FQFP/CQM/Qudit/Channel/EntanglementBreaking/MeasurePrepare.lean) |
| `CQM.Qudit.Classical` | `BlockCode` | [`Code`](FQFP/CQM/Qudit/Classical/Code.lean) |
| `CQM.Qudit.ErrorCorrection` | `SubsystemNecessity` | [`Subsystem`](FQFP/CQM/Qudit/ErrorCorrection/Subsystem.lean) |
| `Carleman.TwoModeBurgers` | `EnergyLeading` | [`Closure`](FQFP/Carleman/TwoModeBurgers/Closure.lean) |
| `Carleman.TwoModeBurgers` | `Monomials` | [`Algebra`](FQFP/Carleman/TwoModeBurgers/Algebra.lean) |
| `QuantumProgram.Examples.Fourier` | `Amplitude`, `Operator` | [`Circuit`](FQFP/QuantumProgram/Examples/Fourier/Circuit.lean) |
| `QuantumProgram.Examples.Fourier` | `InverseCorrectness` | [`Inverse`](FQFP/QuantumProgram/Examples/Fourier/Inverse.lean) |
| `QuantumProgram.Examples.RUS` | `HeraldedBlock` | [`SingleQubit`](FQFP/QuantumProgram/Examples/RUS/SingleQubit.lean) |
| `QuantumProgram.Examples.RUS` | `ZeroBound` | [`BoundedSource`](FQFP/QuantumProgram/Examples/RUS/BoundedSource.lean) |
| `QuantumProgram.Examples` | `TeleportationTranscript` | [`TeleportationLOCC`](FQFP/QuantumProgram/Examples/TeleportationLOCC.lean) |
| `QuantumProgram.Semantics.Output` | `WhileFixedPoint` | [`While`](FQFP/QuantumProgram/Semantics/Output/While.lean) |

</details>

<details>
<summary>Migrating to the Mathlib and TauCeti APIs</summary>

The changes below also apply to users of `import FQFP`. Import the upstream module
directly when using declarations that FQFP only needs in proofs.

| Previous use | Replacement |
| --- | --- |
| `FQFP.Algebra.Lie.Hom` and `f.map_ad_pow_apply x y n` | Import `TauCeti.Algebra.Lie.Basic` and use `f.map_ad_pow x n y`. |
| `FQFP.Data.Fintype.Fibers` and `Fintype.exists_equiv_of_multiset_eq f g h` | Import `TauCeti.Data.Fintype.Fiber`. From `Function.exists_equiv_of_map_univ_eq h` obtain `⟨e, he⟩`, then use `congrFun he i` for the pointwise equality. |
| `involutive_dagger` and `End.star_asHom_eq_dagger` | Use `TauCeti.dagger_dagger` and `CategoryTheory.End.star_asHom`. |
| `IsIsometry.eq_dagger_comp_of_comp_eq f h` | With `CategoryTheory.DaggerCategory` open, use `TauCeti.eq_comp_dagger_of_comp_eq (IsIsometry.comp_dagger_eq_id f) h`. |
| `FQFP.one_le_logSeries_radius` and `FQFP.log_hasFPowerSeriesOnBall` | Use `NormedSpace.one_le_logSeries_radius 𝕂 A` and `NormedSpace.log_hasFPowerSeriesOnBall 𝕂 A` for the unit ball. |
| `FQFP.logSeries_radius_eq_one` and `FQFP.logSeries_radius_eq_one_real` | Use `FQFP.logSeries_radius_eq_one_of_normedAlgebra` with `(𝕂 := ℚ)` or `(𝕂 := ℝ)`. |
| `FQFP.exp_log h` and `FQFP.log_exp_of_norm_lt x h` | Use `NormedSpace.exp_log_of_norm_sub_one_lt_one h` and `NormedSpace.log_exp_of_norm_lt_log_two h`. For complete normed rational algebras, `open scoped RealScalar` supplies the real algebra. |
| `FQFP.norm_exp_le x` and `FQFP.norm_exp_sub_one_le x` | Import `TauCeti.Analysis.Normed.Algebra.Exponential` and use `TauCeti.norm_exp_le_exp_norm norm_one.le x` and `TauCeti.norm_exp_sub_one_le x`. |
| `TrotterError.exp_smul_mul_exp_smul G s t` | Import `TauCeti.Analysis.Normed.Algebra.Exponential` and use `(NormedSpace.exp_add_smul G s t).symm`. |
| `skewAdjoint.negIEquiv A` | Import `TauCeti.LinearAlgebra.Complex.Module` and use `skewAdjoint.negISMulEquiv (A := A)`. |
| `finrank_real_selfAdjoint A` | Apply `TauCeti.finrank_selfAdjoint_submodule_eq ℝ A` with the two complex scalar lemmas in [SelfAdjointFinrank](FQFP/Analysis/InnerProductSpace/SelfAdjointFinrank.lean). |

[Categorical daggers](FQFP/CategoryTheory/Dagger/Basic.lean) now use
`TauCeti.DaggerCategory`. Add `open scoped TauCeti.DaggerCategory` to use `f†`.
The name `CategoryTheory.DaggerCategory` still resolves to this class. FQFP keeps
typeclass inference for isometries and unitary arrows.

For [time-ordered evolution](FQFP/Analysis/ODE/TimeOrderedExp.lean), rewrite with
`TrotterError.dysonTerm_zero` and `TrotterError.dysonTerm_succ` in place of unfolding
`dysonTerm`. For continuous `H`, `TrotterError.timeOrderedExp_eq_dysonSeriesLeft H hH a t`
identifies the evolution with `TauCeti.dysonSeriesLeft (fun s => H (a + s)) (t - a)`.
This preserves left multiplication by the generator even when `t < a`.

</details>

## Checks

Run `python scripts/check.py` to reproduce CI. It verifies the Shor baseline,
builds the library, runs both linters and invokes
[`Integrity.lean`](scripts/Integrity.lean) to check public module coverage and
audit transitive axiom dependencies. CI also compiles the independent
[statement audits](audit/README.md) with warnings treated as errors. They
derive selected paper claims from library results and check the evidence
behind TrotterZoo's Strengthened entries.

The [quantum information index](audit/quantum.md) links statements and their
conventions to checked proofs. For an erratum the audit checks the negation
of the original claim and the corrected theorem separately. Partial results
list what remains open. See [the audit guide](audit/README.md#quantum-information)
for how to update the index.

The integrity check follows public and private imports from mathematical
foundations and rejects paths into `CQM` or `QuantumProgram`. Each quantum
audit and each library theorem it cites must declare a
[signature level](audit/README.md#signature-levels) in [quantum.json](audit/quantum.json).
The audit driver checks every `physical` signature for coordinate types, including
those hidden by project aliases. Use `concrete` for statements that intentionally
expose a representation. Proofs at both levels may use coordinates. The
`highLevelAPI` list in the integrity script protects additional public interfaces.
Diagnostics include the dependency path.

For paper releases, [replay the exported proofs](tools/kernel/README.md)
with Lean and Nanoda. The manual workflow publishes the proof terms, declaration
list, checker logs and SHA-256 digests as a GitHub Actions artifact.

Keep one-off Lean probes in `scratch/` and local regression tests in `FQFPTest/`.
Git ignores both directories. A fresh clone can run all CI checks without them.

Run `python scripts/check.py --local` to run the CI checks followed by every
`.lean` file under `FQFPTest/`, including subdirectories. This option requires
at least one local test and reports all failing files. To run one test after
building the library, use `lake env lean FQFPTest/<file>.lean`.
