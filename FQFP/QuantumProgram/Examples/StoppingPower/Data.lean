/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
google-deepmind/formal-quantum-computation @ a88de8ff65d78af564b2373088ca369dc95f6547
QuantumComputationDiscoveries/Algorithms/StoppingPower/Solution/PosPrep80BhmtCert.lean
(TeleSpec, telePoolSpec_2 through telePoolSpec_39, hsBranchesIdx_0 through hsBranchesIdx_5,
cHsSplit_0 through cHsSplit_5).
QuantumComputationDiscoveries/Algorithms/StoppingPower/Solution/PosPrep80VepCore.lean
(hsFlipsIdx_0 through hsFlipsIdx_5, scr20_128, wPmPar_128, rK_128).
Upstream files have no Authors line.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import Mathlib.Data.Fin.VecNotation

/-!
# Production rotation data for the StoppingPower head-shell PREP

These are the live endpoint's asymmetric 17--20 layer synthesis words, not the older
38--47 layer words in `PosPrep80VepCore`. The six instances account for 226 of the
274 T gates in the upstream head-shell preparation bound. Tables are data, not axioms.
-/

@[expose] public section

namespace QuantumProgram.StoppingPower

/-- Two synthesized words and the three conditional Pauli masks between/after them. -/
structure RotationSpec where
  /-- Word executed in reverse, with inverse gates. -/
  backward : List (Fin 4)
  /-- Middle X mask. -/
  middleX : Bool
  /-- Middle Z mask. -/
  middleZ : Bool
  /-- Forward word. -/
  forward : List (Fin 4)
  /-- Final X mask. -/
  finalX : Bool
  deriving DecidableEq

/-- Pinned production data; indices are upstream pool indices minus two. -/
def rotationTable : Fin 38 → RotationSpec
  | ⟨0, _⟩ => ⟨[0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], true, true, [0, 1, 0, 1,
      1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1], true⟩
  | ⟨1, _⟩ => ⟨[0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0], true, false, [0, 1, 1,
      0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], false⟩
  | ⟨2, _⟩ => ⟨[0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0], true, false, [0, 0, 0, 0, 1,
      1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1], false⟩
  | ⟨3, _⟩ => ⟨[0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 2], true, true, [0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0], false⟩
  | ⟨4, _⟩ => ⟨[0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 2], true, false, [0, 0, 0, 0, 0,
      1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0], false⟩
  | ⟨5, _⟩ => ⟨[1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0], false, true, [0, 1,
      0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0], false⟩
  | ⟨6, _⟩ => ⟨[1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0], false, true, [0, 0,
      0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0], true⟩
  | ⟨7, _⟩ => ⟨[0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0], true, false, [0, 0,
      1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0], true⟩
  | ⟨8, _⟩ => ⟨[1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0], false, true, [0, 1,
      1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], false⟩
  | ⟨9, _⟩ => ⟨[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0], false, false, [0, 0,
      1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0], false⟩
  | ⟨10, _⟩ => ⟨[0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0], false, false, [0, 0,
      0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0], false⟩
  | ⟨11, _⟩ => ⟨[0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0], true, false, [0, 1,
      1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], true⟩
  | ⟨12, _⟩ => ⟨[0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0], false, true, [0, 1,
      1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1], true⟩
  | ⟨13, _⟩ => ⟨[0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0], true, false, [0, 1,
      1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0], true⟩
  | ⟨14, _⟩ => ⟨[1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0], false, false, [0, 0,
      1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0], false⟩
  | ⟨15, _⟩ => ⟨[0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0], true, false, [0, 0,
      1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1], true⟩
  | ⟨16, _⟩ => ⟨[0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], true, true, [0, 1,
      0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1], true⟩
  | ⟨17, _⟩ => ⟨[0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0], true, false, [0, 0,
      0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], true⟩
  | ⟨18, _⟩ => ⟨[0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0], true, false, [0, 0,
      1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], true⟩
  | ⟨19, _⟩ => ⟨[0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 3], true, true, [0, 0, 0, 0,
      0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1], false⟩
  | ⟨20, _⟩ => ⟨[0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 3], false, true, [0, 0, 0, 0,
      0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0], false⟩
  | ⟨21, _⟩ => ⟨[0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1], false, true, [0, 0, 1, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], false⟩
  | ⟨22, _⟩ => ⟨[0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0], false, true, [0, 0, 0, 1,
      0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1], false⟩
  | ⟨23, _⟩ => ⟨[0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1], true, false, [0, 0, 0, 1,
      1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1], false⟩
  | ⟨24, _⟩ => ⟨[0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1], true, true, [0, 0, 0, 0,
      0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], false⟩
  | ⟨25, _⟩ => ⟨[0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 3], true, true, [0, 0, 0, 1,
      0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1], false⟩
  | ⟨26, _⟩ => ⟨[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1], true, true, [0, 0, 0, 0,
      1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0], false⟩
  | ⟨27, _⟩ => ⟨[0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1], true, false, [0, 0, 0, 0,
      0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1], false⟩
  | ⟨28, _⟩ => ⟨[0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0], false, true, [0, 0, 0, 0,
      0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], false⟩
  | ⟨29, _⟩ => ⟨[0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1], true, true, [0, 0, 0, 1,
      0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0], false⟩
  | ⟨30, _⟩ => ⟨[0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0], true, false, [0, 0, 0, 0,
      0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0], false⟩
  | ⟨31, _⟩ => ⟨[0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 3], true, true, [0, 0, 0, 0,
      0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1], false⟩
  | ⟨32, _⟩ => ⟨[0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0], true, false, [0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1], false⟩
  | ⟨33, _⟩ => ⟨[0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 2], true, true, [0, 0, 0, 0,
      0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1], false⟩
  | ⟨34, _⟩ => ⟨[0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0], true, true, [0, 0, 0, 0,
      0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1], false⟩
  | ⟨35, _⟩ => ⟨[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0], true, false, [0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0], false⟩
  | ⟨36, _⟩ => ⟨[0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0], true, false, [0, 0, 0, 0,
      0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1], false⟩
  | _ => ⟨[0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 3], true, false, [0, 0, 1, 1,
      0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0], false⟩

/-- Number of layers in each of the six production multiplexors. -/
def layerCount : Fin 6 → ℕ := ![19, 19, 17, 20, 20, 18]

/-- Control-wire offsets and synthesis pool indices (relative to pool entry two). -/
def branchTable : Fin 6 → List (Fin 20 × Fin 38)
  | 0 => [(0, 0)]
  | 1 => [(0, 1)]
  | 2 => [(0, 2), (2, 3), (1, 4)]
  | 3 => [(0, 5), (3, 6), (2, 7), (4, 8), (1, 9)]
  | 4 => [(0, 10), (6, 11), (3, 12), (7, 13), (2, 14), (8, 15),
      (4, 16), (9, 17), (10, 18)]
  | 5 => [(0, 19), (11, 20), (6, 21), (12, 22), (3, 23), (13, 24),
      (7, 25), (14, 26), (2, 27), (15, 28), (8, 29), (16, 30), (4, 31), (17, 32),
      (9, 33), (18, 34), (10, 35), (19, 36), (5, 37)]

/-- Final flips inherited by the live endpoint from the original PREP layout. -/
def flipTable : Fin 6 → List (Fin 20)
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => [1]
  | 5 => [1]

end QuantumProgram.StoppingPower
