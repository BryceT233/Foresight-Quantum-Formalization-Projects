/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-
leanprover-community/physlib @ adccea9195c7c347a5f8cde1ddf6874f89ea6a9a
QuantumInfo/ClassicalInfo/Capacity.lean: list encoders and decoders, and fixed-length codes.
leanprover-community/physlib @ 75b21373e4186e9ba004fcd09d7dc6b23001565c
QuantumInfo/ClassicalInfo/Capacity.lean: formalization of the informal BlockCode specification.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Classical.Channel

/-!
# Classical codes on a memoryless channel

An encoder and decoder may change word lengths. For a fixed-length code, the output
length of each map depends only on its input length.

A block code encodes groups of `m` symbols into groups of `n` symbols. The embedding
`ι` describes reception without noise. Both list operations return the empty list when
their input ends in a partial block.
-/

@[expose] public noncomputable section

open Convexity

namespace Qudit

/-- A classical code with message alphabet `A` and channel alphabets `I` and `O`. -/
structure ClassicalCode (A I O : Type*) where
  /-- Encode a message for transmission. -/
  encode : List A → List I
  /-- Decode the received symbols into a message. -/
  decode : List O → List A

/-- A code whose encoded and decoded lengths depend only on the respective input lengths. -/
structure FixedLengthCode (A I O : Type*) extends ClassicalCode A I O where
  /-- Length of the encoding of an `n`-symbol message. -/
  encodedLength : ℕ → ℕ
  /-- The encoder realizes the prescribed length function on every message. -/
  length_encode (xs : List A) : (encode xs).length = encodedLength xs.length
  /-- Length of the decoding of an `n`-symbol received word. -/
  decodedLength : ℕ → ℕ
  /-- The decoder realizes the prescribed length function on every received word. -/
  length_decode (ys : List O) : (decode ys).length = decodedLength ys.length

variable {A I O : Type*} [Fintype O]

/-- Distribution of decoded messages after encoding, independent transmission, and decoding. -/
def ClassicalCode.transmit (code : ClassicalCode A I O) (C : MemorylessChannel I O)
    (xs : List A) : StdSimplex ℝ (List A) :=
  (C.onList (code.encode xs)).map (fun y => code.decode (List.ofFn y))

/-- On a deterministic channel the receiver decodes the pointwise image of the encoded word. -/
@[simp]
lemma ClassicalCode.transmit_ofFunction (code : ClassicalCode A I O) (f : I → O) (xs : List A) :
    code.transmit (.ofFunction f) xs = .single (code.decode ((code.encode xs).map f)) := by
  simp [ClassicalCode.transmit, MemorylessChannel.onList, ← List.map_ofFn, List.ofFn_get]

/-- Even on a noisy channel a fixed-length code has a deterministic decoded length. -/
lemma FixedLengthCode.map_length_transmit (code : FixedLengthCode A I O) (C : MemorylessChannel I O)
    (xs : List A) :
    (code.transmit C xs).map List.length =
      .single (code.decodedLength (code.encodedLength xs.length)) := by
  rw [ClassicalCode.transmit, ← StdSimplex.map_comp]
  simpa only [Function.comp_def, code.length_decode, List.length_ofFn, code.length_encode] using
    (StdSimplex.map_const (C.onList (code.encode xs))
      (code.decodedLength (code.encodedLength xs.length)))

end Qudit

end

/-! ## Fixed-size blocks -/

@[expose] public section

namespace Qudit

/-- A fixed-size encoder and decoder that recover each block under noiseless reception. -/
structure BlockCode (A : Type*) {I O : Type*} (ι : I ↪ O) (m n : ℕ+) where
  /-- Encode one message block. -/
  encodeBlock : (Fin m → A) → Fin n → I
  /-- Decode one received block. -/
  decodeBlock : (Fin n → O) → Fin m → A
  /-- Receiving the encoded symbols without noise recovers the input block. -/
  decode_encode (x : Fin m → A) : decodeBlock (ι ∘ encodeBlock x) = x

namespace BlockCode

variable {A B I O : Type*} {ι : I ↪ O} {m n : ℕ+}

/-- Apply a block operation to each of the `k` consecutive blocks of a word. -/
def mapWord (f : (Fin m → A) → Fin n → B) {k : ℕ}
    (x : Fin (k * m) → A) (p : Fin (k * n)) : B :=
  let (i, j) := finProdFinEquiv.symm p
  f (fun a => x (finProdFinEquiv (i, a))) j

/-- Lift a block operation to lists, returning the empty list for an incomplete block. -/
def mapList (f : (Fin m → A) → Fin n → B) (xs : List A) : List B :=
  if h : ↑m ∣ xs.length then
    List.ofFn (mapWord f (k := xs.length / m) (xs.get ∘ Fin.cast (Nat.div_mul_cancel h)))
  else []

/-- The length of a blockwise transformation depends only on the two block sizes. -/
theorem length_mapList (f : (Fin m → A) → Fin n → B) (xs : List A) :
    (mapList f xs).length = if ↑m ∣ xs.length then xs.length / m * n else 0 := by
  by_cases h : ↑m ∣ xs.length <;> simp [mapList, h]

/-- Apply the block operations consecutively to obtain a fixed-length list code. -/
def toFixedLengthCode (C : BlockCode A ι m n) : FixedLengthCode A I O where
  encode := mapList C.encodeBlock
  decode := mapList C.decodeBlock
  encodedLength l := if ↑m ∣ l then l / m * n else 0
  decodedLength l := if ↑n ∣ l then l / n * m else 0
  length_encode := length_mapList _
  length_decode := length_mapList _

/-- The encoder rejects a message ending in a partial input block. -/
theorem encode_of_not_dvd (C : BlockCode A ι m n) {xs : List A} (h : ¬ ↑m ∣ xs.length) :
    C.toFixedLengthCode.encode xs = [] := by simp [toFixedLengthCode, mapList, h]

/-- The decoder rejects a received word ending in a partial output block. -/
theorem decode_of_not_dvd (C : BlockCode A ι m n) {ys : List O} (h : ¬ ↑n ∣ ys.length) :
    C.toFixedLengthCode.decode ys = [] := by simp [toFixedLengthCode, mapList, h]

/-- On a whole number of blocks the list operation agrees with the word operation. -/
theorem mapList_ofFn (f : (Fin m → A) → Fin n → B) {k : ℕ} (x : Fin (k * m) → A) :
    mapList f (List.ofFn x) = List.ofFn (mapWord f x) := by
  simp [mapList, Nat.mul_div_cancel _ m.pos, Function.comp_def]
  rfl

/-- A noiseless receiver recovers any message consisting of whole blocks. -/
theorem decode_map_encode (C : BlockCode A ι m n) (xs : List A) (h : ↑m ∣ xs.length) :
    C.toFixedLengthCode.decode ((C.toFixedLengthCode.encode xs).map ι) = xs := by
  obtain ⟨k, hk⟩ := h
  rw [Nat.mul_comm] at hk
  let x := xs.get ∘ Fin.cast hk.symm
  have hx : List.ofFn x = xs := (List.ofFn_congr hk.symm x).trans (by simp [x, Function.comp_def])
  rw [← hx]
  change mapList C.decodeBlock ((mapList C.encodeBlock (List.ofFn x)).map ι) = _
  rw [mapList_ofFn, List.map_ofFn, mapList_ofFn, List.ofFn_inj]
  funext p
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [mapWord, Equiv.symm_apply_apply, Function.comp_apply]
  exact congrFun (C.decode_encode _) j

/-- A whole number of blocks is transmitted with probability one on the noiseless channel. -/
theorem transmit_of_dvd [Fintype O] (C : BlockCode A ι m n) (xs : List A) (h : ↑m ∣ xs.length) :
    C.toFixedLengthCode.transmit (.ofFunction ι) xs = .single xs := by
  rw [ClassicalCode.transmit_ofFunction, C.decode_map_encode xs h]

end BlockCode

end Qudit
