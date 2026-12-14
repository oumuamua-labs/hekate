-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Transcript.Schedule

/-!
# The transcript's bytes

For the operations of hekate's own transcript test, the model writes the bytes
that test builds by hand, whatever digests its challenges return. A label carries
no length of its own, and the labels "ab" and "ab\0" write the same eight bytes.
Two operations of different shapes can then write one stream, and only the
verifier's schedule, which names each label before it is read, tells them apart.
-/

@[expose] public section

namespace Hekate.Tests

open Hekate.Transcript

theorem label_without_length : labelBytes (ascii "ab") = labelBytes (ascii "ab" ++ [0]) := by
  decide

theorem shapes_share_a_stream :
    Op.bytes (.challenge (ascii "ab") 0 []) = Op.bytes (.challenge (ascii "ab" ++ [0]) 0 []) ∧
      Op.shape (.challenge (ascii "ab") 0 []) ≠ Op.shape (.challenge (ascii "ab" ++ [0]) 0 []) := by
  decide

/-- The operations of `hekate_crypto::transcript::tests::stream_layout_matches_hand_built_bytes`
write the bytes that test builds by hand, whatever digests its challenges return, each element in
the sixteen little-endian bytes `hekate_math::towers::block128::Block128::serialize` writes. -/
theorem hand_built_stream (alpha idx₁ idx₂ : List (Fin 256)) :
    encode [.message (ascii "hekate-transcript-v2") (ascii "t"),
      .message (ascii "root") (List.replicate 32 0xAA),
      .message (ascii "odd") [1, 2, 3],
      .u64 (ascii "num_rows") 7,
      .field (ascii "claim") 16 (leBytes 16 5),
      .fieldList (ascii "q") 16 [leBytes 16 1, leBytes 16 2],
      .challenge (ascii "alpha") 32 alpha,
      .challenge (ascii "idx") 32 idx₁,
      .challenge (ascii "idx") 32 idx₂] =
    ascii "hekate-transcript-v2" ++ [0, 0, 0, 0] ++ leBytes 8 1 ++ ascii "t" ++
      [0, 0, 0, 0, 0, 0, 0] ++
      ascii "root" ++ [0, 0, 0, 0] ++ leBytes 8 32 ++ List.replicate 32 0xAA ++
      ascii "odd" ++ [0, 0, 0, 0, 0] ++ leBytes 8 3 ++ [1, 2, 3, 0, 0, 0, 0, 0] ++
      ascii "num_rows" ++ leBytes 8 7 ++
      ascii "claim" ++ [0, 0, 0] ++ leBytes 16 5 ++
      ascii "q" ++ [0, 0, 0, 0, 0, 0, 0] ++ leBytes 8 2 ++ leBytes 16 1 ++ leBytes 16 2 ++
      ascii "alpha" ++ [0, 0, 0] ++ alpha ++
      ascii "idx" ++ [0, 0, 0, 0, 0] ++ idx₁ ++
      ascii "idx" ++ [0, 0, 0, 0, 0] ++ idx₂ := by
  simp only [encode, List.flatMap_cons, List.flatMap_nil, Op.bytes, List.append_assoc,
    List.append_nil]
  rfl

end Hekate.Tests
