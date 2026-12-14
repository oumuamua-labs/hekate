-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Tower.Compute

/-!
# Known answers for the tower

A transcription can be internally consistent and still differ from hekate-math, and only values
hekate-math itself computes can show the difference. FIPS-197 §4.2 fixes GF(2⁸) by
{57}·{83} = {c1}, and §4.2.1 by {57}·{13} = {fe}. hekate-math's `mul_overflow` test puts the
first product at every level, its `karatsuba_correctness` test squares the high half's one at
every level above GF(2⁸), which pins the layout and the place of τ, and its `TAU` constants give
each level's τ in coordinates. An inverse in GF(2²⁵⁶) runs the norm recursion down to GF(2⁸). The
kernel computes each, those in GF(2²⁵⁶) on coordinates (`toNat_mul256`, `toNat_inv256`).
-/

@[expose] public section

namespace Hekate.Tests

open Coords

/-- FIPS-197 §4.2, and hekate-math's `hekate_math::towers::block8::tests::mul_overflow`:
{57}·{83} = {c1}. -/
theorem fips197_mul : (ofNat 0x57 : GF8) * ofNat 0x83 = ofNat 0xC1 := by decide +kernel

/-- FIPS-197 §4.2.1: {57}·{13} = {fe}. -/
theorem fips197_xtime : (ofNat 0x57 : GF8) * ofNat 0x13 = ofNat 0xFE := by decide +kernel

/-- hekate-math's `hekate_math::towers::block16::tests::mul_overflow`. -/
theorem mul_overflow16 : (ofNat 0x57 : GF16) * ofNat 0x83 = ofNat 0xC1 := by decide +kernel

/-- hekate-math's `hekate_math::towers::block32::tests::mul_overflow`. -/
theorem mul_overflow32 : (ofNat 0x57 : GF32) * ofNat 0x83 = ofNat 0xC1 := by decide +kernel

/-- hekate-math's `hekate_math::towers::block64::tests::mul_overflow`. -/
theorem mul_overflow64 : (ofNat 0x57 : GF64) * ofNat 0x83 = ofNat 0xC1 := by decide +kernel

/-- hekate-math's `hekate_math::towers::block128::tests::mul_overflow`. -/
theorem mul_overflow128 : (ofNat 0x57 : GF128) * ofNat 0x83 = ofNat 0xC1 := by decide +kernel

/-- hekate-math's `hekate_math::towers::block256::tests::mul_overflow`. -/
theorem mul_overflow256 : (ofNat 0x57 : GF256) * ofNat 0x83 = ofNat 0xC1 := by
  apply toNat_injective
  rw [toNat_mul256]
  decide +kernel

/-- hekate-math's `hekate_math::towers::block16::tests::karatsuba_correctness`: X² = X + τ, with X
the high half's one. -/
theorem karatsuba_correctness16 : (ofNat 0x100 : GF16) * ofNat 0x100 = ofNat 0x120 := by
  decide +kernel

/-- hekate-math's `hekate_math::towers::block32::tests::karatsuba_correctness`. -/
theorem karatsuba_correctness32 :
    (ofNat 0x1_0000 : GF32) * ofNat 0x1_0000 = ofNat 0x1_2000 := by
  decide +kernel

/-- hekate-math's `hekate_math::towers::block64::tests::karatsuba_correctness`. -/
theorem karatsuba_correctness64 :
    (ofNat 0x1_0000_0000 : GF64) * ofNat 0x1_0000_0000 = ofNat 0x1_2000_0000 := by
  decide +kernel

/-- hekate-math's `hekate_math::towers::block128::tests::karatsuba_correctness`. -/
theorem karatsuba_correctness128 :
    (ofNat 0x1_0000_0000_0000_0000 : GF128) * ofNat 0x1_0000_0000_0000_0000 =
      ofNat 0x1_2000_0000_0000_0000 := by
  decide +kernel

/-- hekate-math's `hekate_math::towers::block256::tests::karatsuba_correctness`. -/
theorem karatsuba_correctness256 :
    (ofNat (2 ^ 128) : GF256) * ofNat (2 ^ 128) =
      ofNat (2 ^ 128 + 0x2000_0000_0000_0000_0000_0000_0000_0000) := by
  apply toNat_injective
  rw [toNat_mul256]
  decide +kernel

/-- hekate-math `Block8::EXTENSION_TAU`. -/
theorem toNat_τ8 : toNat τ8 = 0x20 := by decide +kernel

/-- hekate-math `Block16::TAU`. -/
theorem toNat_τ16 : toNat τ16 = 0x2000 := by decide +kernel

/-- hekate-math `Block32::TAU`. -/
theorem toNat_τ32 : toNat τ32 = 0x2000_0000 := by decide +kernel

/-- hekate-math `Block64::TAU`. -/
theorem toNat_τ64 : toNat τ64 = 0x2000_0000_0000_0000 := by decide +kernel

/-- hekate-math `Block128::TAU`. -/
theorem toNat_τ128 : toNat τ128 = 0x2000_0000_0000_0000_0000_0000_0000_0000 := by
  decide +kernel

/-- An element of GF(2²⁵⁶) with both halves and every quarter nonzero, times its inverse. -/
theorem mul_inv_cancel256 :
    (ofNat (2 ^ 255 + 2 ^ 191 + 2 ^ 127 + 2 ^ 63 + 0x57) : GF256) *
      (ofNat (2 ^ 255 + 2 ^ 191 + 2 ^ 127 + 2 ^ 63 + 0x57) : GF256)⁻¹ = 1 := by
  apply toNat_injective
  rw [toNat_mul256, toNat_inv256]
  decide +kernel

end Hekate.Tests
