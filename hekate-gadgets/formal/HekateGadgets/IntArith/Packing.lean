-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import HekateGadgets.IntArith.Chains

/-!
# Bit packing

Bus slots and word columns carry integers as single cells, while the atoms of `int_arith` read
them bit by bit, and `bit_packing` ties the two with one root. If the word's integer could
differ from the one its bits expand, tables would check one integer and send another over the
bus. `bitPacking_toNat` proves that on bits the vanishing root makes the word's coordinates hold
the integer its bits expand.
-/

@[expose] public section

namespace HekateGadgets.IntArith

open Hekate Coords

section Transcription

variable {R : Type*} [Add R] [Mul R] [Zero R]

/-- Sum of each bit times `c (2^k)` from position `k` on, the reconstruction that `bit_packing`
builds from the cells. -/
def packed (c : ℕ → R) : ℕ → List R → R
  | _, [] => 0
  | k, b :: bs => b * c (2 ^ k) + packed c (k + 1) bs

/-- `hekate_gadgets::atoms::int_arith::bit_packing`, the word plus the
reconstruction of its bits, `c v` the constant whose coordinates hold `v`. -/
def bitPacking (c : ℕ → R) (word : R) (bits : List R) : R := word + packed c 0 bits

end Transcription

/-- `hekate_gadgets::atoms::int_arith::BitPacking::new`,
the check that the word takes 64 bits at most. -/
structure BitPackingShape {R : Type*} (bits : List R) : Prop where
  width : bits.length ≤ 64

theorem toNat_bit_mul_pow {b : GF256} (hb : IsBit b) {k : ℕ} (hk : k < 256) :
    toNat (b * (Coords.ofNat (2 ^ k) : GF256)) = 2 ^ k * toNat b := by
  have hpow : 2 ^ k < 2 ^ Coords.width GF256 := Nat.pow_lt_pow_right (by norm_num) hk
  rcases hb with rfl | rfl
  · rw [zero_mul, toNat_zero, mul_zero]
  · rw [one_mul, toNat_ofNat _ hpow, ColumnType.toNat_one, mul_one]

/-- On bits, the reconstruction from position `k` holds `2^k` times the value of its bits. -/
theorem toNat_packed :
    ∀ {bits : List GF256} {k : ℕ}, (∀ x ∈ bits, IsBit x) → k + bits.length ≤ 256 →
      toNat (packed (Coords.ofNat : ℕ → GF256) k bits) = 2 ^ k * value bits
  | [], k, _, _ => by rw [packed, toNat_zero, value, mul_zero]
  | b :: bs, k, hb, hlen => by
    have hbit := hb b List.mem_cons_self
    have ih := toNat_packed (k := k + 1) (fun x hx => hb x (List.mem_cons_of_mem b hx))
      (by simp only [List.length_cons] at hlen; omega)
    have hk : k < 256 := by simp only [List.length_cons] at hlen; omega
    have hlow : 2 ^ k * toNat b < 2 ^ (k + 1) := by
      have := toNat_le_one hbit
      rw [pow_succ]
      nlinarith [Nat.two_pow_pos k]
    rw [packed, toNat_add, toNat_bit_mul_pow hbit hk, ih]
    have hxor := toNat_two_pow_mul_add_xor (w := k + 1) (hi := 0) (hi' := value bs) hlow
      (Nat.two_pow_pos (k + 1))
    rw [mul_zero, zero_add, add_zero, Nat.zero_xor, Nat.xor_zero] at hxor
    rw [hxor, value, pow_succ]
    ring

/-- On bits, a vanishing `bit_packing` root gives the word the value
of its bits, at the widths of at most 64 bits the code accepts. -/
theorem bitPacking_toNat {word : GF256} {bits : List GF256} (hb : ∀ x ∈ bits, IsBit x)
    (hshape : BitPackingShape bits) (hroot : bitPacking Coords.ofNat word bits = 0) :
    toNat word = value bits := by
  have hlen := hshape.width
  rw [eq_of_add_eq_zero hroot, toNat_packed hb (by omega), pow_zero, one_mul]

end HekateGadgets.IntArith
