-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Mathlib.Data.Nat.Notation

/-!
# Keccak-f[1600]

The chiplet's theorem names the permutation it computes, and this file states it from FIPS 202.
Keccak-f[1600] is Keccak-p[1600, 24] (§3.4), 24 rounds over 25 lanes of 64 bits, lane `x + 5·y`
holding A[x, y] (§3.1.2), and each round applies θ, ρ, π, χ and ι in turn (§3.2.1 to §3.2.5,
composed in §3.3). The chiplet's constraints speak of single bits, and `round_bit` reads bit
`(x, y, z)` of a round's output off its input's bits, as χ of the inputs `chiIn` plus ι's
constant on lane `(0, 0)`, each input of χ being θ's output at the bit π and ρ move there.
-/

@[expose] public section

namespace HekateKeccak.Permutation

/-- ι's round constants RC[0] to RC[23], FIPS 202 §3.2.5. -/
def roundConstants : List (BitVec 64) :=
  [0x0000000000000001#64, 0x0000000000008082#64, 0x800000000000808A#64, 0x8000000080008000#64,
   0x000000000000808B#64, 0x0000000080000001#64, 0x8000000080008081#64, 0x8000000000008009#64,
   0x000000000000008A#64, 0x0000000000000088#64, 0x0000000080008009#64, 0x000000008000000A#64,
   0x000000008000808B#64, 0x800000000000008B#64, 0x8000000000008089#64, 0x8000000000008003#64,
   0x8000000000008002#64, 0x8000000000000080#64, 0x000000000000800A#64, 0x800000008000000A#64,
   0x8000000080008081#64, 0x8000000000008080#64, 0x0000000080000001#64, 0x8000000080008008#64]

/-- ρ's offset of each lane, FIPS 202 Table 2. -/
def offsets : List ℕ :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- A[x mod 5, y mod 5] of the state `a`. -/
def lane (a : List (BitVec 64)) (x y : ℕ) : BitVec 64 := a.getD (x % 5 + 5 * (y % 5)) 0

/-- θ, FIPS 202 §3.2.1: each lane plus the parity of the column before it and the parity of the
column after it, rotated by one. -/
def theta (a : List (BitVec 64)) : List (BitVec 64) :=
  let c := fun x => lane a x 0 ^^^ lane a x 1 ^^^ lane a x 2 ^^^ lane a x 3 ^^^ lane a x 4
  (List.range 25).map fun i =>
    lane a (i % 5) (i / 5) ^^^ c (i % 5 + 4) ^^^ (c (i % 5 + 1)).rotateLeft 1

/-- ρ, FIPS 202 §3.2.2: each lane rotated by its offset. -/
def rho (a : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 25).map fun i => (a.getD i 0).rotateLeft (offsets.getD i 0)

/-- π, FIPS 202 §3.2.3: lane `(x, y)` from lane `(x + 3·y, x)`. -/
def pi (a : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 25).map fun i => lane a (i % 5 + 3 * (i / 5)) (i % 5)

/-- χ, FIPS 202 §3.2.4: each lane plus the next lane's complement and the lane after it. -/
def chi (a : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 25).map fun i =>
    lane a (i % 5) (i / 5) ^^^ (~~~lane a (i % 5 + 1) (i / 5) &&& lane a (i % 5 + 2) (i / 5))

/-- ι, FIPS 202 §3.2.5: the round's constant added to lane `(0, 0)`. -/
def iota (rc : BitVec 64) (a : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 25).map fun i => if i = 0 then a.getD 0 0 ^^^ rc else a.getD i 0

/-- Keccak-f[1600] on the 25 lanes `a`, Keccak-p[1600, 24] of FIPS 202 §3.3 and §3.4. -/
def permute (a : List (BitVec 64)) : List (BitVec 64) :=
  roundConstants.foldl (fun a rc => iota rc (chi (pi (rho (theta a))))) a

/-- Bit `z` of lane `(x, y)`. -/
def bit (a : List (BitVec 64)) (x y z : ℕ) : Bool := (lane a x y).getLsbD z

/-- The parity of column `x` at depth `z`, θ's C[x, z]. -/
def parity (a : List (BitVec 64)) (x z : ℕ) : Bool :=
  bit a x 0 z ^^ bit a x 1 z ^^ bit a x 2 z ^^ bit a x 3 z ^^ bit a x 4 z

/-- θ's output at bit `(x, y, z)`, for `z` below 64. -/
def thetaBit (a : List (BitVec 64)) (x y z : ℕ) : Bool :=
  bit a x y z ^^ parity a (x + 4) z ^^ parity a (x + 1) ((z + 63) % 64)

/-- χ's input at bit `(x, y, z)`: θ's output at the bit π and ρ move there. -/
def chiIn (a : List (BitVec 64)) (x y z : ℕ) : Bool :=
  thetaBit a ((x + 3 * y) % 5) (x % 5)
    ((z + 64 - offsets.getD ((x + 3 * y) % 5 + 5 * (x % 5)) 0) % 64)

theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem lane_congr (a : List (BitVec 64)) {x y x' y' : ℕ} (hx : x % 5 = x' % 5)
    (hy : y % 5 = y' % 5) : lane a x y = lane a x' y' := by
  unfold lane
  rw [hx, hy]

theorem lane_map (f : ℕ → BitVec 64) (x y : ℕ) :
    lane ((List.range 25).map f) x y = f (x % 5 + 5 * (y % 5)) :=
  getD_map_range f 0 (by omega)

theorem bit_congr (a : List (BitVec 64)) {x y x' y' : ℕ} (z : ℕ) (hx : x % 5 = x' % 5)
    (hy : y % 5 = y' % 5) : bit a x y z = bit a x' y' z := by
  unfold bit
  rw [lane_congr a hx hy]

theorem parity_congr (a : List (BitVec 64)) {x x' : ℕ} (z : ℕ) (hx : x % 5 = x' % 5) :
    parity a x z = parity a x' z := by
  simp only [parity, bit_congr a z hx (rfl : 0 % 5 = 0 % 5), bit_congr a z hx (rfl : 1 % 5 = 1 % 5),
    bit_congr a z hx (rfl : 2 % 5 = 2 % 5), bit_congr a z hx (rfl : 3 % 5 = 3 % 5),
    bit_congr a z hx (rfl : 4 % 5 = 4 % 5)]

theorem thetaBit_congr (a : List (BitVec 64)) {x y x' y' : ℕ} (z : ℕ) (hx : x % 5 = x' % 5)
    (hy : y % 5 = y' % 5) : thetaBit a x y z = thetaBit a x' y' z := by
  unfold thetaBit
  rw [bit_congr a z hx hy, parity_congr a z (by omega : (x + 4) % 5 = (x' + 4) % 5),
    parity_congr a _ (by omega : (x + 1) % 5 = (x' + 1) % 5)]

/-- Two states of 25 lanes with the same bits are equal. -/
theorem eq_of_bits {a b : List (BitVec 64)} (ha : a.length = 25) (hb : b.length = 25)
    (h : ∀ x < 5, ∀ y < 5, ∀ z < 64, bit a x y z = bit b x y z) : a = b := by
  apply List.ext_getElem (ha.trans hb.symm)
  intro i hia hib
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have hi : i < 25 := ha ▸ hia
  have hbit := h (i % 5) (Nat.mod_lt _ (by omega)) (i / 5) (by omega) z hz
  have hidx : i % 5 % 5 + 5 * (i / 5 % 5) = i := by omega
  simp only [bit, lane, hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia,
    List.getElem?_eq_getElem hib, Option.getD_some] at hbit
  exact hbit

theorem rotateLeft_getLsbD (v : BitVec 64) {r z : ℕ} (hr : r < 64) (hz : z < 64) :
    (v.rotateLeft r).getLsbD z = v.getLsbD ((z + 64 - r) % 64) := by
  rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hr]
  split
  · congr 1
    omega
  · simp only [hz, decide_true, Bool.true_and]
    congr 1
    omega

theorem offsets_lt : ∀ i < 25, offsets.getD i 0 < 64 := by decide

theorem theta_bit (a : List (BitVec 64)) (x y : ℕ) {z : ℕ} (hz : z < 64) :
    bit (theta a) x y z = thetaBit a x y z := by
  have hx : (x % 5 + 5 * (y % 5)) % 5 = x % 5 := by omega
  have hy : (x % 5 + 5 * (y % 5)) / 5 = y % 5 := by omega
  have h4 : (x % 5 + 4) % 5 = (x + 4) % 5 := by omega
  have h1 : (x % 5 + 1) % 5 = (x + 1) % 5 := by omega
  have h63 : z + 64 - 1 = z + 63 := by omega
  simp only [bit, theta, lane_map]
  rw [hx, hy]
  simp only [BitVec.getLsbD_xor, rotateLeft_getLsbD _ (by omega : 1 < 64) hz, thetaBit, parity,
    bit, lane, h4, h1, h63, Nat.mod_mod]

theorem rho_lane_bit (a : List (BitVec 64)) (x y : ℕ) {z : ℕ} (hz : z < 64) :
    bit (rho a) x y z =
      bit a x y ((z + 64 - offsets.getD (x % 5 + 5 * (y % 5)) 0) % 64) := by
  simp only [bit, rho, lane_map]
  rw [rotateLeft_getLsbD _ (offsets_lt _ (by omega)) hz]
  rfl

theorem pi_bit (a : List (BitVec 64)) (x y z : ℕ) :
    bit (pi a) x y z = bit a (x % 5 + 3 * (y % 5)) (x % 5) z := by
  simp only [bit, pi, lane_map]
  rw [show (x % 5 + 5 * (y % 5)) % 5 = x % 5 by omega,
    show (x % 5 + 5 * (y % 5)) / 5 = y % 5 by omega]

theorem chi_bit (a : List (BitVec 64)) (x y : ℕ) {z : ℕ} (hz : z < 64) :
    bit (chi a) x y z = (bit a x y z ^^ (!bit a (x + 1) y z && bit a (x + 2) y z)) := by
  simp only [bit, chi, lane_map, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hz,
    decide_true, Bool.true_and]
  rw [show (x % 5 + 5 * (y % 5)) % 5 = x % 5 by omega,
    show (x % 5 + 5 * (y % 5)) / 5 = y % 5 by omega,
    lane_congr a (x := x % 5) (y := y % 5) (x' := x) (y' := y) (by omega) (by omega),
    lane_congr a (x := x % 5 + 1) (y := y % 5) (x' := x + 1) (y' := y) (by omega) (by omega),
    lane_congr a (x := x % 5 + 2) (y := y % 5) (x' := x + 2) (y' := y) (by omega) (by omega)]

theorem iota_bit (rc : BitVec 64) (a : List (BitVec 64)) (x y z : ℕ) :
    bit (iota rc a) x y z =
      (bit a x y z ^^ (decide (x % 5 = 0 ∧ y % 5 = 0) && rc.getLsbD z)) := by
  simp only [bit, iota, lane_map]
  by_cases h : x % 5 = 0 ∧ y % 5 = 0
  · have h0 : x % 5 + 5 * (y % 5) = 0 := by omega
    rw [ite_eq_left h0, BitVec.getLsbD_xor, decide_eq_true h, Bool.true_and]
    unfold lane
    rw [h0]
  · have h0 : x % 5 + 5 * (y % 5) ≠ 0 := by omega
    rw [ite_eq_right h0, decide_eq_false h, Bool.false_and, Bool.xor_false]
    rfl

theorem chiIn_mod (a : List (BitVec 64)) (x y z : ℕ) : chiIn a (x % 5) y z = chiIn a x y z := by
  unfold chiIn
  rw [Nat.mod_mod, show (x % 5 + 3 * y) % 5 = (x + 3 * y) % 5 by omega]

/-- Bit `(x, y, z)` of a round's output: χ of its inputs, plus ι's constant on lane `(0, 0)`. -/
theorem round_bit (rc : BitVec 64) (a : List (BitVec 64)) {x y z : ℕ} (hx : x < 5) (hy : y < 5)
    (hz : z < 64) :
    bit (iota rc (chi (pi (rho (theta a))))) x y z =
      (chiIn a x y z ^^ (!chiIn a ((x + 1) % 5) y z && chiIn a ((x + 2) % 5) y z) ^^
        (decide (x = 0 ∧ y = 0) && rc.getLsbD z)) := by
  have hin (x' : ℕ) : bit (pi (rho (theta a))) x' y z = chiIn a x' y z := by
    rw [pi_bit, rho_lane_bit _ _ _ hz, theta_bit _ _ _ (Nat.mod_lt _ (by omega))]
    unfold chiIn
    rw [show (x' % 5 + 3 * (y % 5)) % 5 + 5 * (x' % 5 % 5) = (x' + 3 * y) % 5 + 5 * (x' % 5) by
      omega]
    exact thetaBit_congr a _ (by omega) (by omega)
  rw [iota_bit, chi_bit _ _ _ hz, chiIn_mod, chiIn_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  simp only [hin]

end HekateKeccak.Permutation
