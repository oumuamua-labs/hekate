-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# GF(2⁸), the AES field

Every level of the tower Hekate computes in rests on GF(2⁸), and the model must multiply there
exactly as hekate-math does. `GF8` is therefore hekate-math's `Block8` itself: the field
GF(2)[x] / (x⁸ + x⁴ + x³ + x + 1), each element held as its eight coefficients with bit `k` the
coefficient of xᵏ, multiplied by the shift-and-add loop of `Block8`'s `Mul` (`mulLoop`).

A field structure on this transcription needs its ring laws and its inverse. The loop is additive
in each argument (`mulLoop_add_left`, `mulLoop_add_right`), and an additive map that vanishes on
the eight basis elements vanishes everywhere (`eq_zero_of_basis`). Each ring law thus reduces to
its instances on the basis, which the kernel checks (`basis_comm`, `basis_assoc`, `basis_one_mul`).
The inverse is a²⁵⁴. Tables of the powers of gen = x + 1 and of their logarithms, each entry
checked by the kernel, make every nonzero element a power of gen (`gen_pow_logTable`), and
gen²⁵⁵ = 1 (`gen_pow_255`), hence a·a²⁵⁴ = 1 (`GF8.mul_inv_cancel₀`). The proof never uses that the
modulus is irreducible, a standard fact, since the inverse is checked directly.

The result is a field of 2⁸ elements and of characteristic two
(`GF8.card`), the base of the tower that `Hekate.Tower.Levels` builds.
-/

@[expose] public section

namespace Hekate

/-- An element of GF(2⁸): bit `k` of `val` is the coefficient of xᵏ. -/
@[ext]
structure GF8 where
  val : BitVec 8
  deriving DecidableEq

namespace GF8

instance : Zero GF8 := ⟨⟨0#8⟩⟩
instance : One GF8 := ⟨⟨1#8⟩⟩
instance : Add GF8 := ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩
instance : Neg GF8 := ⟨fun a => a⟩
instance : Sub GF8 := ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩

@[simp] theorem val_zero : (0 : GF8).val = 0#8 := rfl
@[simp] theorem val_one : (1 : GF8).val = 1#8 := rfl
@[simp] theorem val_add (a b : GF8) : (a + b).val = a.val ^^^ b.val := rfl
@[simp] theorem val_neg (a : GF8) : (-a).val = a.val := rfl
@[simp] theorem val_sub (a b : GF8) : (a - b).val = a.val ^^^ b.val := rfl

instance : AddCommGroup GF8 where
  add_assoc a b c := GF8.ext (BitVec.xor_assoc _ _ _)
  zero_add a := GF8.ext (BitVec.zero_xor)
  add_zero a := GF8.ext (BitVec.xor_zero)
  add_comm a b := GF8.ext (BitVec.xor_comm _ _)
  neg_add_cancel a := GF8.ext (BitVec.xor_self)
  sub_eq_add_neg a b := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem add_self (a : GF8) : a + a = 0 := GF8.ext BitVec.xor_self

/-- Multiplication by x, reduced by x⁸ = x⁴ + x³ + x + 1. -/
def xtime (a : GF8) : GF8 :=
  ⟨(a.val <<< 1) ^^^ (if a.val.getLsbD 7 then 0x1B#8 else 0#8)⟩

/-- `Block8`'s shift-and-add loop: `n` rounds, each adding `a` to `acc` when the low bit of `b`
is set, then doubling `a` and shifting `b`. -/
def mulLoop : ℕ → GF8 → BitVec 8 → GF8 → GF8
  | 0, _, _, acc => acc
  | n + 1, a, b, acc => mulLoop n (xtime a) (b >>> 1) (if b.getLsbD 0 then acc + a else acc)

instance : Mul GF8 := ⟨fun a b => mulLoop 8 a b.val 0⟩

theorem mul_def (a b : GF8) : a * b = mulLoop 8 a b.val 0 := rfl

/-- The reduction term of `xtime`: 0x1B when bit 7 is set. -/
def carry (a : GF8) : GF8 := if a.val.getLsbD 7 then ⟨0x1B#8⟩ else 0

theorem xtime_eq (a : GF8) : xtime a = ⟨a.val <<< 1⟩ + carry a := by
  unfold xtime carry
  split <;> rfl

theorem carry_add (a b : GF8) : carry (a + b) = carry a + carry b := by
  unfold carry
  rw [val_add, BitVec.getLsbD_xor]
  cases a.val.getLsbD 7 <;> cases b.val.getLsbD 7 <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, add_zero, zero_add, add_self]

theorem xtime_add (a b : GF8) : xtime (a + b) = xtime a + xtime b := by
  have hshift : (⟨(a + b).val <<< 1⟩ : GF8) = ⟨a.val <<< 1⟩ + ⟨b.val <<< 1⟩ :=
    GF8.ext (by rw [val_add, val_add, BitVec.shiftLeft_xor_distrib])
  rw [xtime_eq, xtime_eq, xtime_eq, hshift, carry_add, add_add_add_comm]

/-- One round's update of the accumulator, `acc + a` when the bit is set. -/
theorem step_add_right (bit bit' : Bool) (a s t : GF8) :
    (if (bit ^^ bit') then s + t + a else s + t) =
      (if bit then s + a else s) + (if bit' then t + a else t) := by
  cases bit <;> cases bit' <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
  · exact add_assoc s t a
  · exact add_right_comm s t a
  · rw [add_add_add_comm, add_self, add_zero]

theorem mulLoop_add_right (n : ℕ) (a : GF8) (b c : BitVec 8) (s t : GF8) :
    mulLoop n a (b ^^^ c) (s + t) = mulLoop n a b s + mulLoop n a c t := by
  induction n generalizing a b c s t with
  | zero => rfl
  | succ n ih =>
    simp only [mulLoop, BitVec.getLsbD_xor, BitVec.ushiftRight_xor_distrib]
    rw [← ih, step_add_right]

theorem mulLoop_add_left (n : ℕ) (a a' : GF8) (b : BitVec 8) (s t : GF8) :
    mulLoop n (a + a') b (s + t) = mulLoop n a b s + mulLoop n a' b t := by
  induction n generalizing a a' b s t with
  | zero => rfl
  | succ n ih =>
    simp only [mulLoop, xtime_add]
    rw [← ih]
    congr 1
    cases b.getLsbD 0
    · rfl
    · exact add_add_add_comm s t a a'

protected theorem mul_add (a b c : GF8) : a * (b + c) = a * b + a * c := by
  rw [mul_def, mul_def, mul_def, val_add, ← mulLoop_add_right, add_zero]

protected theorem add_mul (a b c : GF8) : (a + b) * c = a * c + b * c := by
  rw [mul_def, mul_def, mul_def, ← mulLoop_add_left, add_zero]

/-- The basis element xᵏ. -/
def basis (k : ℕ) : GF8 := ⟨1#8 <<< k⟩

/-- The sum of the basis elements `basis k` for `k < n` whose bit is set in `b`. -/
def span : ℕ → BitVec 8 → GF8
  | 0, _ => 0
  | n + 1, b => span n b + (if b.getLsbD n then basis n else 0)

theorem forall_iff {P : GF8 → Prop} : (∀ a, P a) ↔ ∀ n : Fin 256, P ⟨BitVec.ofFin n⟩ :=
  ⟨fun h _ => h _, fun h a => by simpa using h a.val.toFin⟩

theorem span_val : ∀ a : GF8, span 8 a.val = a := forall_iff.2 (by decide +kernel)

/-- An additive map that vanishes on the basis vanishes everywhere. -/
theorem eq_zero_of_basis {g : GF8 → GF8} (hadd : ∀ x y, g (x + y) = g x + g y)
    (hbasis : ∀ k < 8, g (basis k) = 0) (a : GF8) : g a = 0 := by
  have h0 : g 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact (add_eq_left.mp h.symm)
  have hspan : ∀ n ≤ 8, ∀ b, g (span n b) = 0 := by
    intro n hn b
    induction n with
    | zero => simpa [span] using h0
    | succ n ih =>
      rw [span, hadd, ih (by omega)]
      split <;> simp [hbasis n (by omega), h0]
  rw [← span_val a]
  exact hspan 8 le_rfl a.val

theorem basis_comm : ∀ i < 8, ∀ j < 8, basis i * basis j = basis j * basis i := by
  decide +kernel

theorem basis_assoc :
    ∀ i < 8, ∀ j < 8, ∀ k < 8,
      basis i * basis j * basis k = basis i * (basis j * basis k) := by
  decide +kernel

theorem basis_one_mul : ∀ i < 8, 1 * basis i = basis i := by decide +kernel

protected theorem zero_mul (a : GF8) : 0 * a = 0 := by
  have h := GF8.add_mul 0 0 a
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

protected theorem mul_zero (a : GF8) : a * 0 = 0 := by
  have h := GF8.mul_add a 0 0
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

protected theorem mul_comm (a b : GF8) : a * b = b * a := by
  have hcol : ∀ i < 8, ∀ c : GF8, basis i * c = c * basis i := by
    intro i hi c
    refine sub_eq_zero.mp (eq_zero_of_basis (g := fun c => basis i * c - c * basis i) ?_ ?_ c)
    · intro x y
      simp only [GF8.mul_add, GF8.add_mul]
      abel
    · intro j hj
      simp [basis_comm i hi j hj]
  refine sub_eq_zero.mp (eq_zero_of_basis (g := fun a => a * b - b * a) ?_ ?_ a)
  · intro x y
    simp only [GF8.mul_add, GF8.add_mul]
    abel
  · intro i hi
    simp [hcol i hi b]

protected theorem mul_assoc (a b c : GF8) : a * b * c = a * (b * c) := by
  have hab :
      ∀ i < 8, ∀ j < 8, ∀ z : GF8, basis i * basis j * z = basis i * (basis j * z) := by
    intro i hi j hj z
    refine sub_eq_zero.mp
      (eq_zero_of_basis (g := fun z => basis i * basis j * z - basis i * (basis j * z)) ?_ ?_ z)
    · intro x y
      simp only [GF8.mul_add]
      abel
    · intro k hk
      simp [basis_assoc i hi j hj k hk]
  have ha : ∀ i < 8, ∀ y z : GF8, basis i * y * z = basis i * (y * z) := by
    intro i hi y z
    refine sub_eq_zero.mp
      (eq_zero_of_basis (g := fun y => basis i * y * z - basis i * (y * z)) ?_ ?_ y)
    · intro x y
      simp only [GF8.mul_add, GF8.add_mul]
      abel
    · intro j hj
      simp [hab i hi j hj z]
  refine sub_eq_zero.mp (eq_zero_of_basis (g := fun a => a * b * c - a * (b * c)) ?_ ?_ a)
  · intro x y
    simp only [GF8.add_mul]
    abel
  · intro i hi
    simp [ha i hi b c]

protected theorem one_mul (a : GF8) : 1 * a = a := by
  refine sub_eq_zero.mp (eq_zero_of_basis (g := fun a => 1 * a - a) ?_ ?_ a)
  · intro x y
    simp only [GF8.mul_add]
    abel
  · intro i hi
    simp [basis_one_mul i hi]

instance : CommRing GF8 where
  mul_assoc := GF8.mul_assoc
  one_mul := GF8.one_mul
  mul_one a := by rw [GF8.mul_comm, GF8.one_mul]
  left_distrib := GF8.mul_add
  right_distrib := GF8.add_mul
  zero_mul := GF8.zero_mul
  mul_zero := GF8.mul_zero
  mul_comm := GF8.mul_comm
  npow := npowRec

/-- Byte `i` holds the coefficients of genⁱ, for `i < 510`. -/
def expTable : ℕ :=
  0xaa66221e0a0602f7a49573d84838e15f3513f8a196722e1aff5533110f050301 +
  0xcdb26ed3b868d14fcc443c140c04f55331e6ab9070d9be6a26eb5937e45c34e5 * 2 ^ 256 +
  0x9a76db49ceb398817fdcbd6bd0b99e838878281808f1a662d74d3be0a967d44c * 2 ^ 512 +
  0xa06020e9ae93712fecad92877d2b19fea361d6bb69271d0bf0503010f957c4b5 * 2 ^ 768 +
  0x75dabf9c742ced5bc040c9473de25ec3413f15fa5632e75dc2b76dd24e3a16fb * 2 ^ 1024 +
  0x54c543c8b16f25eaaf6523e858c1b69b80898e7adfbc9d827e2aefac64d5ba9f * 2 ^ 1280 +
  0x0ef351c6423ee3a891868b79de4acf45ca46cbb099772d1b0907f4a563211ffc * 2 ^ 1536 +
  0x01f652c7b46c241cfda297847cdd4b39170df2a794858a8f8c8d7b29ee5a3612 * 2 ^ 1792 +
  0xe5aa66221e0a0602f7a49573d84838e15f3513f8a196722e1aff5533110f0503 * 2 ^ 2048 +
  0x4ccdb26ed3b868d14fcc443c140c04f55331e6ab9070d9be6a26eb5937e45c34 * 2 ^ 2304 +
  0xb59a76db49ceb398817fdcbd6bd0b99e838878281808f1a662d74d3be0a967d4 * 2 ^ 2560 +
  0xfba06020e9ae93712fecad92877d2b19fea361d6bb69271d0bf0503010f957c4 * 2 ^ 2816 +
  0x9f75dabf9c742ced5bc040c9473de25ec3413f15fa5632e75dc2b76dd24e3a16 * 2 ^ 3072 +
  0xfc54c543c8b16f25eaaf6523e858c1b69b80898e7adfbc9d827e2aefac64d5ba * 2 ^ 3328 +
  0x120ef351c6423ee3a891868b79de4acf45ca46cbb099772d1b0907f4a563211f * 2 ^ 3584 +
  0xf652c7b46c241cfda297847cdd4b39170df2a794858a8f8c8d7b29ee5a36 * 2 ^ 3840

/-- Byte `a` is the `i < 255` whose genⁱ has coefficients `a`, for `0 < a < 256`. -/
def logTable : ℕ :=
  0xc11c69f8c808714cef818d340ee0046403dfee33681bc74bc61a023201190000 +
  0x8eda93354582f01224e10f21058a2f657809c99a72a6e44d6a27b9f9b51dc27d * 2 ^ 256 +
  0x1091882298e225b3628b06bf30fddd6638834640f1d25c1394ced036bddb8f96 * 2 ^ 512 +
  0x57a773f3e5acd44eca5e9f9b150a792bba3d85fa54286b3a421eb6a3c3486e7e * 2 ^ 768 +
  0xa051a99cb05fcb59f50b16eb7a75d72ce8ade6e7d5e9ae4f74d6eaf450a858af * 2 ^ 1024 +
  0x9d2955aa6ca1523b86b160fb5a3ebbccb77b76a42d1f43d8ec49c4176ff60c7f * 2 ^ 1280 +
  0xabd3f2565d9e2a14476da2413c843953d15b3f37cdcf95bcfcdcbe619087b297 * 2 ^ 1536 +
  0x0770f7c0808c630d18fe31c5deed4a67a5e3997726b87cb4892e2023d9921144 * 2 ^ 1792

/-- x + 1, a generator of GF(2⁸)'s nonzero elements. -/
def gen : GF8 := ⟨3#8⟩

/-- Byte `i` of `t`, low byte first. -/
def byteAt (t i : ℕ) : ℕ := (t >>> (8 * i)) % 256

theorem expTable_succ : ∀ i < 509,
    byteAt expTable (i + 1) = (⟨BitVec.ofNat 8 (byteAt expTable i)⟩ * gen : GF8).val.toNat := by
  decide +kernel

theorem byteAt_expTable : ∀ i < 510, byteAt expTable i = (gen ^ i).val.toNat
  | 0, _ => by decide +kernel
  | i + 1, h => by
    rw [expTable_succ i (by omega), byteAt_expTable i (by omega), BitVec.ofNat_toNat,
      BitVec.setWidth_eq, pow_succ]

theorem logTable_lt : ∀ a < 256, byteAt logTable a < 255 := by decide +kernel

theorem expTable_logTable : ∀ a < 256, a ≠ 0 → byteAt expTable (byteAt logTable a) = a := by
  decide +kernel

/-- A nonzero element is the power of `gen` its logarithm names. -/
theorem gen_pow_logTable (a : GF8) (ha : a.val.toNat ≠ 0) :
    gen ^ byteAt logTable a.val.toNat = a := by
  have hlt : a.val.toNat < 256 := a.val.isLt
  apply GF8.ext
  apply BitVec.eq_of_toNat_eq
  rw [← byteAt_expTable _ (by have := logTable_lt _ hlt; omega), expTable_logTable _ hlt ha]

theorem gen_pow_255 : gen ^ 255 = 1 :=
  GF8.ext (BitVec.eq_of_toNat_eq (by rw [← byteAt_expTable 255 (by norm_num)]; decide +kernel))

/-- The inverse as a²⁵⁴, by seven squarings and six products; zero for zero. -/
def inv (a : GF8) : GF8 :=
  let a2 := a * a
  let a4 := a2 * a2
  let a8 := a4 * a4
  let a16 := a8 * a8
  let a32 := a16 * a16
  let a64 := a32 * a32
  let a128 := a64 * a64
  a2 * a4 * a8 * a16 * a32 * a64 * a128

theorem inv_eq_pow (a : GF8) : inv a = a ^ 254 := by
  simp only [inv]
  ring

protected theorem mul_inv_cancel₀ (a : GF8) (ha : a ≠ 0) : a * inv a = 1 := by
  have hval : a.val.toNat ≠ 0 := fun h => ha (GF8.ext (BitVec.eq_of_toNat_eq h))
  calc a * inv a = a ^ 255 := by
        rw [inv_eq_pow]
        ring
    _ = (gen ^ 255) ^ byteAt logTable a.val.toNat := by
        rw [← pow_mul, mul_comm, pow_mul, gen_pow_logTable a hval]
    _ = 1 := by rw [gen_pow_255, one_pow]

instance : Field GF8 where
  inv := inv
  mul_inv_cancel := GF8.mul_inv_cancel₀
  inv_zero := by decide +kernel
  exists_pair_ne := ⟨0, 1, by decide +kernel⟩
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

instance : CharP GF8 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero (by decide +kernel) (by decide +kernel)

/-- `GF8` and the numbers below 2⁸ its coefficient vectors spell. -/
def equivFin : GF8 ≃ Fin (2 ^ 8) := ⟨fun a => a.val.toFin, fun n => ⟨BitVec.ofFin n⟩,
  fun _ => rfl, fun _ => rfl⟩

instance : Fintype GF8 := Fintype.ofEquiv (Fin (2 ^ 8)) equivFin.symm

theorem card : Fintype.card GF8 = 2 ^ 8 := by
  rw [Fintype.card_congr equivFin, Fintype.card_fin]

end GF8

end Hekate
