-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Tower.Levels

/-!
# Products on coordinates

The kernel multiplies two elements of a level above GF(2⁸) by unfolding every field instance below
it, and a power in GF(2¹²⁸) costs it about half a second a product. On coordinates the same product
is arithmetic on numbers, which the kernel computes natively. `mulStep` builds a level's product
from the product of the level below: with halves of `w` bits, ω² = ω + τ and characteristic 2,

  (x₀ + x₁ω)(y₀ + y₁ω) = x₀y₀ + τx₁y₁ + ((x₀ + x₁)(y₀ + y₁) + x₀y₀)ω

(`toNat_mul_quadratic`), and its inverse from the inverse below: z⁻¹ = n⁻¹·(x₀ + x₁ + x₁ω)
with the norm n = x₀(x₀ + x₁) + τx₁² (`toNat_inv_quadratic`). GF(2⁸) multiplies and inverts
through the tables of `GF8`, the powers of x + 1 and their logarithms (`toNat_mul8`,
`toNat_inv8`). `mul8` to `mul256` and `inv8` to `inv256` are the levels' products and inverses
on coordinates, and `powBits` squares along an exponent's bits for any product, which turns a
power in a level into a power on its coordinates (`powBits_eq`, `toNat_powBits`).
-/

@[expose] public section

namespace Hekate

open Coords

/-- A level's product on coordinates, from the product `mul` of the level below, its width `w`
and the coordinates `t` of its τ. -/
def mulStep (mul : ℕ → ℕ → ℕ) (w t a b : ℕ) : ℕ :=
  let a₀ := a % 2 ^ w
  let a₁ := a / 2 ^ w
  let b₀ := b % 2 ^ w
  let b₁ := b / 2 ^ w
  let p₀ := mul a₀ b₀
  2 ^ w * (mul (a₀ ^^^ a₁) (b₀ ^^^ b₁) ^^^ p₀) + (p₀ ^^^ mul t (mul a₁ b₁))

theorem toNat_mul_quadratic {K : Type*} [Field K] [CharP K 2] [Coords K] {τ : K}
    {mul : ℕ → ℕ → ℕ} (hmul : ∀ x y : K, toNat (x * y) = mul (toNat x) (toNat y))
    (x y : QuadraticAlgebra K τ 1) :
    toNat (x * y) = mulStep mul (width K) (toNat τ) (toNat x) (toNat y) := by
  have hre : (x * y).re = x.re * y.re + τ * (x.im * y.im) := by
    rw [QuadraticAlgebra.re_mul, mul_assoc]
  have him : (x * y).im = (x.re + x.im) * (y.re + y.im) + x.re * y.re := by
    rw [QuadraticAlgebra.im_mul]
    linear_combination (-(x.re * y.re)) * (CharTwo.two_eq_zero : (2 : K) = 0)
  simp only [mulStep, toNat_mod_two_pow, toNat_div_two_pow]
  rw [toNat_quadratic (x * y), hre, him]
  simp only [toNat_add, hmul]

/-- GF(2⁸)'s product on coordinates, x·y = gen^(log x + log y). -/
def mul8 (a b : ℕ) : ℕ :=
  if a = 0 ∨ b = 0 then 0
  else GF8.byteAt GF8.expTable (GF8.byteAt GF8.logTable a + GF8.byteAt GF8.logTable b)

theorem gen_pow_logTable (z : GF8) (hz : toNat z ≠ 0) :
    GF8.gen ^ GF8.byteAt GF8.logTable (toNat z) = z :=
  GF8.gen_pow_logTable z hz

theorem toNat_mul8 (x y : GF8) : toNat (x * y) = mul8 (toNat x) (toNat y) := by
  have hz : toNat (0 : GF8) = 0 := rfl
  rw [mul8]
  split
  · rename_i h
    rcases h with h | h
    · rw [toNat_injective (h.trans hz.symm), zero_mul, hz]
    · rw [toNat_injective (h.trans hz.symm), mul_zero, hz]
  · rename_i h
    have hlt : GF8.byteAt GF8.logTable (toNat x) + GF8.byteAt GF8.logTable (toNat y) < 510 := by
      have := GF8.logTable_lt _ (toNat_lt x)
      have := GF8.logTable_lt _ (toNat_lt y)
      omega
    rw [GF8.byteAt_expTable _ hlt, pow_add, gen_pow_logTable x (fun h' => h (Or.inl h')),
      gen_pow_logTable y (fun h' => h (Or.inr h'))]
    rfl

/-- GF(2⁸)'s inverse on coordinates, x⁻¹ = gen^(255 − log x). -/
def inv8 (a : ℕ) : ℕ :=
  if a = 0 then 0 else GF8.byteAt GF8.expTable (255 - GF8.byteAt GF8.logTable a)

theorem toNat_inv8 (x : GF8) : toNat x⁻¹ = inv8 (toNat x) := by
  have hz : toNat (0 : GF8) = 0 := rfl
  rw [inv8]
  split
  · rename_i h
    rw [toNat_injective (h.trans hz.symm), inv_zero, hz]
  · rename_i h
    have hl := GF8.logTable_lt _ (toNat_lt x)
    have hinv : x * GF8.gen ^ (255 - GF8.byteAt GF8.logTable (toNat x)) = 1 := by
      calc x * GF8.gen ^ (255 - GF8.byteAt GF8.logTable (toNat x))
          = GF8.gen ^ GF8.byteAt GF8.logTable (toNat x) *
              GF8.gen ^ (255 - GF8.byteAt GF8.logTable (toNat x)) := by
            rw [gen_pow_logTable x h]
        _ = 1 := by rw [← pow_add, Nat.add_sub_cancel' hl.le, GF8.gen_pow_255]
    rw [inv_eq_of_mul_eq_one_right hinv, GF8.byteAt_expTable _ (by omega)]
    rfl

/-- A level's inverse on coordinates, z⁻¹ = n⁻¹·(x₀ + x₁ + x₁ω) with the norm
n = x₀(x₀ + x₁) + τx₁², from the product `mul` and the inverse `inv` of the level below. -/
def invStep (mul : ℕ → ℕ → ℕ) (inv : ℕ → ℕ) (w t a : ℕ) : ℕ :=
  let a₀ := a % 2 ^ w
  let a₁ := a / 2 ^ w
  let s := a₀ ^^^ a₁
  let m := inv (mul a₀ s ^^^ mul t (mul a₁ a₁))
  2 ^ w * mul m a₁ + mul m s

theorem toNat_inv_quadratic {K : Type*} [Field K] [CharP K 2] [Coords K] {τ : K}
    [Fact (NoRoot τ)] {mul : ℕ → ℕ → ℕ} {inv : ℕ → ℕ}
    (hmul : ∀ x y : K, toNat (x * y) = mul (toNat x) (toNat y))
    (hinv : ∀ x : K, toNat x⁻¹ = inv (toNat x)) (z : QuadraticAlgebra K τ 1) :
    toNat z⁻¹ = invStep mul inv (width K) (toNat τ) (toNat z) := by
  have hnorm : QuadraticAlgebra.norm z = z.re * (z.re + z.im) + τ * (z.im * z.im) := by
    rw [QuadraticAlgebra.norm_def]
    linear_combination (-(τ * z.im * z.im)) * (CharTwo.two_eq_zero : (2 : K) = 0)
  have hre : z⁻¹.re = (z.re * (z.re + z.im) + τ * (z.im * z.im))⁻¹ * (z.re + z.im) := by
    rw [QuadraticAlgebra.inv_def, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_star, hnorm,
      smul_eq_mul, one_mul]
  have him : z⁻¹.im = (z.re * (z.re + z.im) + τ * (z.im * z.im))⁻¹ * z.im := by
    rw [QuadraticAlgebra.inv_def, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_star, hnorm,
      smul_eq_mul, CharTwo.neg_eq]
  simp only [invStep, toNat_mod_two_pow, toNat_div_two_pow]
  rw [toNat_quadratic z⁻¹, hre, him]
  simp only [toNat_add, hmul, hinv]

/-- GF(2¹⁶)'s product on coordinates. -/
def mul16 : ℕ → ℕ → ℕ := mulStep mul8 (width GF8) (toNat τ8)

theorem toNat_mul16 (x y : GF16) : toNat (x * y) = mul16 (toNat x) (toNat y) :=
  toNat_mul_quadratic (K := GF8) toNat_mul8 x y

/-- GF(2¹⁶)'s inverse on coordinates. -/
def inv16 : ℕ → ℕ := invStep mul8 inv8 (width GF8) (toNat τ8)

theorem toNat_inv16 (x : GF16) : toNat x⁻¹ = inv16 (toNat x) :=
  toNat_inv_quadratic (K := GF8) toNat_mul8 toNat_inv8 x

/-- GF(2³²)'s product on coordinates. -/
def mul32 : ℕ → ℕ → ℕ := mulStep mul16 (width GF16) (toNat τ16)

theorem toNat_mul32 (x y : GF32) : toNat (x * y) = mul32 (toNat x) (toNat y) :=
  toNat_mul_quadratic (K := GF16) toNat_mul16 x y

/-- GF(2³²)'s inverse on coordinates. -/
def inv32 : ℕ → ℕ := invStep mul16 inv16 (width GF16) (toNat τ16)

theorem toNat_inv32 (x : GF32) : toNat x⁻¹ = inv32 (toNat x) :=
  toNat_inv_quadratic (K := GF16) toNat_mul16 toNat_inv16 x

/-- GF(2⁶⁴)'s product on coordinates. -/
def mul64 : ℕ → ℕ → ℕ := mulStep mul32 (width GF32) (toNat τ32)

theorem toNat_mul64 (x y : GF64) : toNat (x * y) = mul64 (toNat x) (toNat y) :=
  toNat_mul_quadratic (K := GF32) toNat_mul32 x y

/-- GF(2⁶⁴)'s inverse on coordinates. -/
def inv64 : ℕ → ℕ := invStep mul32 inv32 (width GF32) (toNat τ32)

theorem toNat_inv64 (x : GF64) : toNat x⁻¹ = inv64 (toNat x) :=
  toNat_inv_quadratic (K := GF32) toNat_mul32 toNat_inv32 x

/-- GF(2¹²⁸)'s product on coordinates. -/
def mul128 : ℕ → ℕ → ℕ := mulStep mul64 (width GF64) (toNat τ64)

theorem toNat_mul128 (x y : GF128) : toNat (x * y) = mul128 (toNat x) (toNat y) :=
  toNat_mul_quadratic (K := GF64) toNat_mul64 x y

/-- GF(2¹²⁸)'s inverse on coordinates. -/
def inv128 : ℕ → ℕ := invStep mul64 inv64 (width GF64) (toNat τ64)

theorem toNat_inv128 (x : GF128) : toNat x⁻¹ = inv128 (toNat x) :=
  toNat_inv_quadratic (K := GF64) toNat_mul64 toNat_inv64 x

/-- GF(2²⁵⁶)'s product on coordinates. -/
def mul256 : ℕ → ℕ → ℕ := mulStep mul128 (width GF128) (toNat τ128)

theorem toNat_mul256 (x y : GF256) : toNat (x * y) = mul256 (toNat x) (toNat y) :=
  toNat_mul_quadratic (K := GF128) toNat_mul128 x y

/-- GF(2²⁵⁶)'s inverse on coordinates. -/
def inv256 : ℕ → ℕ := invStep mul128 inv128 (width GF128) (toNat τ128)

theorem toNat_inv256 (x : GF256) : toNat x⁻¹ = inv256 (toNat x) :=
  toNat_inv_quadratic (K := GF128) toNat_mul128 toNat_inv128 x

theorem mulStep_zero {mul : ℕ → ℕ → ℕ} (h : ∀ c, mul c 0 = 0) (w t c : ℕ) :
    mulStep mul w t c 0 = 0 := by
  simp [mulStep, h]

/-- Below the lower level's width a level's product is the lower level's. -/
theorem mulStep_low {mul : ℕ → ℕ → ℕ} (h : ∀ c, mul c 0 = 0) {w t a b : ℕ} (ha : a < 2 ^ w)
    (hb : b < 2 ^ w) : mulStep mul w t a b = mul a b := by
  simp [mulStep, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt ha,
    Nat.div_eq_of_lt hb, h]

theorem mul8_zero (c : ℕ) : mul8 c 0 = 0 := by
  simp [mul8]

theorem mul16_zero : ∀ c, mul16 c 0 = 0 := mulStep_zero mul8_zero _ _

theorem mul32_zero : ∀ c, mul32 c 0 = 0 := mulStep_zero mul16_zero _ _

theorem mul64_zero : ∀ c, mul64 c 0 = 0 := mulStep_zero mul32_zero _ _

theorem mul128_zero : ∀ c, mul128 c 0 = 0 := mulStep_zero mul64_zero _ _

theorem mul16_low {a b : ℕ} (ha : a < 2 ^ 8) (hb : b < 2 ^ 8) : mul16 a b = mul8 a b :=
  mulStep_low mul8_zero ha hb

theorem mul32_low {a b : ℕ} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) : mul32 a b = mul16 a b :=
  mulStep_low mul16_zero ha hb

theorem mul64_low {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : mul64 a b = mul32 a b :=
  mulStep_low mul32_zero ha hb

theorem mul128_low {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : mul128 a b = mul64 a b :=
  mulStep_low mul64_zero ha hb

theorem mul256_low {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) : mul256 a b = mul128 a b :=
  mulStep_low mul128_zero ha hb

/-- `x ^ e` for the product `mul` with unit `one`, squaring along the low `fuel` bits of `e`. -/
def powBits {M : Type*} (mul : M → M → M) (one x : M) : ℕ → ℕ → M
  | 0, _ => one
  | fuel + 1, e =>
    let y := powBits mul one x fuel (e / 2)
    if e % 2 = 1 then mul (mul y y) x else mul y y

theorem powBits_eq {M : Type*} [Monoid M] (x : M) :
    ∀ fuel e, e < 2 ^ fuel → powBits (· * ·) 1 x fuel e = x ^ e
  | 0, e, h => by
    have he : e = 0 := by simpa using h
    simp [powBits, he]
  | fuel + 1, e, h => by
    have hhalf : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at h
      omega
    simp only [powBits]
    rw [powBits_eq x fuel (e / 2) hhalf]
    split
    · rw [← pow_add, ← pow_succ]
      congr 1
      omega
    · rw [← pow_add]
      congr 1
      omega

theorem toNat_powBits {K : Type*} [Monoid K] [Add K] [Coords K] {mul : ℕ → ℕ → ℕ}
    (hmul : ∀ x y : K, toNat (x * y) = mul (toNat x) (toNat y)) (x : K) :
    ∀ fuel e, toNat (powBits (· * ·) 1 x fuel e) = powBits mul (toNat (1 : K)) (toNat x) fuel e
  | 0, _ => rfl
  | fuel + 1, e => by
    simp only [powBits]
    split <;> simp only [hmul, toNat_powBits hmul x fuel (e / 2)]

end Hekate
