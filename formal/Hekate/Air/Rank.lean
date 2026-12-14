-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Tower.Compute
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic.NormNum.Prime

/-!
# The rank generator

An ordered bus labels the `t`-th emit of an endpoint with ω^(base + t), and the labels tell emits
apart only while the exponents stay below the order of ω. hekate fixes ω as `OMEGA`, the power
v^((2¹²⁸ − 1) / p) of the tower element v whose coordinate 64 alone is set, and states that its
order is exactly the prime `p = OMEGA_ORDER`, the cofactor of 274177 in 2⁶⁴ + 1
(`hekate_program::permutation::rank`). The theorems here check both statements rather than trust
them. The kernel computes ω from v (`omega_def`), and p is prime by a Lucas certificate with base
3 over the factorization p − 1 = 2⁸·5·47·373·2998279 (`omegaOrder_prime`). Hence ω has order p
(`orderOf_omega`), and two exponents below p give two labels (`omega_pow_injective`).

The kernel computes each large power through `powBits`, which squares along the
exponent's bits (`powBits_eq`), and a power in GF(2¹²⁸) on its coordinates,
where a product is arithmetic on numbers (`toNat_powBits`, `toNat_mul128`).
-/

@[expose] public section

namespace Hekate

/-- `hekate_program::permutation::rank::OMEGA_ORDER`. -/
def omegaOrder : ℕ := 67280421310721

/-- `hekate_program::permutation::rank::OMEGA`. -/
def omega : GF128 := Coords.ofNat 0xf90ac8aaf4e3ef21c3a64356fb127046

theorem two_pow_sixty_four_add_one : 2 ^ 64 + 1 = 274177 * omegaOrder := by decide

theorem omegaOrder_sub_one : omegaOrder - 1 = 2 ^ 8 * 5 * 47 * 373 * 2998279 := by decide

theorem omegaOrder_prime : Nat.Prime omegaOrder := by
  apply lucas_primality omegaOrder 3
  · rw [← powBits_eq _ 46 _ (by decide)]
    decide +kernel
  · intro q hq hdvd
    have hone : ∀ r, Nat.Prime r → q ∣ r → q = r := fun r hr h =>
      (Nat.prime_dvd_prime_iff_eq hq hr).mp h
    rw [omegaOrder_sub_one] at hdvd
    have hcases : q = 2 ∨ q = 5 ∨ q = 47 ∨ q = 373 ∨ q = 2998279 := by
      rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
      · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
          · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
            · exact Or.inl (hone 2 Nat.prime_two (hq.dvd_of_dvd_pow h))
            · exact Or.inr (Or.inl (hone 5 (by norm_num) h))
          · exact Or.inr (Or.inr (Or.inl (hone 47 (by norm_num) h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hone 373 (by norm_num) h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hone 2998279 (by norm_num) h))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      · rw [← powBits_eq _ 46 _ (by decide)]
        decide +kernel

/-- `OMEGA` is v^((2¹²⁸ − 1) / p) for the tower element v whose coordinate 64 alone is set. -/
theorem omega_def :
    omega = (Coords.ofNat (2 ^ 64) : GF128) ^ ((2 ^ 128 - 1) / omegaOrder) := by
  rw [← powBits_eq _ 83 _ (by decide)]
  apply Coords.toNat_injective
  rw [toNat_powBits toNat_mul128]
  decide +kernel

theorem omega_pow_order : omega ^ omegaOrder = 1 := by
  rw [← powBits_eq _ 46 _ (by decide)]
  apply Coords.toNat_injective
  rw [toNat_powBits toNat_mul128]
  decide +kernel

theorem omega_ne_one : omega ≠ 1 := by decide +kernel

theorem orderOf_omega : orderOf omega = omegaOrder := by
  have := Fact.mk omegaOrder_prime
  exact orderOf_eq_prime omega_pow_order omega_ne_one

/-- Two exponents below `OMEGA_ORDER` give two labels. -/
theorem omega_pow_injective {a b : ℕ} (ha : a < omegaOrder) (hb : b < omegaOrder)
    (h : omega ^ a = omega ^ b) : a = b := by
  rw [← orderOf_omega] at ha hb
  exact pow_injOn_Iio_orderOf ha hb h

end Hekate
