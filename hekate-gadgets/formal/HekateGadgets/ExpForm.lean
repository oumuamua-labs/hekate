-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Air.Columns
public import Hekate.Air.Rank
public import Hekate.Air.SatCheck
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.FieldTheory.Finite.Basic

/-!
# The exponent form

The modmul chiplet checks integer arithmetic as products of powers of a field element `G`, and
such a product fixes the sum of its exponents only modulo the order of `G`. This file proves
that the `G` of `ExpBasis::new` has the largest order possible, 2¹²⁸ − 1, which makes two
powers agree exactly when their exponents agree modulo 2¹²⁸ − 1 (`generator_pow_eq_pow_iff`).

`ExpBasis::new` takes `G` from `primitive_element`, which tests candidates from 2⁶⁴ on
against the primes of `GROUP_ORDER_PRIMES`. The kernel runs that search on coordinates, as
`Hekate.Air.Rank` does, and finds 2⁶⁴ + 2 (`primitiveElement_eq`). The tested primes are
all the primes of 2¹²⁸ − 1 (`groupOrder_eq_prod`), and a candidate that passes each of
them has full order (`orderOf_generator`). The chiplet builds its powers from the table
`ExpBasis::new` fills by squaring, whose slot `i` holds G^(2^i) (`powTable_getElem`), and
from factors 1 + b·(x + 1), which are x^b on a bit `b` (`bitFactor_eq`).

With these, the modmul proof reads a product of factors over a word's bits as `G` raised to
the word's value, and an equation between two such products as a congruence of integers
modulo 2¹²⁸ − 1, in GF(2²⁵⁶) where the verifier evaluates it (`generator256_pow_eq_pow_iff`).
-/

@[expose] public section

namespace HekateGadgets

open Hekate Coords

/-- `hekate_gadgets::atoms::exp_form::GROUP_BITS`. -/
def groupBits : ℕ := 128

/-- `hekate_gadgets::atoms::exp_form::GROUP_ORDER`, the order of GF(2¹²⁸)*. -/
def groupOrder : ℕ := 2 ^ 128 - 1

/-- `hekate_gadgets::atoms::exp_form::GROUP_ORDER_PRIMES`. -/
def groupOrderPrimes : List ℕ :=
  [3, 5, 17, 257, 641, 65537, 274177, 6700417, 67280421310721]

/-- `hekate_gadgets::atoms::exp_form::SEARCH_WINDOW`. -/
def searchWindow : ℕ := 4096

/-- `hekate_gadgets::atoms::exp_form::pow`, squaring and multiplying
from the exponent's lowest bit, for exponents below 2¹²⁸. -/
noncomputable def pow (base : GF128) (exp : ℕ) : GF128 :=
  go 128 1 base exp
where
  go : ℕ → GF128 → GF128 → ℕ → GF128
    | 0, acc, _, _ => acc
    | fuel + 1, acc, sq, exp =>
      if exp = 0 then acc
      else go fuel (if exp % 2 = 1 then acc * sq else acc) (sq * sq) (exp / 2)

/-- `hekate_gadgets::atoms::exp_form::primitive_element`, the first candidate from 2⁶⁴ on
whose power `GROUP_ORDER / p` differs from 1 for each prime `p` of `GROUP_ORDER_PRIMES`. -/
noncomputable def primitiveElement : Option GF128 :=
  ((List.range searchWindow).map fun i => (ofNat (2 ^ 64 + i) : GF128)).find? fun g =>
    groupOrderPrimes.all fun p => pow g (groupOrder / p) != 1

/-- Generator that `primitive_element` finds. -/
def generator : GF128 :=
  ofNat (2 ^ 64 + 2)

/-- `hekate_gadgets::atoms::exp_form::ExpBasis::tower_pow2`, which `ExpBasis::new` fills
by squaring the generator into each of its `GROUP_BITS` slots in turn. -/
noncomputable def powTable : List GF128 :=
  List.iterate (fun x => x * x) generator groupBits

/-- Generator lifted into GF(2²⁵⁶), where the verifier evaluates every constraint. -/
def generator256 : GF256 :=
  generator.toGF256

theorem pow.go_eq : ∀ fuel acc sq exp, exp < 2 ^ fuel → pow.go fuel acc sq exp = acc * sq ^ exp
  | 0, acc, sq, exp, h => by
    obtain rfl : exp = 0 := by simpa using h
    simp [pow.go]
  | fuel + 1, acc, sq, exp, h => by
    have hhalf : exp / 2 < 2 ^ fuel := by
      rw [pow_succ] at h
      omega
    simp only [pow.go]
    split_ifs with h0 hodd
    · simp [h0]
    · rw [pow.go_eq fuel _ _ _ hhalf, ← pow_two, ← pow_mul, mul_assoc, ← pow_succ']
      congr 2
      omega
    · rw [pow.go_eq fuel _ _ _ hhalf, ← pow_two, ← pow_mul]
      congr 2
      omega

theorem pow_eq (base : GF128) {exp : ℕ} (h : exp < 2 ^ 128) : pow base exp = base ^ exp := by
  rw [pow, pow.go_eq 128 1 base exp h, one_mul]

theorem toNat_pow (x : GF128) {e : ℕ} (he : e < 2 ^ 128) :
    toNat (x ^ e) = powBits mul128 1 (toNat x) 128 e := by
  rw [← powBits_eq x 128 e he, toNat_powBits toNat_mul128, toNat_one128]

theorem groupOrder_div_lt (p : ℕ) : groupOrder / p < 2 ^ 128 :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)

theorem pow_groupOrder_div_bne_one (x : GF128) (p : ℕ) :
    (pow x (groupOrder / p) != 1) = (powBits mul128 1 (toNat x) 128 (groupOrder / p) != 1) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, pow_eq x (groupOrder_div_lt p), ne_eq, ne_eq,
    ← toNat_injective.eq_iff, toNat_pow x (groupOrder_div_lt p), toNat_one128]

/-- Search of `primitive_element` on coordinates, which the kernel runs. -/
theorem search_eq : ((List.range searchWindow).find? fun i =>
    groupOrderPrimes.all fun p =>
      powBits mul128 1 (toNat (ofNat (2 ^ 64 + i) : GF128)) 128 (groupOrder / p) != 1) =
    some 2 := by
  decide +kernel

theorem find?_map_eq {α β : Type*} {f : β → α} {p : α → Bool} {q : β → Bool}
    (h : ∀ b, p (f b) = q b) : ∀ l : List β, (l.map f).find? p = (l.find? q).map f
  | [] => rfl
  | b :: l => by
    rw [List.map_cons, List.find?_cons, List.find?_cons, h b]
    cases q b
    · exact find?_map_eq h l
    · rfl

/-- `primitive_element` finds the tower element 2⁶⁴ + 2. -/
theorem primitiveElement_eq : primitiveElement = some generator := by
  rw [primitiveElement, find?_map_eq (f := fun i => (ofNat (2 ^ 64 + i) : GF128))
    (p := fun g => groupOrderPrimes.all fun p => pow g (groupOrder / p) != 1)
    (fun i => congrArg groupOrderPrimes.all (funext fun p => pow_groupOrder_div_bne_one _ p)),
    search_eq]
  rfl

theorem groupOrderPrimes_prime : ∀ p ∈ groupOrderPrimes, p.Prime := by
  intro p hp
  simp only [groupOrderPrimes, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact omegaOrder_prime | norm_num

theorem groupOrder_eq_prod : groupOrder = groupOrderPrimes.prod := by
  decide

theorem mem_groupOrderPrimes {q : ℕ} (hq : q.Prime) (hdvd : q ∣ groupOrder) :
    q ∈ groupOrderPrimes := by
  rw [groupOrder_eq_prod] at hdvd
  obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
  rwa [(Nat.prime_dvd_prime_iff_eq hq (groupOrderPrimes_prime a ha)).mp hqa]

theorem generator_ne_zero : generator ≠ 0 := by
  decide +kernel

theorem generator_pow_groupOrder : generator ^ groupOrder = 1 := by
  have h := FiniteField.pow_card_sub_one_eq_one generator generator_ne_zero
  rw [GF128.card] at h
  exact h

/-- `G` has order 2¹²⁸ − 1 and generates GF(2¹²⁸)*. -/
theorem orderOf_generator : orderOf generator = groupOrder := by
  apply orderOf_eq_of_pow_and_pow_div_prime generator_pow_groupOrder
  intro p hp hdvd
  have passes := List.find?_some search_eq
  have hall := List.all_eq_true.mp passes p (mem_groupOrderPrimes hp hdvd)
  rw [← pow_groupOrder_div_bne_one, bne_iff_ne, pow_eq _ (groupOrder_div_lt p)] at hall
  exact hall

theorem generator_pow_eq_pow_iff {a b : ℕ} :
    generator ^ a = generator ^ b ↔ a ≡ b [MOD groupOrder] := by
  rw [← orderOf_generator]
  exact (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨groupOrder, by decide, generator_pow_groupOrder⟩).pow_eq_pow_iff_modEq

theorem generator_pow_injective {a b : ℕ} (ha : a < groupOrder) (hb : b < groupOrder)
    (h : generator ^ a = generator ^ b) : a = b := by
  rw [← orderOf_generator] at ha hb
  exact pow_injOn_Iio_orderOf ha hb h

theorem generator256_pow (n : ℕ) : generator256 ^ n = (generator ^ n).toGF256 := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    rfl
  | succ n ih => rw [pow_succ, ih, pow_succ, GF128.toGF256_mul, generator256]

theorem generator256_pow_eq_pow_iff {a b : ℕ} :
    generator256 ^ a = generator256 ^ b ↔ a ≡ b [MOD groupOrder] := by
  rw [generator256_pow, generator256_pow, GF128.toGF256_injective.eq_iff, generator_pow_eq_pow_iff]

theorem iterate_square (x : GF128) : ∀ i, (fun y => y * y)^[i] x = x ^ 2 ^ i
  | 0 => by simp
  | i + 1 => by
    rw [Function.iterate_succ_apply', iterate_square x i, ← pow_add, pow_succ, mul_two]

theorem length_powTable : powTable.length = groupBits :=
  List.length_iterate ..

/-- Slot `i` of the table holds G^(2^i). -/
theorem powTable_getElem (i : ℕ) (hi : i < powTable.length) :
    powTable[i] = generator ^ 2 ^ i := by
  simp only [powTable, List.getElem_iterate, iterate_square]

/-- On bit `b`, the factor 1 + b·(x + 1) is x^b. -/
theorem bitFactor_eq (x : GF256) {b : GF256} (hb : b = 0 ∨ b = 1) :
    1 + b * (x + 1) = x ^ toNat b := by
  rcases hb with rfl | rfl
  · rw [zero_mul, add_zero, toNat_zero, pow_zero]
  · rw [one_mul, add_comm x 1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add,
      ColumnType.toNat_one, pow_one]

end HekateGadgets
