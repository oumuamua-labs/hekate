-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import HekateGadgets.IntArith.Chains
public import Mathlib.Data.Nat.Size

/-!
# Multiplication by a constant

`mod_reduction` needs the product of its quotient and public modulus, and `mul_const` builds it
from the constant's signed binary digits, adding or subtracting one shifted copy of the operand
per digit. No root pins the last carry of each step. `mulConst_eq` proves that at the widths of
the code's layout no step loses one, and on operand bits vanishing roots make the result the
operand times the constant.
-/

@[expose] public section

namespace HekateGadgets.IntArith

open Hekate Coords

/-- `hekate_gadgets::atoms::int_arith::NafDigit`, the digit `±2^shift`. -/
structure NafDigit where
  shift : ℕ
  negative : Bool
deriving DecidableEq, Repr

namespace NafDigit

/-- The digit's value, `-2^shift` when negative and `2^shift` otherwise. -/
def val (d : NafDigit) : ℤ := if d.negative then -(2 ^ d.shift) else 2 ^ d.shift

end NafDigit

/-- The digits the loop of `hekate_gadgets::atoms::int_arith::naf_digits`
emits from the low end, `c` left to write from position `shift`. -/
def nafLow (c shift : ℕ) : List NafDigit :=
  if c = 0 then []
  else if c % 2 = 0 then nafLow (c / 2) (shift + 1)
  else if c % 4 = 1 then ⟨shift, false⟩ :: nafLow ((c - 1) / 2) (shift + 1)
  else ⟨shift, true⟩ :: nafLow ((c + 1) / 2) (shift + 1)
termination_by c
decreasing_by all_goals omega

/-- `hekate_gadgets::atoms::int_arith::naf_digits`, highest digit first. -/
def nafDigits (c : ℕ) : List NafDigit := (nafLow c 0).reverse

/-- Sum of the digits' values. -/
def nafSum (ds : List NafDigit) : ℤ := (ds.map NafDigit.val).sum

/-- Each partial sum from `acc` on, taking the digits in order, is positive. -/
def PosRun : ℤ → List NafDigit → Prop
  | _, [] => True
  | acc, d :: ds => 0 < acc + d.val ∧ PosRun (acc + d.val) ds

/-- `hekate_gadgets::atoms::int_arith::product_width`, the bit length of `p · (2^n - 1)`. -/
def productWidth (p n : ℕ) : ℕ :=
  if p = 0 ∨ n = 0 then 0
  else
    n + Nat.size p - 1 +
      if p - 2 ^ (Nat.size p - 1) ≠ 0 ∧
        (Nat.size p ≤ n ∨ p ≤ (p - 2 ^ (Nat.size p - 1)) * 2 ^ n) then 1 else 0

/-- Loop of `hekate_gadgets::atoms::int_arith::mul_const_scratch_widths` over the digits after
the first, giving each digit's result and chain widths from the partial product and last width. -/
def widthsFrom (n : ℕ) : ℤ → ℕ → List NafDigit → List (ℕ × ℕ)
  | _, _, [] => []
  | p, prev, d :: ds =>
    let width := productWidth (p + d.val).natAbs n
    (width, if d.negative then max prev (d.shift + n) else width) ::
      widthsFrom n (p + d.val) width ds

/-- `hekate_gadgets::atoms::int_arith::MulConstLayout`. -/
structure MulConstLayout where
  digits : List NafDigit
  scratchResultWidths : List ℕ
  scratchCarryWidths : List ℕ
  resultWidth : ℕ

/-- `hekate_gadgets::atoms::int_arith::mul_const_scratch_widths`
for an `n`-bit operand: the last result width is the product's. -/
def mulConstLayout (n constant : ℕ) : MulConstLayout :=
  match nafDigits constant with
  | [] => ⟨[], [], [], 1⟩
  | d :: ds =>
    let ws := widthsFrom n (2 ^ d.shift) (d.shift + n) ds
    ⟨d :: ds, (ws.map Prod.fst).dropLast, ws.map Prod.snd,
      ((ws.map Prod.fst).getLast?).getD (d.shift + n)⟩

section Transcription

variable {R : Type*} [Add R] [Mul R] [Zero R] [One R]

/-- The operand shifted up by `shift` and cut or padded to `w`
cells, `shifted(shift, k)` of `mul_const` at every `k < w`. -/
def shifted (x : List R) (shift w : ℕ) : List R := padTo w (List.replicate shift 0 ++ x)

/-- Steps of `mul_const` past the top digit, each chaining `acc` with the shifted operand into its
result, rooting the cells past the chain and passing the padded result on as `acc`. -/
def mulConstSteps (x : List R) :
    List R → List NafDigit → List ℕ → List (List R) → List (List R) → List R
  | acc, d :: ds, w :: ws, res :: ress, car :: cars =>
    chain d.negative none (padTo w acc) (shifted x d.shift w) (padTo w res) car ++ res.drop w ++
      mulConstSteps x (padTo w res) ds ws ress cars
  | _, _, _, _, _ => []

/-- `hekate_gadgets::atoms::int_arith::mul_const`, the roots that make `result`
the operand `x` times `constant` through scratch results and carries. -/
def mulConst (x result : List R) (scratchResults scratchCarries : List (List R))
    (constant : ℕ) : List R :=
  match nafDigits constant with
  | [] => result
  | [d] => List.zipWith (· + ·) result (shifted x d.shift result.length)
  | d :: e :: ds =>
    mulConstSteps x (shifted x d.shift (d.shift + x.length)) (e :: ds)
      (mulConstLayout x.length constant).scratchCarryWidths (scratchResults ++ [result])
      scratchCarries

end Transcription

/-- `hekate_gadgets::atoms::int_arith::MulConst::new`, the check that the result
width, scratch count and carry widths are those of `mulConstLayout`. -/
structure MulConstShape {R : Type*} (x result : List R)
    (scratchResults scratchCarries : List (List R)) (constant : ℕ) : Prop where
  resultWidth : result.length = (mulConstLayout x.length constant).resultWidth
  resultCount :
    scratchResults.length = (mulConstLayout x.length constant).scratchResultWidths.length
  carryWidths :
    scratchCarries.map List.length = (mulConstLayout x.length constant).scratchCarryWidths

/-! ## The digits -/

theorem nafSum_cons (d : NafDigit) (ds : List NafDigit) : nafSum (d :: ds) = d.val + nafSum ds := by
  simp [nafSum]

theorem nafSum_reverse (ds : List NafDigit) : nafSum ds.reverse = nafSum ds := by
  rw [nafSum, nafSum, List.map_reverse, List.sum_reverse_int]

theorem nafSum_nafLow (c shift : ℕ) : nafSum (nafLow c shift) = c * 2 ^ shift := by
  induction c using Nat.strong_induction_on generalizing shift with
  | _ c ih =>
    rw [nafLow]
    split_ifs with h0 h2 h4
    · simp [nafSum, h0]
    · have hc : (c : ℤ) = 2 * ((c / 2 : ℕ) : ℤ) := by omega
      rw [ih (c / 2) (by omega), hc, pow_succ]
      ring
    · have hc : (c : ℤ) = 2 * (((c - 1) / 2 : ℕ) : ℤ) + 1 := by omega
      rw [nafSum_cons, ih ((c - 1) / 2) (by omega), hc, pow_succ,
        show NafDigit.val ⟨shift, false⟩ = 2 ^ shift from rfl]
      ring
    · have hc : (c : ℤ) = 2 * (((c + 1) / 2 : ℕ) : ℤ) - 1 := by omega
      rw [nafSum_cons, ih ((c + 1) / 2) (by omega), hc, pow_succ,
        show NafDigit.val ⟨shift, true⟩ = -(2 ^ shift) from rfl]
      ring

theorem nafSum_nafDigits (c : ℕ) : nafSum (nafDigits c) = c := by
  rw [nafDigits, nafSum_reverse, nafSum_nafLow, pow_zero, mul_one]

theorem posRun_append_singleton : ∀ (acc : ℤ) (l : List NafDigit) (d : NafDigit),
    PosRun acc (l ++ [d]) ↔ PosRun acc l ∧ 0 < acc + nafSum l + d.val
  | acc, [], d => by simp [PosRun, nafSum]
  | acc, e :: l, d => by
    simp only [List.cons_append, PosRun, nafSum_cons, posRun_append_singleton (acc + e.val) l d]
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact ⟨⟨h0, h1⟩, by linarith⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩
      exact ⟨h0, h1, by linarith⟩

theorem posRun_nafLow (c shift : ℕ) : PosRun 0 (nafLow c shift).reverse := by
  induction c using Nat.strong_induction_on generalizing shift with
  | _ c ih =>
    rw [nafLow]
    split_ifs with h0 h2 h4
    · exact trivial
    · exact ih (c / 2) (by omega) (shift + 1)
    · rw [List.reverse_cons, posRun_append_singleton, nafSum_reverse, nafSum_nafLow,
        show NafDigit.val ⟨shift, false⟩ = 2 ^ shift from rfl]
      exact ⟨ih _ (by omega) (shift + 1), by positivity⟩
    · have hc : (2 : ℤ) ≤ (((c + 1) / 2 : ℕ) : ℤ) := by omega
      have hpow : (0 : ℤ) < 2 ^ shift := by positivity
      rw [List.reverse_cons, posRun_append_singleton, nafSum_reverse, nafSum_nafLow,
        show NafDigit.val ⟨shift, true⟩ = -(2 ^ shift) from rfl, pow_succ]
      exact ⟨ih _ (by omega) (shift + 1), by nlinarith⟩

/-- Every partial sum of the digits of `naf_digits`, from the highest digit down, is positive. -/
theorem posRun_nafDigits (c : ℕ) : PosRun 0 (nafDigits c) := posRun_nafLow c 0

theorem val_eq_of_pos {d : NafDigit} (h : 0 < d.val) : d.val = 2 ^ d.shift := by
  cases hneg : d.negative
  · simp [NafDigit.val, hneg]
  · have hval : d.val = -(2 ^ d.shift) := by simp [NafDigit.val, hneg]
    have hp : (0 : ℤ) < 2 ^ d.shift := by positivity
    exfalso
    linarith

/-! ## The widths -/

/-- `product_width` holds the largest value of a partial product, `p · (2ⁿ − 1)`. -/
theorem productWidth_spec {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    p * (2 ^ n - 1) < 2 ^ productWidth p n := by
  obtain ⟨k, hk⟩ : ∃ k, Nat.size p = k + 1 :=
    ⟨Nat.size p - 1, by have := Nat.size_pos.mpr hp; omega⟩
  have hlo : 2 ^ k ≤ p := Nat.lt_size.mp (by omega)
  have hhi : p < 2 ^ (k + 1) := by rw [← hk]; exact Nat.lt_size_self p
  have hsub : p * (2 ^ n - 1) + p = p * 2 ^ n := by
    rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right p (Nat.two_pow_pos n))]
  have hsplit : p * 2 ^ n = 2 ^ k * 2 ^ n + (p - 2 ^ k) * 2 ^ n := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hlo]
  have hne : ¬(p = 0 ∨ n = 0) := by omega
  rw [productWidth, ite_eq_right hne]
  simp only [hk, Nat.add_sub_cancel]
  rw [show n + (k + 1) - 1 = n + k by omega]
  split_ifs with hfull
  · have h1 : p * 2 ^ n < 2 ^ (k + 1) * 2 ^ n :=
      Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos n)
    rw [show n + k + 1 = (k + 1) + n by omega, pow_add]
    omega
  · rw [Nat.add_zero, pow_add, mul_comm (2 ^ n) (2 ^ k)]
    by_cases hr : p - 2 ^ k = 0
    · rw [hr, zero_mul, Nat.add_zero] at hsplit
      omega
    · have hsmall : (p - 2 ^ k) * 2 ^ n < p := by
        by_contra hge
        exact hfull ⟨hr, Or.inr (by omega)⟩
      omega

/-- An `n`-bit value times a positive partial product fits the width `product_width` gives. -/
theorem mul_lt_productWidth {v p n : ℕ} (hv : v < 2 ^ n) (hp : 0 < p) :
    v * p < 2 ^ productWidth p n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, Nat.lt_one_iff] at hv
    rw [hv, zero_mul]
    exact Nat.two_pow_pos _
  · have hle : v * p ≤ (2 ^ n - 1) * p := Nat.mul_le_mul_right p (by omega)
    have hspec := productWidth_spec hp hn
    rw [mul_comm p] at hspec
    omega

theorem length_widthsFrom (n : ℕ) : ∀ (p : ℤ) (prev : ℕ) (ds : List NafDigit),
    (widthsFrom n p prev ds).length = ds.length
  | _, _, [] => rfl
  | p, prev, d :: ds => by simp only [widthsFrom, List.length_cons, length_widthsFrom]

/-! ## The steps -/

theorem value_replicate_append (shift : ℕ) (x : List GF256) :
    value (List.replicate shift 0 ++ x) = 2 ^ shift * value x := by
  rw [value_append, value_replicate_zero, List.length_replicate, zero_add]

theorem isBit_replicate_append {x : List GF256} (hx : ∀ b ∈ x, IsBit b) (shift : ℕ) :
    ∀ b ∈ List.replicate shift 0 ++ x, IsBit b := by
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact Or.inl (List.eq_of_mem_replicate hb)
  · exact hx b hb

theorem isBit_shifted {x : List GF256} (hx : ∀ b ∈ x, IsBit b) (shift w : ℕ) :
    ∀ b ∈ shifted x shift w, IsBit b :=
  isBit_padTo (isBit_replicate_append hx shift) w

theorem value_shifted {x : List GF256} (hx : ∀ b ∈ x, IsBit b) {shift w : ℕ}
    (hlt : 2 ^ shift * value x < 2 ^ w) : value (shifted x shift w) = 2 ^ shift * value x := by
  rw [shifted, value_padTo_of_lt (w := w) (isBit_replicate_append hx shift)
    (by rwa [value_replicate_append]), value_replicate_append]

theorem pow_mul_eq_zero_or_le (w c : ℕ) : 2 ^ w * c = 0 ∨ 2 ^ w ≤ 2 ^ w * c := by
  rcases Nat.eq_zero_or_pos c with h | h
  · exact Or.inl (by rw [h, mul_zero])
  · exact Or.inr (Nat.le_mul_of_pos_right _ h)

/-- An adding step of `mul_const` on bits. When `acc` plus the shifted
operand fits `w` bits, vanishing roots make the padded result their sum. -/
theorem mulStep_add {x acc res car : List GF256} (hx : ∀ b ∈ x, IsBit b)
    (hacc : ∀ b ∈ acc, IsBit b) {s w : ℕ} (hcar : car.length = w)
    (hlt : value acc + 2 ^ s * value x < 2 ^ w)
    (hroots : ∀ y ∈ chain false none (padTo w acc) (shifted x s w) (padTo w res) car, y = 0) :
    (∀ b ∈ padTo w res, IsBit b) ∧ value (padTo w res) = value acc + 2 ^ s * value x := by
  have ha : value (padTo w acc) = value acc := value_padTo_of_lt hacc (by omega)
  have hb : value (shifted x s w) = 2 ^ s * value x := value_shifted hx (by omega)
  obtain ⟨hr, -, heq⟩ := chain_add (cin := none) trivial
    ⟨by rw [shifted, length_padTo, length_padTo], by rw [length_padTo, length_padTo],
      by rw [hcar, length_padTo]⟩ (isBit_padTo hacc w) (isBit_shifted hx s w) hroots
  rw [ha, hb, length_padTo] at heq
  have h0 : inVal (none : Option GF256) = 0 := rfl
  have hL := pow_mul_eq_zero_or_le w (inVal (lastCarry none car))
  exact ⟨hr, by omega⟩

/-- A subtracting step of `mul_const` on bits. When the shifted operand is
at most `acc`, vanishing roots make the padded result their difference. -/
theorem mulStep_sub {x acc res car : List GF256} (hx : ∀ b ∈ x, IsBit b)
    (hacc : ∀ b ∈ acc, IsBit b) {s w : ℕ} (hcar : car.length = w) (hlt : value acc < 2 ^ w)
    (hxw : 2 ^ s * value x < 2 ^ w) (hle : 2 ^ s * value x ≤ value acc)
    (hroots : ∀ y ∈ chain true none (padTo w acc) (shifted x s w) (padTo w res) car, y = 0) :
    (∀ b ∈ padTo w res, IsBit b) ∧ value (padTo w res) + 2 ^ s * value x = value acc := by
  have ha : value (padTo w acc) = value acc := value_padTo_of_lt hacc hlt
  have hb : value (shifted x s w) = 2 ^ s * value x := value_shifted hx hxw
  obtain ⟨hr, -, heq⟩ := chain_sub (win := none) trivial
    ⟨by rw [shifted, length_padTo, length_padTo], by rw [length_padTo, length_padTo],
      by rw [hcar, length_padTo]⟩ (isBit_padTo hacc w) (isBit_shifted hx s w) hroots
  have hrw : value (padTo w res) < 2 ^ w := by
    have := value_lt hr
    rwa [length_padTo] at this
  rw [ha, hb, length_padTo] at heq
  have h0 : inVal (none : Option GF256) = 0 := rfl
  have hL := pow_mul_eq_zero_or_le w (inVal (lastCarry none car))
  exact ⟨hr, by omega⟩

/-- From partial product `p` in `acc`, while every partial sum stays positive, vanishing roots on
bits make the last result bits of `mul_const`'s steps hold `x · (p + nafSum ds)`. -/
theorem mulConstSteps_eq {x : List GF256} (hx : ∀ b ∈ x, IsBit b) :
    ∀ {ds : List NafDigit} {acc : List GF256} {p : ℤ} {prev : ℕ} {ress cars : List (List GF256)},
      (∀ b ∈ acc, IsBit b) → (value acc : ℤ) = value x * p → PosRun p ds →
      (value x : ℤ) * p < 2 ^ prev → ress.length = ds.length →
      cars.map List.length = (widthsFrom x.length p prev ds).map Prod.snd →
      (∀ y ∈ mulConstSteps x acc ds ((widthsFrom x.length p prev ds).map Prod.snd) ress cars,
        y = 0) →
      ∀ res ∈ ress.getLast?, (∀ b ∈ res, IsBit b) ∧ (value res : ℤ) = value x * (p + nafSum ds)
  | [], _, _, _, ress, _, _, _, _, _, hress, _, _ => by
    intro res hres
    rw [List.length_nil, List.length_eq_zero_iff] at hress
    subst hress
    simp at hres
  | d :: ds, acc, p, prev, ress, cars, hacc, hval, hrun, hprev, hress, hcars, hroots => by
    obtain ⟨hpos, hrun⟩ := hrun
    obtain _ | ⟨res, ress⟩ := ress
    · simp at hress
    obtain _ | ⟨car, cars⟩ := cars
    · simp [widthsFrom] at hcars
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hress
    simp only [widthsFrom, List.map_cons, List.cons.injEq] at hcars
    obtain ⟨hcar, hcars⟩ := hcars
    simp only [widthsFrom, List.map_cons, mulConstSteps, List.mem_append, or_imp,
      forall_and] at hroots
    obtain ⟨⟨hchain, hdrop⟩, hrest⟩ := hroots
    generalize hcw : (if d.negative = true then max prev (d.shift + x.length)
      else productWidth (p + d.val).natAbs x.length) = cw at hcar hchain hdrop hrest
    have hVn : value x < 2 ^ x.length := value_lt hx
    have hV : (0 : ℤ) ≤ value x := Nat.cast_nonneg _
    have hwidth : (value x : ℤ) * (p + d.val) < 2 ^ productWidth (p + d.val).natAbs x.length := by
      have h : ((value x * (p + d.val).natAbs : ℕ) : ℤ) <
          ((2 ^ productWidth (p + d.val).natAbs x.length : ℕ) : ℤ) := by
        exact_mod_cast mul_lt_productWidth hVn (Int.natAbs_pos.mpr hpos.ne')
      push_cast [Int.natAbs_of_nonneg hpos.le, abs_of_pos hpos] at h
      exact h
    have hstep : (∀ b ∈ padTo cw res, IsBit b) ∧
        (value (padTo cw res) : ℤ) = value x * (p + d.val) := by
      cases hneg : d.negative
      · have hdv : d.val = 2 ^ d.shift := by simp [NafDigit.val, hneg]
        rw [hneg, ite_eq_right Bool.false_ne_true] at hcw
        rw [hneg] at hchain
        subst hcw
        have hlt : value acc + 2 ^ d.shift * value x <
            2 ^ productWidth (p + d.val).natAbs x.length := by
          have h : ((value acc + 2 ^ d.shift * value x : ℕ) : ℤ) <
              2 ^ productWidth (p + d.val).natAbs x.length := by
            push_cast
            rw [hval]
            calc (value x : ℤ) * p + 2 ^ d.shift * value x = value x * (p + d.val) := by
                  rw [hdv]; ring
              _ < _ := hwidth
          exact_mod_cast h
        obtain ⟨hr, hrv⟩ := mulStep_add hx hacc hcar hlt hchain
        have h := congrArg (Nat.cast : ℕ → ℤ) hrv
        push_cast at h
        exact ⟨hr, by linear_combination h + hval - (value x : ℤ) * hdv⟩
      · have hdv : d.val = -(2 ^ d.shift) := by simp [NafDigit.val, hneg]
        rw [hneg, ite_eq_left rfl] at hcw
        rw [hneg] at hchain
        subst hcw
        have hp : (2 : ℤ) ^ d.shift < p := by
          rw [hdv] at hpos
          linarith
        have hacc' : value acc < 2 ^ prev := by
          have h : ((value acc : ℕ) : ℤ) < 2 ^ prev := by
            rw [hval]
            exact hprev
          exact_mod_cast h
        have hlt : value acc < 2 ^ max prev (d.shift + x.length) :=
          lt_of_lt_of_le hacc' (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
        have hxw : 2 ^ d.shift * value x < 2 ^ max prev (d.shift + x.length) :=
          calc 2 ^ d.shift * value x < 2 ^ d.shift * 2 ^ x.length :=
                Nat.mul_lt_mul_of_pos_left hVn (Nat.two_pow_pos _)
            _ = 2 ^ (d.shift + x.length) := (pow_add 2 d.shift x.length).symm
            _ ≤ 2 ^ max prev (d.shift + x.length) :=
                Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
        have hle : 2 ^ d.shift * value x ≤ value acc := by
          have h : (2 : ℤ) ^ d.shift * value x ≤ value acc := by
            rw [hval, mul_comm ((2 : ℤ) ^ d.shift)]
            exact mul_le_mul_of_nonneg_left hp.le hV
          exact_mod_cast h
        obtain ⟨hr, hrv⟩ := mulStep_sub hx hacc hcar hlt hxw hle hchain
        have h := congrArg (Nat.cast : ℕ → ℤ) hrv
        push_cast at h
        exact ⟨hr, by linear_combination h + hval - (value x : ℤ) * hdv⟩
    have hresval : value res = value (padTo cw res) := (value_padTo_of_drop hdrop).symm
    have hresbits : ∀ b ∈ res, IsBit b := isBit_of_padTo hstep.1 hdrop
    have ih := mulConstSteps_eq hx hstep.1 hstep.2 hrun hwidth hress hcars hrest
    intro fin hfin
    obtain _ | ⟨r2, ress⟩ := ress
    · obtain rfl : ds = [] := List.eq_nil_of_length_eq_zero hress.symm
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hfin
      subst hfin
      refine ⟨hresbits, ?_⟩
      rw [hresval, hstep.2, nafSum_cons, show nafSum [] = 0 from rfl, add_zero]
    · rw [List.getLast?_cons_cons] at hfin
      rw [nafSum_cons, ← add_assoc]
      exact ih fin hfin

theorem eq_of_zipWith_add : ∀ {ys zs : List GF256}, ys.length = zs.length →
    (∀ y ∈ List.zipWith (· + ·) ys zs, y = 0) → ys = zs
  | [], [], _, _ => rfl
  | y :: ys, z :: zs, hlen, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    rw [eq_of_add_eq_zero h.1, eq_of_zipWith_add (by simpa using hlen) h.2]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- On operand bits, vanishing roots of `mul_const` make every result cell a bit
and the result the operand times the constant, at the widths its layout gives. -/
theorem mulConst_eq {x result : List GF256} {scratchResults scratchCarries : List (List GF256)}
    {constant : ℕ} (hx : ∀ b ∈ x, IsBit b)
    (hshape : MulConstShape x result scratchResults scratchCarries constant)
    (hroots : ∀ y ∈ mulConst x result scratchResults scratchCarries constant, y = 0) :
    (∀ b ∈ result, IsBit b) ∧ value result = value x * constant := by
  obtain ⟨hlen, hres, hcar⟩ := hshape
  have hsum := nafSum_nafDigits constant
  have hrun := posRun_nafDigits constant
  have hVn : value x < 2 ^ x.length := value_lt hx
  rcases hd : nafDigits constant with _ | ⟨d, _ | ⟨e, ds⟩⟩
  · simp only [mulConst, hd] at hroots
    rw [hd] at hsum
    have hc : constant = 0 := by
      have h : (constant : ℤ) = 0 := by
        rw [← hsum]
        rfl
      exact_mod_cast h
    refine ⟨fun b hb => Or.inl (hroots b hb), ?_⟩
    rw [value_eq_zero_of_forall hroots, hc, mul_zero]
  · simp only [mulConst, hd] at hroots
    simp only [mulConstLayout, hd, widthsFrom, List.map_nil, List.getLast?_nil,
      Option.getD_none] at hlen
    rw [hd] at hsum hrun
    have hdv := val_eq_of_pos (by simpa using hrun.1)
    have hresult : result = shifted x d.shift result.length :=
      eq_of_zipWith_add (by rw [shifted, length_padTo]) hroots
    rw [hlen] at hresult
    have hxs : 2 ^ d.shift * value x < 2 ^ (d.shift + x.length) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_left hVn (Nat.two_pow_pos _)
    have hc : constant = 2 ^ d.shift := by
      have h : (constant : ℤ) = 2 ^ d.shift := by
        rw [← hsum, nafSum_cons, hdv, show nafSum [] = 0 from rfl, add_zero]
      exact_mod_cast h
    rw [hresult, hc, mul_comm]
    exact ⟨isBit_shifted hx _ _, value_shifted hx hxs⟩
  · simp only [mulConst, mulConstLayout, hd] at hroots
    simp only [mulConstLayout, hd] at hres hcar
    rw [hd] at hsum hrun
    obtain ⟨hpos, hrun⟩ := hrun
    have hdv := val_eq_of_pos (by simpa using hpos)
    rw [zero_add, hdv] at hrun
    have hxs : 2 ^ d.shift * value x < 2 ^ (d.shift + x.length) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_left hVn (Nat.two_pow_pos _)
    have hval : (value (shifted x d.shift (d.shift + x.length)) : ℤ) = value x * 2 ^ d.shift := by
      rw [value_shifted hx hxs]
      push_cast
      ring
    have hprev : (value x : ℤ) * 2 ^ d.shift < 2 ^ (d.shift + x.length) := by
      have h := hxs
      rw [mul_comm] at h
      exact_mod_cast h
    have hress : (scratchResults ++ [result]).length = (e :: ds).length := by
      rw [List.length_append, hres, List.length_dropLast, List.length_map, length_widthsFrom]
      simp
    obtain ⟨hb, hv⟩ := mulConstSteps_eq hx (isBit_shifted hx _ _) hval hrun hprev hress hcar
      hroots result (by simp)
    refine ⟨hb, ?_⟩
    rw [nafSum_cons, hdv] at hsum
    rw [hsum] at hv
    exact_mod_cast hv

end HekateGadgets.IntArith
