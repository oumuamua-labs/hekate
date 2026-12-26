-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Air.Columns
public import Mathlib.Algebra.CharP.Two

/-!
# Carry and borrow chains

The atoms of `int_arith` check integer arithmetic in binary fields, where the sum of two cells is
their exclusive or and says nothing of the integers they hold. They build it from chains that
constrain one bit position at a time, and `chain_add` and `chain_sub` prove that on operand bits
vanishing roots force `a + b + c_in = r + 2ⁿ·c_out`, or `a + 2ⁿ·w_out = r + b + w_in` for
subtraction. Both multiplications and the two modular atoms apply these two theorems.
-/

@[expose] public section

namespace HekateGadgets.IntArith

open Hekate Coords

section Transcription

variable {R : Type*} [Add R] [Mul R] [One R]

/-- `hekate_gadgets::atoms::int_arith::carry_out`, the majority of `a`, `b` and the carry in. -/
def carryOut (a b : R) : Option R → R
  | some c => (a + c) * (b + c) + c
  | none => a * b

/-- `hekate_gadgets::atoms::int_arith::borrow_out`,
the borrow out of `a - b` less the borrow in. -/
def borrowOut (a b : R) : Option R → R
  | some w => (1 + a + w) * (b + w) + w
  | none => (1 + a) * b

/-- Sum root of one position of `chain`, `r + a + b` plus the carry in when present. -/
def sumRoot (r a b : R) : Option R → R
  | some x => r + a + b + x
  | none => r + a + b

/-- `hekate_gadgets::atoms::int_arith::chain`, the sum and carry roots of
every position in order, each position's carry out feeding the next. -/
def chain (subtract : Bool) : Option R → List R → List R → List R → List R → List R
  | cin, a :: as, b :: bs, r :: rs, c :: cs =>
    sumRoot r a b cin ::
    (c + if subtract then borrowOut a b cin else carryOut a b cin) ::
    chain subtract (some c) as bs rs cs
  | _, _, _, _, _ => []

/-- `hekate_gadgets::atoms::int_arith::add_carry_chain`, `chain` adding with no carry in. -/
abbrev addCarryChain : List R → List R → List R → List R → List R := chain false none

/-- `hekate_gadgets::atoms::int_arith::add_carry_chain_with_carry_in`, `chain` adding from `cin`. -/
abbrev addCarryChainWithCarryIn (cin : R) : List R → List R → List R → List R → List R :=
  chain false (some cin)

/-- `hekate_gadgets::atoms::int_arith::sub_borrow_chain`, `chain` subtracting with no borrow in. -/
abbrev subBorrowChain : List R → List R → List R → List R → List R := chain true none

end Transcription

/-- `hekate_gadgets::atoms::int_arith::Chain::new`, the check that the second
operand, the result and the carries are each as wide as the first operand. -/
structure ChainShape {R : Type*} (a b r c : List R) : Prop where
  operand : b.length = a.length
  result : r.length = a.length
  carries : c.length = a.length

/-- `x` holds 0 or 1. -/
def IsBit (x : GF256) : Prop := x = 0 ∨ x = 1

/-- Integer that little-endian cells expand, `Σ toNat x_k · 2^k`. -/
def value : List GF256 → ℕ
  | [] => 0
  | x :: xs => toNat x + 2 * value xs

/-- Integer that the carry in adds, 0 when there is none. -/
def inVal : Option GF256 → ℕ
  | some c => toNat c
  | none => 0

/-- Carry in holding 0 or 1, or no carry in. -/
def InBit : Option GF256 → Prop
  | some c => IsBit c
  | none => True

/-- Carry out of the last position, or the carry in when the chain is empty. -/
def lastCarry : Option GF256 → List GF256 → Option GF256
  | cin, [] => cin
  | _, c :: cs => lastCarry (some c) cs

theorem inVal_some (c : GF256) : inVal (some c) = toNat c := rfl

theorem eq_of_add_eq_zero {x y : GF256} (h : x + y = 0) : x = y := by
  have hy : x + y + y = y := by rw [h, zero_add]
  rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hy

theorem toNat_bit {x : GF256} (hx : IsBit x) : toNat x = 0 ∨ toNat x = 1 := by
  rcases hx with rfl | rfl
  · exact Or.inl toNat_zero
  · exact Or.inr ColumnType.toNat_one

theorem toNat_le_one {x : GF256} (hx : IsBit x) : toNat x ≤ 1 := by
  rcases toNat_bit hx with h | h <;> omega

theorem value_lt : ∀ {xs : List GF256}, (∀ x ∈ xs, IsBit x) → value xs < 2 ^ xs.length
  | [], _ => by simp [value]
  | x :: xs, h => by
    have hx := toNat_le_one (h x List.mem_cons_self)
    have ih := value_lt fun y hy => h y (List.mem_cons_of_mem x hy)
    rw [value, List.length_cons, pow_succ]
    omega

/-- On bits, the two roots of one addition position make the sum and carry
cells bits and give `a + b + c_in = r + 2·c_out` in the integers. -/
theorem add_step {a b r c : GF256} {cin : Option GF256} (ha : IsBit a) (hb : IsBit b)
    (hin : InBit cin) (hsum : sumRoot r a b cin = 0) (hcarry : c + carryOut a b cin = 0) :
    IsBit r ∧ IsBit c ∧ toNat a + toNat b + inVal cin = toNat r + 2 * toNat c := by
  have hc := eq_of_add_eq_zero hcarry
  cases cin with
  | none =>
    have hr : r = a + b := by
      have h := eq_of_add_eq_zero (show r + (a + b) = 0 by rw [← add_assoc]; exact hsum)
      exact h
    subst hr hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [IsBit, carryOut, inVal, CharTwo.add_self_eq_zero, toNat_zero, ColumnType.toNat_one]
  | some x =>
    have hr : r = a + b + x := by
      have h := eq_of_add_eq_zero (show r + (a + b + x) = 0 by
        rw [← add_assoc, ← add_assoc]; exact hsum)
      exact h
    subst hr hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hin with rfl | rfl <;>
      simp [IsBit, carryOut, inVal, CharTwo.add_self_eq_zero, toNat_zero, ColumnType.toNat_one]

/-- On bits, the two roots of one subtraction position make the difference and
borrow cells bits and give `a + 2·w_out = r + b + w_in` in the integers. -/
theorem sub_step {a b r w : GF256} {win : Option GF256} (ha : IsBit a) (hb : IsBit b)
    (hin : InBit win) (hsum : sumRoot r a b win = 0) (hborrow : w + borrowOut a b win = 0) :
    IsBit r ∧ IsBit w ∧ toNat a + 2 * toNat w = toNat r + toNat b + inVal win := by
  have hw := eq_of_add_eq_zero hborrow
  cases win with
  | none =>
    have hr : r = a + b := by
      have h := eq_of_add_eq_zero (show r + (a + b) = 0 by rw [← add_assoc]; exact hsum)
      exact h
    subst hr hw
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [IsBit, borrowOut, inVal, CharTwo.add_self_eq_zero, toNat_zero, ColumnType.toNat_one]
  | some x =>
    have hr : r = a + b + x := by
      have h := eq_of_add_eq_zero (show r + (a + b + x) = 0 by
        rw [← add_assoc, ← add_assoc]; exact hsum)
      exact h
    subst hr hw
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hin with rfl | rfl <;>
      simp [IsBit, borrowOut, inVal, CharTwo.add_self_eq_zero, toNat_zero, ColumnType.toNat_one]

/-- On operands of bits, vanishing addition roots make every result and carry
cell hold 0 or 1 and force `a + b + c_in = r + 2ⁿ·c_out` over `n` positions. -/
theorem chain_add :
    ∀ {cin : Option GF256} {a b r c : List GF256}, InBit cin → ChainShape a b r c →
      (∀ x ∈ a, IsBit x) → (∀ x ∈ b, IsBit x) → (∀ x ∈ chain false cin a b r c, x = 0) →
      (∀ x ∈ r, IsBit x) ∧ (∀ x ∈ c, IsBit x) ∧
        value a + value b + inVal cin = value r + 2 ^ a.length * inVal (lastCarry cin c)
  | cin, [], b, r, c, _, ⟨hb, hr, hc⟩, _, _, _ => by
    rw [List.length_nil, List.length_eq_zero_iff] at hb hr hc
    subst hb hr hc
    simp [value, lastCarry]
  | cin, a :: as, [], _, _, _, ⟨hb, _, _⟩, _, _, _ => by simp at hb
  | cin, a :: as, _, [], _, _, ⟨_, hr, _⟩, _, _, _ => by simp at hr
  | cin, a :: as, _, _, [], _, ⟨_, _, hc⟩, _, _, _ => by simp at hc
  | cin, a :: as, b :: bs, r :: rs, c :: cs, hin, ⟨hb, hr, hc⟩, ha, hbits, hroots => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hb hr hc
    simp only [chain, Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp] at hroots
    obtain ⟨hsum, hcarry, hroots'⟩ := hroots
    obtain ⟨hrb, hcb, hstep⟩ :=
      add_step (ha a List.mem_cons_self) (hbits b List.mem_cons_self) hin hsum hcarry
    obtain ⟨hrs, hcs, hrest⟩ := chain_add (cin := some c) hcb ⟨hb, hr, hc⟩
      (fun x hx => ha x (List.mem_cons_of_mem a hx))
      (fun x hx => hbits x (List.mem_cons_of_mem b hx)) hroots'
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hrb
      · exact hrs x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hcb
      · exact hcs x hx
    · simp only [value, lastCarry, List.length_cons, inVal_some] at hrest ⊢
      rw [pow_succ', mul_assoc]
      generalize 2 ^ as.length * inVal (lastCarry (some c) cs) = carries at hrest ⊢
      omega

/-- On operands of bits, vanishing subtraction roots make every difference and borrow
cell hold 0 or 1 and force `a + 2ⁿ·w_out = r + b + w_in` over `n` positions. -/
theorem chain_sub :
    ∀ {win : Option GF256} {a b r w : List GF256}, InBit win → ChainShape a b r w →
      (∀ x ∈ a, IsBit x) → (∀ x ∈ b, IsBit x) → (∀ x ∈ chain true win a b r w, x = 0) →
      (∀ x ∈ r, IsBit x) ∧ (∀ x ∈ w, IsBit x) ∧
        value a + 2 ^ a.length * inVal (lastCarry win w) = value r + value b + inVal win
  | win, [], b, r, w, _, ⟨hb, hr, hw⟩, _, _, _ => by
    rw [List.length_nil, List.length_eq_zero_iff] at hb hr hw
    subst hb hr hw
    simp [value, lastCarry]
  | win, a :: as, [], _, _, _, ⟨hb, _, _⟩, _, _, _ => by simp at hb
  | win, a :: as, _, [], _, _, ⟨_, hr, _⟩, _, _, _ => by simp at hr
  | win, a :: as, _, _, [], _, ⟨_, _, hw⟩, _, _, _ => by simp at hw
  | win, a :: as, b :: bs, r :: rs, w :: ws, hin, ⟨hb, hr, hw⟩, ha, hbits, hroots => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hb hr hw
    simp only [chain, ↓reduceIte, List.mem_cons, forall_eq_or_imp] at hroots
    obtain ⟨hsum, hborrow, hroots'⟩ := hroots
    obtain ⟨hrb, hwb, hstep⟩ :=
      sub_step (ha a List.mem_cons_self) (hbits b List.mem_cons_self) hin hsum hborrow
    obtain ⟨hrs, hws, hrest⟩ := chain_sub (win := some w) hwb ⟨hb, hr, hw⟩
      (fun x hx => ha x (List.mem_cons_of_mem a hx))
      (fun x hx => hbits x (List.mem_cons_of_mem b hx)) hroots'
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hrb
      · exact hrs x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hwb
      · exact hws x hx
    · simp only [value, lastCarry, List.length_cons, inVal_some] at hrest ⊢
      rw [pow_succ', mul_assoc]
      generalize 2 ^ as.length * inVal (lastCarry (some w) ws) = borrows at hrest ⊢
      omega

section Pad

variable {R : Type*} [Zero R]

/-- `xs` cut or padded with zeros to `w` cells, as the atoms
read `bits.get(k)` and the zero constant past the end. -/
def padTo (w : ℕ) (xs : List R) : List R := (List.range w).map fun k => xs.getD k 0

theorem length_padTo (w : ℕ) (xs : List R) : (padTo w xs).length = w := by simp [padTo]

theorem padTo_zero (xs : List R) : padTo 0 xs = [] := rfl

theorem padTo_succ_cons (w : ℕ) (x : R) (xs : List R) :
    padTo (w + 1) (x :: xs) = x :: padTo w xs := by
  simp only [padTo, List.range_succ_eq_map, List.map_cons, List.map_map, List.getD_cons_zero]
  congr 1

theorem padTo_succ_nil (w : ℕ) : padTo (w + 1) ([] : List R) = 0 :: padTo w [] := by
  simp only [padTo, List.range_succ_eq_map, List.map_cons, List.map_map, List.getD_nil]
  congr 1

theorem padTo_eq_take_append : ∀ (w : ℕ) (xs : List R),
    padTo w xs = xs.take w ++ List.replicate (w - xs.length) 0
  | 0, xs => by
    simp only [padTo_zero, List.take_zero, Nat.zero_sub, List.replicate_zero, List.nil_append]
  | w + 1, [] => by
    simp only [padTo_succ_nil, padTo_eq_take_append w [], List.take_nil, List.nil_append,
      List.length_nil, Nat.sub_zero, List.replicate_succ]
  | w + 1, x :: xs => by
    simp only [padTo_succ_cons, padTo_eq_take_append w xs, List.take_succ_cons, List.length_cons,
      Nat.add_sub_add_right, List.cons_append]

end Pad

theorem value_append :
    ∀ (xs ys : List GF256), value (xs ++ ys) = value xs + 2 ^ xs.length * value ys
  | [], ys => by simp [value]
  | x :: xs, ys => by
    rw [List.cons_append, value, value, value_append xs ys, List.length_cons, pow_succ]
    ring

theorem value_replicate_zero : ∀ n, value (List.replicate n (0 : GF256)) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, value, value_replicate_zero n, toNat_zero]

theorem value_eq_zero_of_forall : ∀ {ys : List GF256}, (∀ y ∈ ys, y = 0) → value ys = 0
  | [], _ => rfl
  | y :: ys, h => by
    simp only [value, h y List.mem_cons_self, toNat_zero,
      value_eq_zero_of_forall fun z hz => h z (List.mem_cons_of_mem y hz)]

theorem isBit_padTo {xs : List GF256} (h : ∀ x ∈ xs, IsBit x) (w : ℕ) :
    ∀ x ∈ padTo w xs, IsBit x := by
  intro x hx
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
  rw [List.getD_eq_getElem?_getD]
  cases hk : xs[k]? with
  | none => exact Or.inl rfl
  | some y => exact h y (List.mem_of_getElem? hk)

/-- On bits, the cut or padded list holds the value modulo `2^w`. -/
theorem value_padTo : ∀ {xs : List GF256}, (∀ x ∈ xs, IsBit x) →
    ∀ w, value (padTo w xs) = value xs % 2 ^ w
  | _, _, 0 => by rw [padTo_zero, value, pow_zero, Nat.mod_one]
  | [], _, w + 1 => by
    rw [padTo_succ_nil]
    simp only [value]
    rw [value_padTo (xs := []) (by simp) w]
    simp [value, toNat_zero]
  | x :: xs, h, w + 1 => by
    have hx := toNat_le_one (h x List.mem_cons_self)
    rw [padTo_succ_cons]
    simp only [value]
    rw [value_padTo (fun y hy => h y (List.mem_cons_of_mem x hy)) w]
    have hmod := Nat.mod_lt (value xs) (Nat.two_pow_pos w)
    have hlt : toNat x + 2 * (value xs % 2 ^ w) < 2 ^ w * 2 := by
      generalize value xs % 2 ^ w = r at hmod ⊢
      generalize 2 ^ w = P at hmod ⊢
      omega
    have key : (toNat x + 2 * value xs) % (2 ^ w * 2) = toNat x + 2 * (value xs % 2 ^ w) := by
      conv_lhs => rw [← Nat.div_add_mod (value xs) (2 ^ w)]
      rw [show toNat x + 2 * (2 ^ w * (value xs / 2 ^ w) + value xs % 2 ^ w) =
        toNat x + 2 * (value xs % 2 ^ w) + 2 ^ w * 2 * (value xs / 2 ^ w) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [pow_succ, key]

/-- On bits whose value is below `2^w`, the cut or padded list holds the same value. -/
theorem value_padTo_of_lt {xs : List GF256} (h : ∀ x ∈ xs, IsBit x) {w : ℕ}
    (hlt : value xs < 2 ^ w) : value (padTo w xs) = value xs := by
  rw [value_padTo h, Nat.mod_eq_of_lt hlt]

/-- When every cell past `w` is zero, the cut or padded list holds the same value. -/
theorem value_padTo_of_drop {xs : List GF256} {w : ℕ} (h : ∀ y ∈ xs.drop w, y = 0) :
    value (padTo w xs) = value xs := by
  conv_rhs => rw [← List.take_append_drop w xs]
  rw [padTo_eq_take_append, value_append, value_append, value_replicate_zero,
    value_eq_zero_of_forall h]

theorem isBit_of_padTo {xs : List GF256} {w : ℕ} (hpad : ∀ y ∈ padTo w xs, IsBit y)
    (h : ∀ y ∈ xs.drop w, y = 0) : ∀ y ∈ xs, IsBit y := by
  intro y hy
  rw [← List.take_append_drop w xs, List.mem_append] at hy
  rcases hy with hy | hy
  · exact hpad y (by rw [padTo_eq_take_append]; exact List.mem_append_left _ hy)
  · exact Or.inl (h y hy)

end HekateGadgets.IntArith
