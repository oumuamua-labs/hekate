-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Air.Columns
public import Mathlib.Algebra.CharP.Two

/-!
# Carry and borrow chains

The atoms of `int_arith` check integer arithmetic in a binary field, where the sum of two
cells is their exclusive or and says nothing of the integers they hold. An atom reads each
integer from the cells of its binary expansion and constrains it one bit position at a time,
and a verifier that accepts a trace learns only that these constraints vanish. The atoms are
sound only if vanishing constraints force the intended equation between the integers, and
this file proves that they do for the chains of positions the atoms are assembled from.

`chain` transcribes the code's `chain`. At each position one root sets the result bit to the
exclusive or of the operand bits and the carry in, and another sets the carry out to their
majority, or to the borrow out for a subtraction. On bits the two roots of a position make its
result and carry cells bits and give `a + b + c_in = r + 2·c_out` in the integers (`add_step`), or
`a + 2·w_out = r + b + w_in` for a subtraction (`sub_step`), and induction joins the positions.

The result is `chain_add` for an addition and `chain_sub` for a subtraction. When the operand
cells are bits and every root vanishes, every result and carry cell is a bit as well, and
`a + b + c_in = r + 2ⁿ·c_out` over `n` positions, or `a + 2ⁿ·w_out = r + b + w_in` for a
subtraction. The range check, both multiplications and the two modular atoms of `int_arith`
are assembled from such chains, and their proofs in this package apply these two theorems.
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

end Transcription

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

theorem inVal_le_one {cin : Option GF256} (h : InBit cin) : inVal cin ≤ 1 := by
  cases cin with
  | none => exact Nat.zero_le 1
  | some c => exact toNat_le_one h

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
    ∀ {cin : Option GF256} {a b r c : List GF256}, InBit cin →
      b.length = a.length → r.length = a.length → c.length = a.length →
      (∀ x ∈ a, IsBit x) → (∀ x ∈ b, IsBit x) → (∀ x ∈ chain false cin a b r c, x = 0) →
      (∀ x ∈ r, IsBit x) ∧ (∀ x ∈ c, IsBit x) ∧
        value a + value b + inVal cin = value r + 2 ^ a.length * inVal (lastCarry cin c)
  | cin, [], b, r, c, _, hb, hr, hc, _, _, _ => by
    rw [List.length_nil, List.length_eq_zero_iff] at hb hr hc
    subst hb hr hc
    simp [value, lastCarry]
  | cin, a :: as, [], _, _, _, hb, _, _, _, _, _ => by simp at hb
  | cin, a :: as, _, [], _, _, _, hr, _, _, _, _ => by simp at hr
  | cin, a :: as, _, _, [], _, _, _, hc, _, _, _ => by simp at hc
  | cin, a :: as, b :: bs, r :: rs, c :: cs, hin, hb, hr, hc, ha, hbits, hroots => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hb hr hc
    simp only [chain, Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp] at hroots
    obtain ⟨hsum, hcarry, hroots'⟩ := hroots
    obtain ⟨hrb, hcb, hstep⟩ :=
      add_step (ha a List.mem_cons_self) (hbits b List.mem_cons_self) hin hsum hcarry
    obtain ⟨hrs, hcs, hrest⟩ := chain_add (cin := some c) hcb hb hr hc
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
    ∀ {win : Option GF256} {a b r w : List GF256}, InBit win →
      b.length = a.length → r.length = a.length → w.length = a.length →
      (∀ x ∈ a, IsBit x) → (∀ x ∈ b, IsBit x) → (∀ x ∈ chain true win a b r w, x = 0) →
      (∀ x ∈ r, IsBit x) ∧ (∀ x ∈ w, IsBit x) ∧
        value a + 2 ^ a.length * inVal (lastCarry win w) = value r + value b + inVal win
  | win, [], b, r, w, _, hb, hr, hw, _, _, _ => by
    rw [List.length_nil, List.length_eq_zero_iff] at hb hr hw
    subst hb hr hw
    simp [value, lastCarry]
  | win, a :: as, [], _, _, _, hb, _, _, _, _, _ => by simp at hb
  | win, a :: as, _, [], _, _, _, hr, _, _, _, _ => by simp at hr
  | win, a :: as, _, _, [], _, _, _, hw, _, _, _ => by simp at hw
  | win, a :: as, b :: bs, r :: rs, w :: ws, hin, hb, hr, hw, ha, hbits, hroots => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hb hr hw
    simp only [chain, ↓reduceIte, List.mem_cons, forall_eq_or_imp] at hroots
    obtain ⟨hsum, hborrow, hroots'⟩ := hroots
    obtain ⟨hrb, hwb, hstep⟩ :=
      sub_step (ha a List.mem_cons_self) (hbits b List.mem_cons_self) hin hsum hborrow
    obtain ⟨hrs, hws, hrest⟩ := chain_sub (win := some w) hwb hb hr hw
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

end HekateGadgets.IntArith
