-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import HekateGadgets.IntArith.MulConst
public import HekateGadgets.IntArith.Range

/-!
# Modular addition and reduction

The PQC tables compute modulo primes with the `int_arith` atoms `mod_add` and `mod_reduction`,
and any wrong result their roots admitted would pass through accepted proofs. On bit cells,
vanishing roots force `r = (a + b) mod m` (`modAdd_eq`) and `product = quotient · m + remainder`
with `remainder < m` (`modReduction_eq`). Each theorem holds at every shape its atom's
constructor accepts, `ModAddShape` and `ModReductionShape`.
-/

@[expose] public section

namespace HekateGadgets.IntArith

open Hekate Coords

section Transcription

variable {R : Type*} [Add R] [Mul R] [Zero R] [One R]

/-- Sum bit of one addition position as an expression,
`a + b` plus the carry in when there is one. -/
def sumBit (a b : R) : Option R → R
  | some c => a + b + c
  | none => a + b

/-- Sum bits of an addition as expressions, each
position's carry cell the next position's carry in. -/
def sumBits : Option R → List R → List R → List R → List R
  | cin, a :: as, b :: bs, c :: cs => sumBit a b cin :: sumBits (some c) as bs cs
  | _, _, _, _ => []

/-- Carry roots of an addition whose sum bits stay
expressions, each carry out tied to its carry cell. -/
def carryRoots : Option R → List R → List R → List R → List R
  | cin, a :: as, b :: bs, c :: cs => (c + carryOut a b cin) :: carryRoots (some c) as bs cs
  | _, _, _, _ => []

/-- `flag` at each position below `n` where the limbs
hold a one bit, and the zero constant elsewhere. -/
def flagBits (flag : R) (limbs : List ℕ) (n : ℕ) : List R :=
  (List.range n).map fun k => if limbBit limbs k then flag else 0

/-- `hekate_gadgets::atoms::int_arith::mod_add`, the roots that make `r` the sum of
`a` and `b` less `flag` times the modulus in `limbs`, and `r` below that modulus. -/
def modAdd (a b r carry borrow : List R) (flag : R) (rangeBorrow : List R)
    (limbs : List ℕ) : List R :=
  carryRoots none a b carry ++
    chain true none (sumBits none a b carry) (flagBits flag limbs a.length) r borrow ++
    [carry.getLastD 0 + borrow.getLastD 0] ++ rangeCheck r rangeBorrow limbs

/-- `hekate_gadgets::atoms::int_arith::mod_reduction`, the roots that make `product`
the quotient times `modulus`, held in `qm`, plus a remainder below `modulus`. -/
def modReduction (product quotient remainder qm : List R)
    (mulResults mulCarries : List (List R)) (carries rangeBorrow : List R) (modulus : ℕ) :
    List R :=
  mulConst quotient qm mulResults mulCarries modulus ++
    chain false none (padTo carries.length qm) (padTo carries.length remainder)
      (padTo carries.length product) carries ++
    [carries.getLastD 0] ++ rangeCheck remainder rangeBorrow [modulus]

end Transcription

/-- `hekate_gadgets::atoms::int_arith::ModAddLayout::new`, the check that the
modulus in `u32` limbs is nonzero and has no bit set at position `n` or above. -/
structure ModAddLayoutShape (n : ℕ) (limbs : List ℕ) : Prop where
  modulus32 : ∀ l ∈ limbs, l < 2 ^ 32
  narrow : (List.range' n (32 * limbs.length - n)).any (limbBit limbs) = false
  nonzero : ∃ l ∈ limbs, l ≠ 0

/-- `hekate_gadgets::atoms::int_arith::ModAdd::new`, the check that operands, result,
carries and borrows have the width of the layout, and the range borrows one cell fewer. -/
structure ModAddShape {R : Type*} (a b r carry borrow rangeBorrow : List R)
    (limbs : List ℕ) : Prop where
  layout : ModAddLayoutShape a.length limbs
  operand : b.length = a.length
  result : r.length = a.length
  carries : carry.length = a.length
  borrows : borrow.length = a.length
  rangeBorrows : rangeBorrow.length + 1 = a.length

/-- `hekate_gadgets::atoms::int_arith::ModReduction::new`, the check that the `u32` modulus is
nonzero, its multiple fits `MulConstShape`, and carries and range borrows fit the operands. -/
structure ModReductionShape {R : Type*} (product quotient remainder qm : List R)
    (mulResults mulCarries : List (List R)) (carries rangeBorrow : List R) (modulus : ℕ) :
    Prop where
  modulus32 : modulus < 2 ^ 32
  nonzero : modulus ≠ 0
  multiple : MulConstShape quotient qm mulResults mulCarries modulus
  productWidth : product.length ≤ carries.length
  multipleWidth : qm.length ≤ carries.length
  remainderWidth : remainder.length ≤ carries.length
  borrows : rangeBorrow.length + 1 = remainder.length

/-! ## Modular addition -/

theorem sumRoot_sumBit (a b : GF256) (cin : Option GF256) :
    sumRoot (sumBit a b cin) a b cin = 0 := by
  cases cin with
  | none =>
    rw [sumBit, sumRoot, show a + b + a + b = (a + b) + (a + b) by ring,
      CharTwo.add_self_eq_zero]
  | some c =>
    rw [sumBit, sumRoot, show a + b + c + a + b + c = (a + b + c) + (a + b + c) by ring,
      CharTwo.add_self_eq_zero]

theorem length_sumBits : ∀ (cin : Option GF256) (a b c : List GF256),
    b.length = a.length → c.length = a.length → (sumBits cin a b c).length = a.length
  | _, [], _, _, _, _ => rfl
  | _, _ :: _, [], _, hb, _ => by simp at hb
  | _, _ :: _, _ :: _, [], _, hc => by simp at hc
  | _, _ :: a, _ :: b, _ :: c, hb, hc => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hb hc
    simp only [sumBits, List.length_cons, length_sumBits _ a b c hb hc]

/-- Against sum bits left as expressions, vanishing carry
roots make every root of the full addition chain vanish. -/
theorem chain_of_carryRoots : ∀ {cin : Option GF256} {a b c : List GF256},
    (∀ y ∈ carryRoots cin a b c, y = 0) → ∀ y ∈ chain false cin a b (sumBits cin a b c) c, y = 0
  | _, [], _, _, _ => fun _ hy => absurd hy List.not_mem_nil
  | _, _ :: _, [], _, _ => fun _ hy => absurd hy List.not_mem_nil
  | _, _ :: _, _ :: _, [], _ => fun _ hy => absurd hy List.not_mem_nil
  | cin, u :: a, v :: b, w :: c, h => by
    simp only [carryRoots, List.mem_cons, forall_eq_or_imp] at h
    simp only [sumBits, chain, Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp]
    exact ⟨sumRoot_sumBit u v cin, h.1, chain_of_carryRoots h.2⟩

theorem isBit_flagBits {flag : GF256} (hf : IsBit flag) (limbs : List ℕ) (n : ℕ) :
    ∀ x ∈ flagBits flag limbs n, IsBit x := by
  intro x hx
  rw [flagBits] at hx
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
  split
  · exact hf
  · exact Or.inl rfl

theorem value_testBits (N : ℕ) : ∀ (n s : ℕ),
    value ((List.range' s n).map fun k => (constCell (N.testBit k) : GF256)) = N / 2 ^ s % 2 ^ n
  | 0, _ => by
    rw [pow_zero, Nat.mod_one]
    rfl
  | n + 1, s => by
    have hhalf : N / 2 ^ (s + 1) = N / 2 ^ s / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    have hsplit : ∀ x, x % 2 ^ (n + 1) = x % 2 + 2 * (x / 2 % 2 ^ n) := fun x => by
      rw [pow_succ', Nat.mod_mul]
    rw [List.range'_succ, List.map_cons, value, value_testBits N n (s + 1), toNat_constCell,
      Nat.testBit_eq_decide_div_mod_eq, hhalf, hsplit]
    rcases Nat.mod_two_eq_zero_or_one (N / 2 ^ s) with h | h <;> simp [h]

/-- On a bit `flag`, the flag cells below position `n`
hold `flag` times a modulus below `2ⁿ`. -/
theorem value_flagBits {flag : GF256} (hf : IsBit flag) {limbs : List ℕ}
    (hlimbs : ∀ l ∈ limbs, l < 2 ^ 32) {n : ℕ} (hm : limbsValue limbs < 2 ^ n) :
    value (flagBits flag limbs n) = toNat flag * limbsValue limbs := by
  rcases hf with rfl | rfl
  · rw [toNat_zero, zero_mul]
    refine value_eq_zero_of_forall fun x hx => ?_
    rw [flagBits] at hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    split <;> rfl
  · have hcells : flagBits (1 : GF256) limbs n =
        (List.range' 0 n).map fun k => (constCell ((limbsValue limbs).testBit k) : GF256) := by
      rw [flagBits, List.range_eq_range']
      congr 1
      funext k
      rw [← limbBit_eq hlimbs]
      rfl
    rw [hcells, value_testBits, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hm, ColumnType.toNat_one,
      one_mul]

theorem inVal_lastCarry_cons : ∀ (cin : Option GF256) (c : GF256) (cs : List GF256),
    inVal (lastCarry cin (c :: cs)) = toNat ((c :: cs).getLastD 0)
  | _, _, [] => rfl
  | _, c, c' :: cs => by
    show inVal (lastCarry (some c) (c' :: cs)) = _
    rw [inVal_lastCarry_cons (some c) c' cs]
    simp only [List.getLastD_cons]

theorem eq_mod_of_add {s r f m : ℕ} (hf : f ≤ 1) (h : s = r + f * m) (hr : r < m) :
    r = s % m := by
  rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl
  · rw [h, zero_mul, add_zero, Nat.mod_eq_of_lt hr]
  · rw [h, one_mul, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- On bits, vanishing roots of `mod_add` make every result cell a bit and the result the
operands' sum modulo any modulus `ModAddLayout::new` admits, nonzero and below `2ⁿ`. -/
theorem modAdd_eq {a b r carry borrow rangeBorrow : List GF256} {flag : GF256}
    {limbs : List ℕ} (hshape : ModAddShape a b r carry borrow rangeBorrow limbs)
    (ha : ∀ x ∈ a, IsBit x) (hbb : ∀ x ∈ b, IsBit x) (hf : IsBit flag)
    (hroots : ∀ y ∈ modAdd a b r carry borrow flag rangeBorrow limbs, y = 0) :
    (∀ x ∈ r, IsBit x) ∧ value r = (value a + value b) % limbsValue limbs := by
  obtain ⟨⟨hlimbs, hnarrow, hnonzero⟩, hb, hr, hc, hw, hrb⟩ := hshape
  have hpos := limbsValue_pos hnonzero
  have hm : limbsValue limbs < 2 ^ a.length := by
    have hwide := vacuous_eq hlimbs a.length
    rw [hnarrow] at hwide
    exact not_le.mp (of_decide_eq_false hwide.symm)
  have hn : 0 < a.length := by
    rcases Nat.eq_zero_or_pos a.length with h | h
    · rw [h, pow_zero] at hm
      omega
    · exact h
  obtain ⟨c0, cs, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < carry.length)
  obtain ⟨w0, ws, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < borrow.length)
  simp only [modAdd, List.mem_append, List.mem_singleton, or_imp, forall_and,
    forall_eq] at hroots
  obtain ⟨⟨⟨hcarry, hsub⟩, hlast⟩, hrange⟩ := hroots
  have hsums := length_sumBits none a b (c0 :: cs) hb hc
  obtain ⟨hsbits, -, hadd⟩ :=
    chain_add (cin := none) trivial ⟨hb, hsums, hc⟩ ha hbb (chain_of_carryRoots hcarry)
  obtain ⟨hrbits, -, hsubeq⟩ := chain_sub (win := none) trivial
    ⟨by rw [hsums, flagBits, List.length_map, List.length_range], by rw [hsums, hr],
      by rw [hsums, hw]⟩ hsbits (isBit_flagBits hf limbs a.length) hsub
  rw [hsums, value_flagBits hf hlimbs hm] at hsubeq
  have hcw : inVal (lastCarry none (c0 :: cs)) = inVal (lastCarry none (w0 :: ws)) := by
    rw [inVal_lastCarry_cons, inVal_lastCarry_cons, eq_of_add_eq_zero hlast]
  rw [hcw] at hadd
  have h0 : inVal (none : Option GF256) = 0 := rfl
  have hlt := rangeCheck_lt ⟨hlimbs, hnonzero, by rw [hrb, hr]⟩ hrbits hrange
  exact ⟨hrbits, eq_mod_of_add (toNat_le_one hf) (by omega) hlt⟩

/-! ## Modular reduction -/

/-- On bits, vanishing roots of `mod_reduction` make the product the quotient times the modulus
plus a remainder below the modulus, at every shape `ModReduction::new` accepts. -/
theorem modReduction_eq {product quotient remainder qm carries rangeBorrow : List GF256}
    {mulResults mulCarries : List (List GF256)} {modulus : ℕ}
    (hshape : ModReductionShape product quotient remainder qm mulResults mulCarries carries
      rangeBorrow modulus)
    (hq : ∀ x ∈ quotient, IsBit x) (hrem : ∀ x ∈ remainder, IsBit x)
    (hroots : ∀ y ∈ modReduction product quotient remainder qm mulResults mulCarries carries
      rangeBorrow modulus, y = 0) :
    (∀ x ∈ product, IsBit x) ∧ value product = value quotient * modulus + value remainder ∧
      value remainder < modulus := by
  obtain ⟨h32, hnonzero, hmultiple, hwp, hwq, hwr, hrb⟩ := hshape
  obtain ⟨c0, cs, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < carries.length)
  simp only [modReduction, List.mem_append, List.mem_singleton, or_imp, forall_and,
    forall_eq] at hroots
  obtain ⟨⟨⟨hmul, hchain⟩, hlast⟩, hrange⟩ := hroots
  obtain ⟨hqmbits, hqmval⟩ := mulConst_eq hq hmultiple hmul
  obtain ⟨hpbits, -, hadd⟩ := chain_add (cin := none) trivial
    ⟨by rw [length_padTo, length_padTo], by rw [length_padTo, length_padTo],
      by rw [length_padTo]⟩ (isBit_padTo hqmbits _) (isBit_padTo hrem _) hchain
  have hdrop : ∀ y ∈ product.drop (c0 :: cs).length, y = 0 := by
    rw [List.drop_eq_nil_of_le hwp]
    exact fun _ hy => absurd hy List.not_mem_nil
  have hqv := value_padTo_of_lt hqmbits
    (lt_of_lt_of_le (value_lt hqmbits) (Nat.pow_le_pow_right (by norm_num) hwq))
  have hrv := value_padTo_of_lt hrem
    (lt_of_lt_of_le (value_lt hrem) (Nat.pow_le_pow_right (by norm_num) hwr))
  have hpv := value_padTo_of_drop hdrop
  have hl : inVal (lastCarry none (c0 :: cs)) = 0 := by
    rw [inVal_lastCarry_cons, hlast, toNat_zero]
  rw [hl, mul_zero] at hadd
  have h0 : inVal (none : Option GF256) = 0 := rfl
  have hlt := rangeCheck_lt (limbs := [modulus])
    ⟨by simpa using h32, ⟨modulus, List.mem_singleton_self modulus, hnonzero⟩, hrb⟩ hrem hrange
  simp only [limbsValue, mul_zero, add_zero] at hlt
  exact ⟨isBit_of_padTo hpbits hdrop, by omega, hlt⟩

end HekateGadgets.IntArith
