-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import HekateGadgets.IntArith.MulConst

/-!
# Schoolbook multiplication

The PQC tables multiply values held in bit cells with `schoolbook_mul` and reduce the product,
and any wrong product its roots admitted would be reduced in accepted proofs. On bit cells of
the shape `SchoolbookMul::new` accepts (`SchoolbookMulShape`), vanishing roots make the product
cells the binary expansion of `a · b` (`schoolbookMul_eq`).
-/

@[expose] public section

namespace HekateGadgets.IntArith

open Hekate Coords

/-- `hekate_gadgets::atoms::int_arith::SchoolbookMulLayout`. -/
structure SchoolbookMulLayout where
  pp0Width : ℕ
  sumWidths : List ℕ
  carryWidths : List ℕ
  productWidth : ℕ

/-- `hekate_gadgets::atoms::int_arith::stage_widths`, the chain width `n + j + 1`
of each stage `j` from 1 to `m - 1`, for operands of `n` and `m` bits. -/
def stageWidths (n m : ℕ) : List ℕ := (List.range' 1 (m - 1)).map (n + · + 1)

/-- `hekate_gadgets::atoms::int_arith::SchoolbookMulLayout::new`,
the layout it gives nonzero operand widths `n` and `m`. -/
def schoolbookMulLayout (n m : ℕ) : SchoolbookMulLayout :=
  let carryWidths := stageWidths n m
  ⟨n, carryWidths.dropLast, carryWidths, n + m⟩

section Transcription

variable {R : Type*} [Add R] [Mul R] [Zero R] [One R]

/-- The stages of `schoolbook_mul` from stage `j` on. Each adds
`b_j · a` shifted up by `j` to `acc` in a chain into its result. -/
def schoolbookStages (a : List R) :
    ℕ → List R → List R → List (List R) → List (List R) → List R
  | j, acc, bj :: bs, res :: ress, car :: cars =>
    chain false none (padTo (a.length + j + 1) acc) (shifted (a.map (bj * ·)) j (a.length + j + 1))
      res car ++ schoolbookStages a (j + 1) res bs ress cars
  | _, _, _, _, _ => []

/-- `hekate_gadgets::atoms::int_arith::schoolbook_mul`, the roots that make `product`
the product of `a` and `b` through `pp0 = b₀ · a` and the stages' sums and carries. -/
def schoolbookMul (a b product pp0 : List R) (sums carries : List (List R)) : List R :=
  List.zipWith (fun p x => p + b.headD 0 * x) pp0 a ++
    match b with
    | [_] => List.zipWith (· + ·) product (padTo product.length pp0)
    | _ :: b1 :: bs => schoolbookStages a 1 pp0 (b1 :: bs) (sums ++ [product]) carries
    | [] => []

end Transcription

/-- `hekate_gadgets::atoms::int_arith::SchoolbookMul::new`, the check that neither operand is
empty and that `pp0`, sums, carries and product have the widths of `schoolbookMulLayout`. -/
structure SchoolbookMulShape {R : Type*} (a b product pp0 : List R)
    (sums carries : List (List R)) : Prop where
  operands : 0 < a.length ∧ 0 < b.length
  pp0Width : pp0.length = a.length
  carryWidths : carries.map List.length = stageWidths a.length b.length
  sumWidths : sums.map List.length = (stageWidths a.length b.length).take (b.length - 2)
  productWidth : product.length = a.length + b.length

/-! ## The layout -/

theorem stageWidths_eq (n m : ℕ) :
    stageWidths n (m + 2) = (List.range' 1 (m + 1)).map (n + · + 1) := by
  rw [stageWidths, show m + 2 - 1 = m + 1 by omega]

theorem take_stageWidths_append (n m : ℕ) :
    (stageWidths n (m + 2)).take m ++ [n + (m + 2)] = stageWidths n (m + 2) := by
  rw [stageWidths_eq, List.range'_concat, List.map_append, List.map_singleton,
    List.take_left' (by rw [List.length_map, List.length_range'])]
  congr 2
  omega

theorem schoolbookMulShape_of_layout {R : Type*} {a b product pp0 : List R}
    {sums carries : List (List R)} (ha : 0 < a.length) (hb : 0 < b.length)
    (hpp0 : pp0.length = (schoolbookMulLayout a.length b.length).pp0Width)
    (hsums : sums.map List.length = (schoolbookMulLayout a.length b.length).sumWidths)
    (hcar : carries.map List.length = (schoolbookMulLayout a.length b.length).carryWidths)
    (hprod : product.length = (schoolbookMulLayout a.length b.length).productWidth) :
    SchoolbookMulShape a b product pp0 sums carries := by
  refine ⟨⟨ha, hb⟩, hpp0, hcar, ?_, hprod⟩
  rw [hsums]
  simp only [schoolbookMulLayout]
  rw [List.dropLast_eq_take, stageWidths, List.length_map, List.length_range']
  rfl

/-! ## The stages -/

theorem map_mul_bit {a : List GF256} (ha : ∀ x ∈ a, IsBit x) {c : GF256} (hc : IsBit c) :
    (∀ x ∈ a.map (c * ·), IsBit x) ∧ value (a.map (c * ·)) = toNat c * value a := by
  rcases hc with rfl | rfl
  · have hz : ∀ x ∈ a.map ((0 : GF256) * ·), x = 0 := fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact zero_mul y
    exact ⟨fun x hx => Or.inl (hz x hx), by rw [value_eq_zero_of_forall hz, toNat_zero, zero_mul]⟩
  · have hmap : a.map ((1 : GF256) * ·) = a := by
      simp only [one_mul, List.map_id']
    rw [hmap, ColumnType.toNat_one, one_mul]
    exact ⟨ha, rfl⟩

theorem eq_map_of_zipWith {c : GF256} : ∀ {ps xs : List GF256}, ps.length = xs.length →
    (∀ y ∈ List.zipWith (fun p x => p + c * x) ps xs, y = 0) → ps = xs.map (c * ·)
  | [], [], _, _ => rfl
  | _ :: _, x :: xs, hlen, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    rw [eq_of_add_eq_zero h.1, eq_map_of_zipWith (by simpa using hlen) h.2, List.map_cons]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- The stages of `schoolbook_mul` from stage `j`, with `acc` holding `a · B` for
`B < 2^j`. On bits, vanishing roots make the last result `a · (B + 2^j · bs)`. -/
theorem schoolbookStages_eq {a : List GF256} (ha : ∀ x ∈ a, IsBit x) :
    ∀ {bs : List GF256} {j B : ℕ} {acc : List GF256} {ress cars : List (List GF256)},
      (∀ x ∈ bs, IsBit x) → (∀ x ∈ acc, IsBit x) → value acc = value a * B → B < 2 ^ j →
      ress.map List.length = (List.range' j bs.length).map (a.length + · + 1) →
      cars.map List.length = (List.range' j bs.length).map (a.length + · + 1) →
      (∀ y ∈ schoolbookStages a j acc bs ress cars, y = 0) →
      ∀ res ∈ ress.getLast?, (∀ x ∈ res, IsBit x) ∧ value res = value a * (B + 2 ^ j * value bs)
  | [], _, _, _, ress, _, _, _, _, _, hress, _, _ => by
    intro res hres
    have hlen := congrArg List.length hress
    simp only [List.length_map, List.length_range', List.length_nil] at hlen
    rw [List.eq_nil_of_length_eq_zero hlen] at hres
    simp at hres
  | bj :: bs, j, B, acc, ress, cars, hbs, hacc, hval, hB, hress, hcars, hroots => by
    obtain _ | ⟨res, ress⟩ := ress
    · simp [List.range'_succ] at hress
    obtain _ | ⟨car, cars⟩ := cars
    · simp [List.range'_succ] at hcars
    simp only [List.length_cons, List.range'_succ, List.map_cons, List.cons.injEq] at hress hcars
    obtain ⟨hres, hress⟩ := hress
    obtain ⟨hcar, hcars⟩ := hcars
    simp only [schoolbookStages, List.mem_append, or_imp, forall_and] at hroots
    obtain ⟨hchain, hrest⟩ := hroots
    have hbj : IsBit bj := hbs bj List.mem_cons_self
    have hbs' : ∀ x ∈ bs, IsBit x := fun x hx => hbs x (List.mem_cons_of_mem bj hx)
    have hva : value a < 2 ^ a.length := value_lt ha
    obtain ⟨hmbits, hmval⟩ := map_mul_bit ha hbj
    have hX : value a * B < 2 ^ a.length * 2 ^ j := Nat.mul_lt_mul'' hva hB
    have h1 : toNat bj * value a ≤ value a :=
      calc toNat bj * value a ≤ 1 * value a := Nat.mul_le_mul_right _ (toNat_le_one hbj)
        _ = value a := one_mul _
    have hY : 2 ^ j * (toNat bj * value a) < 2 ^ a.length * 2 ^ j :=
      calc 2 ^ j * (toNat bj * value a) ≤ 2 ^ j * value a := Nat.mul_le_mul_left _ h1
        _ < 2 ^ j * 2 ^ a.length := Nat.mul_lt_mul_of_pos_left hva (Nat.two_pow_pos j)
        _ = 2 ^ a.length * 2 ^ j := mul_comm _ _
    have hW : 2 ^ (a.length + j + 1) = 2 * (2 ^ a.length * 2 ^ j) := by
      rw [pow_succ, pow_add]
      ring
    have hav : value (padTo (a.length + j + 1) acc) = value acc :=
      value_padTo_of_lt hacc (by omega)
    have hsv : value (shifted (a.map (bj * ·)) j (a.length + j + 1)) =
        2 ^ j * (toNat bj * value a) := by
      rw [value_shifted (shift := j) (w := a.length + j + 1) hmbits (by rw [hmval]; omega), hmval]
    obtain ⟨hrbits, -, heq⟩ := chain_add (cin := none) trivial
      ⟨by rw [shifted, length_padTo, length_padTo], by rw [hres, length_padTo],
        by rw [hcar, length_padTo]⟩ (isBit_padTo hacc _) (isBit_shifted hmbits _ _) hchain
    rw [hav, hsv, length_padTo] at heq
    have h0 : inVal (none : Option GF256) = 0 := rfl
    have hL := pow_mul_eq_zero_or_le (a.length + j + 1) (inVal (lastCarry none car))
    have hresv : value res = value a * (B + 2 ^ j * toNat bj) := by
      have hsum : value res = value a * B + 2 ^ j * (toNat bj * value a) := by omega
      rw [hsum]
      ring
    have hB' : B + 2 ^ j * toNat bj < 2 ^ (j + 1) := by
      have hj : 2 ^ j * toNat bj ≤ 2 ^ j :=
        calc 2 ^ j * toNat bj ≤ 2 ^ j * 1 := Nat.mul_le_mul_left _ (toNat_le_one hbj)
          _ = 2 ^ j := mul_one _
      rw [pow_succ]
      omega
    have ih := schoolbookStages_eq ha hbs' hrbits hresv hB' hress hcars hrest
    intro fin hfin
    obtain _ | ⟨r2, ress⟩ := ress
    · have hlen := congrArg List.length hress
      simp only [List.length_map, List.length_range', List.length_nil] at hlen
      obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero hlen.symm
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hfin
      subst hfin
      refine ⟨hrbits, ?_⟩
      rw [hresv]
      simp [value]
    · rw [List.getLast?_cons_cons] at hfin
      obtain ⟨hb, hv⟩ := ih fin hfin
      refine ⟨hb, ?_⟩
      rw [hv, pow_succ]
      simp only [value]
      ring

/-! ## The product -/

/-- On operand bits, vanishing roots of `schoolbook_mul` make every product cell a bit
and the product `a · b`, at every shape `SchoolbookMul::new` accepts. -/
theorem schoolbookMul_eq {a b product pp0 : List GF256} {sums carries : List (List GF256)}
    (ha : ∀ x ∈ a, IsBit x) (hb : ∀ x ∈ b, IsBit x)
    (hshape : SchoolbookMulShape a b product pp0 sums carries)
    (hroots : ∀ y ∈ schoolbookMul a b product pp0 sums carries, y = 0) :
    (∀ x ∈ product, IsBit x) ∧ value product = value a * value b := by
  obtain ⟨⟨-, hb0⟩, hpp0', hcar, hsums, hprod⟩ := hshape
  obtain ⟨b0, rest, rfl⟩ := List.exists_cons_of_length_pos hb0
  have hb0bit : IsBit b0 := hb b0 List.mem_cons_self
  have hva : value a < 2 ^ a.length := value_lt ha
  rcases rest with _ | ⟨b1, bs⟩
  · simp only [schoolbookMul, List.headD_cons, List.mem_append, or_imp, forall_and] at hroots
    obtain ⟨hpp, hlast⟩ := hroots
    obtain ⟨hmbits, hmval⟩ := map_mul_bit ha hb0bit
    rw [← eq_map_of_zipWith hpp0' hpp] at hmbits hmval
    have hprodeq := eq_of_zipWith_add (by rw [length_padTo]) hlast
    have hprodlen : product.length = a.length + 1 := hprod
    have h1 : toNat b0 * value a ≤ value a :=
      calc toNat b0 * value a ≤ 1 * value a := Nat.mul_le_mul_right _ (toNat_le_one hb0bit)
        _ = value a := one_mul _
    rw [hprodeq, hprodlen]
    refine ⟨isBit_padTo hmbits _, ?_⟩
    rw [value_padTo_of_lt (w := a.length + 1) hmbits (by rw [hmval, pow_succ]; omega), hmval,
      show value [b0] = toNat b0 by simp [value], mul_comm]
  · simp only [schoolbookMul, List.headD_cons, List.mem_append, or_imp, forall_and] at hroots
    obtain ⟨hpp, hstages⟩ := hroots
    obtain ⟨hmbits, hmval⟩ := map_mul_bit ha hb0bit
    rw [← eq_map_of_zipWith hpp0' hpp] at hmbits hmval
    have hlen : (b0 :: b1 :: bs).length = bs.length + 2 := by simp
    rw [hlen] at hsums hcar hprod
    have hress : (sums ++ [product]).map List.length =
        (List.range' 1 (b1 :: bs).length).map (a.length + · + 1) := by
      rw [List.map_append, hsums, List.map_singleton, hprod, Nat.add_sub_cancel,
        take_stageWidths_append, stageWidths_eq, List.length_cons]
    have hcars : carries.map List.length =
        (List.range' 1 (b1 :: bs).length).map (a.length + · + 1) := by
      rw [hcar, stageWidths_eq, List.length_cons]
    have hB : toNat b0 < 2 ^ 1 := by
      have := toNat_le_one hb0bit
      omega
    obtain ⟨hpbits, hpval⟩ := schoolbookStages_eq ha
      (fun x hx => hb x (List.mem_cons_of_mem b0 hx)) hmbits
      (by rw [hmval, mul_comm]) hB hress hcars hstages product (by simp)
    refine ⟨hpbits, ?_⟩
    rw [hpval, pow_one]
    rfl

end HekateGadgets.IntArith
