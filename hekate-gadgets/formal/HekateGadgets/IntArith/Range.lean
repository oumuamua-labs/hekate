-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import HekateGadgets.IntArith.Chains

/-!
# The range check

`range_check` bounds an integer read from bit cells by a constant, `value < bound`,
and the modular atoms rely on it to keep a remainder below its modulus. The code subtracts
the value from the constant `min(bound, 2ⁿ) − 1` with a chain of borrows and makes the last
borrow a root. This file proves that vanishing roots put the value below the bound.
-/

@[expose] public section

namespace HekateGadgets.IntArith

open Hekate Coords

/-- `hekate_gadgets::atoms::int_arith::limb_bit`, bit `k` of little-endian 32-bit limbs. -/
def limbBit (limbs : List ℕ) (k : ℕ) : Bool :=
  (limbs.getD (k / 32) 0).testBit (k % 32)

/-- Integer that little-endian 32-bit limbs hold. -/
def limbsValue : List ℕ → ℕ
  | [] => 0
  | l :: ls => l + 2 ^ 32 * limbsValue ls

/-- Minuend bits of `range_check` from position `k` on, `belowZero` while
every bound bit below `k` is 0, all ones when the check is vacuous. -/
def minuendBits (limbs : List ℕ) (vacuous : Bool) : ℕ → Bool → ℕ → List Bool
  | _, _, 0 => []
  | k, belowZero, count + 1 =>
    (vacuous || (limbBit limbs k ^^ belowZero)) ::
      minuendBits limbs vacuous (k + 1) (belowZero && !limbBit limbs k) count

section Transcription

variable {R : Type*} [Add R] [Mul R] [Zero R] [One R]

/-- Constant cell of one minuend bit, `cs.one()` or the zero constant. -/
def constCell (b : Bool) : R := if b then 1 else 0

/-- Borrow roots against constant minuend cells, each borrow out tied to
its borrow cell and the borrow out past the last cell a root itself. -/
def rangeRoots : Option R → List R → List R → List R → List R
  | win, m :: ms, v :: vs, w :: ws => (w + borrowOut m v win) :: rangeRoots (some w) ms vs ws
  | win, m :: ms, v :: vs, [] => borrowOut m v win :: rangeRoots win ms vs []
  | _, _, _, _ => []

/-- `hekate_gadgets::atoms::int_arith::range_check`, the roots that
bound the value of `v` by the limbs, with borrow cells `w`. -/
def rangeCheck (v w : List R) (limbs : List ℕ) : List R :=
  let vacuous := (List.range' v.length (32 * limbs.length - v.length)).any (limbBit limbs)
  rangeRoots none ((minuendBits limbs vacuous 0 true v.length).map constCell) v w

end Transcription

/-- `hekate_gadgets::atoms::int_arith::RangeCheck::new`, the check that its bound of
`u32` limbs is nonzero and that the borrows are one fewer than the value cells. -/
structure RangeCheckShape {R : Type*} (v w : List R) (limbs : List ℕ) : Prop where
  bound32 : ∀ l ∈ limbs, l < 2 ^ 32
  nonzero : ∃ l ∈ limbs, l ≠ 0
  borrows : w.length + 1 = v.length

theorem toNat_constCell (b : Bool) : toNat (constCell b : GF256) = if b then 1 else 0 := by
  cases b
  · exact toNat_zero
  · exact ColumnType.toNat_one

theorem isBit_constCell (b : Bool) : IsBit (constCell b : GF256) := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem borrow_step {a b : GF256} {win : Option GF256} (ha : IsBit a) (hb : IsBit b)
    (hin : InBit win) :
    IsBit (borrowOut a b win) ∧ toNat b + inVal win ≤ toNat a + 2 * toNat (borrowOut a b win) := by
  cases win with
  | none =>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [IsBit, borrowOut, inVal, CharTwo.add_self_eq_zero, toNat_zero, ColumnType.toNat_one]
  | some x =>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hin with rfl | rfl <;>
      simp [IsBit, borrowOut, inVal, CharTwo.add_self_eq_zero, toNat_zero, ColumnType.toNat_one]

/-- On bits, vanishing borrow roots put `v` plus the borrow in at or below the minuend. -/
theorem rangeRoots_le :
    ∀ {win : Option GF256} {m v w : List GF256}, InBit win → (∀ x ∈ m, IsBit x) →
      (∀ x ∈ v, IsBit x) → m.length = v.length → w.length + 1 = v.length →
      (∀ x ∈ rangeRoots win m v w, x = 0) → value v + inVal win ≤ value m
  | win, m :: ms, v :: vs, w :: ws, hin, hm, hv, hmv, hwv, hroots => by
    simp only [rangeRoots, List.mem_cons, forall_eq_or_imp] at hroots
    obtain ⟨hfirst, hrest⟩ := hroots
    have hw := eq_of_add_eq_zero hfirst
    obtain ⟨hbit, hstep⟩ :=
      borrow_step (hm m List.mem_cons_self) (hv v List.mem_cons_self) hin
    rw [← hw] at hbit hstep
    have ih := rangeRoots_le (win := some w) hbit
      (fun x hx => hm x (List.mem_cons_of_mem m hx)) (fun x hx => hv x (List.mem_cons_of_mem v hx))
      (by simpa using hmv) (by simpa using hwv) hrest
    simp only [value, inVal_some] at ih ⊢
    omega
  | win, m :: ms, v :: vs, [], hin, hm, hv, hmv, hwv, hroots => by
    have hvs : vs = [] := List.eq_nil_of_length_eq_zero (by simpa using hwv.symm)
    have hms : ms = [] := List.eq_nil_of_length_eq_zero (by simpa [hvs] using hmv)
    subst hvs hms
    simp only [rangeRoots, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hroots
    obtain ⟨-, hstep⟩ :=
      borrow_step (hm m List.mem_cons_self) (hv v List.mem_cons_self) hin
    rw [hroots, toNat_zero] at hstep
    simp only [value]
    omega
  | _, _, [], _, _, _, _, _, hwv, _ => by simp at hwv
  | _, [], _ :: _, _, _, _, _, hmv, _, _ => by simp at hmv

theorem value_constCells_replicate :
    ∀ c, value ((List.replicate c true).map (constCell : Bool → GF256)) = 2 ^ c - 1
  | 0 => rfl
  | c + 1 => by
    rw [List.replicate_succ, List.map_cons, value, value_constCells_replicate c, toNat_constCell,
      ite_eq_left rfl, pow_succ]
    have := Nat.one_le_two_pow (n := c)
    omega

theorem minuendBits_vacuous (limbs : List ℕ) :
    ∀ k belowZero c, minuendBits limbs true k belowZero c = List.replicate c true
  | _, _, 0 => rfl
  | k, belowZero, c + 1 => by
    rw [minuendBits, Bool.true_or, minuendBits_vacuous limbs, List.replicate_succ]

/-- Below non-vacuous bound `B`, minuend bits from position `k`
on hold `B / 2^k`, less 1 when `belowZero`, modulo `2^c`. -/
theorem value_minuendBits {limbs : List ℕ} {B : ℕ} (hbit : ∀ j, limbBit limbs j = B.testBit j) :
    ∀ c k (belowZero : Bool), (belowZero = true → 1 ≤ B / 2 ^ k) →
      value ((minuendBits limbs false k belowZero c).map constCell) =
        (B / 2 ^ k - if belowZero then 1 else 0) % 2 ^ c
  | 0, _, _, _ => by simp [minuendBits, value, Nat.mod_one]
  | c + 1, k, belowZero, hpos => by
    have hhalf : B / 2 ^ (k + 1) = B / 2 ^ k / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have hbitk : limbBit limbs k = decide (B / 2 ^ k % 2 = 1) := by
      rw [hbit k, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : ∀ x, x % 2 ^ (c + 1) = x % 2 + 2 * (x / 2 % 2 ^ c) := fun x => by
      rw [pow_succ', Nat.mod_mul]
    have hnext := value_minuendBits hbit c (k + 1) (belowZero && !limbBit limbs k)
    rw [minuendBits, List.map_cons, value, Bool.false_or, toNat_constCell, hbitk]
    rw [hhalf, hbitk] at hnext
    generalize B / 2 ^ k = q at hpos hnext ⊢
    rcases Nat.mod_two_eq_zero_or_one q with heven | hodd
    · rw [decide_eq_false (by omega : ¬q % 2 = 1)] at hnext ⊢
      cases belowZero with
      | false =>
        simp only [Bool.false_and, Bool.false_xor, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero,
          zero_add, false_implies, true_implies] at hnext ⊢
        rw [hnext, hsplit q, heven, zero_add]
      | true =>
        have hq := hpos rfl
        simp only [Bool.not_false, Bool.and_true, Bool.false_xor, ↓reduceIte,
          true_implies] at hnext ⊢
        rw [hnext (by omega), hsplit (q - 1), (by omega : (q - 1) % 2 = 1),
          (by omega : (q - 1) / 2 = q / 2 - 1)]
    · rw [decide_eq_true hodd] at hnext ⊢
      cases belowZero with
      | false =>
        simp only [Bool.xor_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Nat.sub_zero, false_implies, true_implies] at hnext ⊢
        rw [hnext, hsplit q, hodd]
      | true =>
        simp only [Bool.true_xor, Bool.not_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, Nat.sub_zero, zero_add, false_implies, true_implies] at hnext ⊢
        rw [hnext, hsplit (q - 1), (by omega : (q - 1) % 2 = 0),
          (by omega : (q - 1) / 2 = q / 2), zero_add]

theorem limbsValue_lt :
    ∀ {limbs : List ℕ}, (∀ l ∈ limbs, l < 2 ^ 32) → limbsValue limbs < 2 ^ (32 * limbs.length)
  | [], _ => by simp [limbsValue]
  | l :: ls, h => by
    have hl := h l List.mem_cons_self
    have ih := limbsValue_lt fun x hx => h x (List.mem_cons_of_mem l hx)
    rw [limbsValue, List.length_cons, Nat.mul_succ, pow_add]
    nlinarith

theorem limbsValue_pos : ∀ {limbs : List ℕ}, (∃ l ∈ limbs, l ≠ 0) → 0 < limbsValue limbs
  | [], h => by simp at h
  | l :: ls, h => by
    rw [limbsValue]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have hrest : ∃ x ∈ ls, x ≠ 0 := by simpa using h
      have := limbsValue_pos hrest
      omega
    · omega

theorem limbBit_eq :
    ∀ {limbs : List ℕ}, (∀ l ∈ limbs, l < 2 ^ 32) →
      ∀ k, limbBit limbs k = (limbsValue limbs).testBit k
  | [], _, k => by simp [limbBit, limbsValue]
  | l :: ls, h, k => by
    have hl := h l List.mem_cons_self
    rw [limbsValue, add_comm, Nat.testBit_two_pow_mul_add _ hl]
    by_cases hk : k < 32
    · rw [ite_eq_left hk, limbBit, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
      rfl
    · rw [ite_eq_right hk, ← limbBit_eq (fun x hx => h x (List.mem_cons_of_mem l hx)), limbBit,
        limbBit]
      have hdiv : k / 32 = (k - 32) / 32 + 1 := by omega
      have hmod : k % 32 = (k - 32) % 32 := by omega
      rw [hdiv, hmod]
      rfl

theorem vacuous_eq {limbs : List ℕ} (hlimbs : ∀ l ∈ limbs, l < 2 ^ 32) (n : ℕ) :
    (List.range' n (32 * limbs.length - n)).any (limbBit limbs) =
      decide (2 ^ n ≤ limbsValue limbs) := by
  have hlt := limbsValue_lt hlimbs
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨k, hk, hbit⟩
    rw [List.mem_range'_1] at hk
    rw [limbBit_eq hlimbs] at hbit
    exact le_trans (Nat.pow_le_pow_right (by norm_num) hk.1) (Nat.ge_two_pow_of_testBit hbit)
  · intro hge
    obtain ⟨k, hk, hbit⟩ : ∃ k, n ≤ k ∧ (limbsValue limbs).testBit k = true := by
      by_contra hnone
      refine absurd hge (not_le.mpr (Nat.lt_pow_two_of_testBit _ fun k hk => ?_))
      by_contra hb
      exact hnone ⟨k, hk, by simpa using hb⟩
    have hkt : k < 32 * limbs.length := by
      by_contra hkt
      have hfalse : (limbsValue limbs).testBit k = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [hfalse] at hbit
      exact Bool.false_ne_true hbit
    exact ⟨k, List.mem_range'_1.mpr ⟨hk, by omega⟩, by rw [limbBit_eq hlimbs]; exact hbit⟩

/-- On bits, vanishing roots of `range_check` put the value of `v` below
the bound its limbs hold, at every width and bound the code accepts. -/
theorem rangeCheck_lt {v w : List GF256} {limbs : List ℕ} (hshape : RangeCheckShape v w limbs)
    (hv : ∀ x ∈ v, IsBit x) (hroots : ∀ x ∈ rangeCheck v w limbs, x = 0) :
    value v < limbsValue limbs := by
  obtain ⟨hlimbs, hnonzero, hw⟩ := hshape
  have hpos := limbsValue_pos hnonzero
  rw [rangeCheck, vacuous_eq hlimbs] at hroots
  have hm : ∀ vac, ∀ x ∈ (minuendBits limbs vac 0 true v.length).map (constCell : Bool → GF256),
      IsBit x := fun _ x hx => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
    exact isBit_constCell b
  have hlen : ∀ vac k z c, (minuendBits limbs vac k z c).length = c := fun vac => by
    intro k z c
    induction c generalizing k z with
    | zero => rfl
    | succ c ih => rw [minuendBits, List.length_cons, ih]
  have hle := rangeRoots_le (win := none) trivial (hm _) hv (by simp [hlen]) hw hroots
  simp only [inVal, Nat.add_zero] at hle
  by_cases hvac : 2 ^ v.length ≤ limbsValue limbs
  · rw [decide_eq_true hvac, minuendBits_vacuous, value_constCells_replicate] at hle
    omega
  · rw [decide_eq_false hvac, value_minuendBits (limbBit_eq hlimbs) v.length 0 true
      (fun _ => by rw [pow_zero, Nat.div_one]; exact hpos), pow_zero, Nat.div_one,
      ite_eq_left rfl] at hle
    have hlt : limbsValue limbs - 1 < 2 ^ v.length := by omega
    rw [Nat.mod_eq_of_lt hlt] at hle
    omega

end HekateGadgets.IntArith
