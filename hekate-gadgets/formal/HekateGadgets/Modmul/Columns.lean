-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import HekateGadgets.Modmul.Plan

/-!
# Columns in the exponent

To reach X·Y = M·Q + R, each column of the product, which the roots check
in the exponent of the generator G of GF(2¹²⁸)*, must hold over the integers.
The lemmas below read constants, bit factors and carries as powers of G,
and the bound of `Geometry.new` lifts each exponent from modulo 2¹²⁸ − 1
to the integers. There the columns telescope into one relation between the operands.
The last section proves `pin` holds its words at zero, as four words below 2³²
weighted by the tower elements at bits 0, 32, 64 and 96 vanish only together.
-/

@[expose] public section

namespace HekateGadgets.Modmul

open Hekate Coords IntArith

/-! ## Constants -/

theorem getD_lt {α : Type*} {l : List α} {i : ℕ} {d : α} (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_ge {α : Type*} {l : List α} {i : ℕ} {d : α} (h : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem ofNat_gf256 {v : ℕ} (hv : v < 2 ^ 128) :
    (ofNat v : GF256) = (ofNat v : GF128).toGF256 := by
  apply toNat_injective
  rw [GF128.toNat_toGF256, toNat_ofNat v (by rw [width_gf256]; omega),
    toNat_ofNat (K := GF128) v hv]

theorem mul128_eq {x y : ℕ} (hx : x < 2 ^ 128) (hy : y < 2 ^ 128) :
    mul128 x y = toNat ((ofNat x : GF128) * ofNat y) := by
  rw [toNat_mul128, toNat_ofNat (K := GF128) x hx, toNat_ofNat (K := GF128) y hy]

theorem mul128_lt {x y : ℕ} (hx : x < 2 ^ 128) (hy : y < 2 ^ 128) : mul128 x y < 2 ^ 128 := by
  rw [mul128_eq hx hy]
  exact toNat_lt _

theorem ofNat_mul128 {x y : ℕ} (hx : x < 2 ^ 128) (hy : y < 2 ^ 128) :
    (ofNat (mul128 x y) : GF256) = ofNat x * ofNat y := by
  rw [ofNat_gf256 (mul128_lt hx hy), ofNat_gf256 hx, ofNat_gf256 hy, ← GF128.toGF256_mul,
    mul128_eq hx hy, ofNat_toNat]

theorem ofNat_inv128 {x : ℕ} (hx : x < 2 ^ 128) :
    (ofNat (inv128 x) : GF256) = (ofNat x)⁻¹ := by
  have hinv : inv128 x = toNat (ofNat x : GF128)⁻¹ := by
    rw [toNat_inv128, toNat_ofNat (K := GF128) x hx]
  rw [hinv, ofNat_gf256 (toNat_lt _), ofNat_toNat, GF128.toGF256_inv, ← ofNat_gf256 hx]

theorem iterate_square_lt : ∀ (k : ℕ) {x : ℕ}, x < 2 ^ 128 →
    (fun y => mul128 y y)^[k] x < 2 ^ 128
  | 0, _, hx => hx
  | k + 1, _, hx => iterate_square_lt k (mul128_lt hx hx)

theorem ofNat_iterate_square : ∀ (k : ℕ) {x : ℕ}, x < 2 ^ 128 →
    (ofNat ((fun y => mul128 y y)^[k] x) : GF256) = ofNat x ^ 2 ^ k
  | 0, _, _ => by simp
  | k + 1, x, hx => by
    rw [Function.iterate_succ_apply, ofNat_iterate_square k (mul128_lt hx hx),
      ofNat_mul128 hx hx, ← pow_two, ← pow_mul, pow_succ' 2 k]

theorem ofNat_frobenius {x : ℕ} (hx : x < 2 ^ 128) (k : ℕ) :
    (ofNat (frobenius x k) : GF256) = ofNat x ^ 2 ^ (k % 128) :=
  ofNat_iterate_square _ hx

theorem frobenius_lt {x : ℕ} (hx : x < 2 ^ 128) (k : ℕ) : frobenius x k < 2 ^ 128 :=
  iterate_square_lt _ hx

theorem generator_lt : toNat generator < 2 ^ 128 := toNat_lt _

theorem ofNat_generator : (ofNat (toNat generator) : GF256) = generator256 := by
  rw [ofNat_gf256 generator_lt, ofNat_toNat]
  rfl

theorem length_pow2 : pow2.length = 128 := List.length_iterate ..

theorem pow2_getElem {t : ℕ} (h : t < pow2.length) :
    pow2[t] = (fun y => mul128 y y)^[t] (toNat generator) :=
  List.getElem_iterate _ _ _ t h

theorem pow2_lt {t : ℕ} : pow2.getD t 0 < 2 ^ 128 := by
  rcases Nat.lt_or_ge t 128 with ht | ht
  · rw [getD_lt (by rw [length_pow2]; exact ht), pow2_getElem]
    exact iterate_square_lt t generator_lt
  · rw [getD_ge (by rw [length_pow2]; exact ht)]
    exact Nat.two_pow_pos 128

theorem ofNat_pow2 {t : ℕ} (ht : t < 128) :
    (ofNat (pow2.getD t 0) : GF256) = generator256 ^ 2 ^ t := by
  rw [getD_lt (by rw [length_pow2]; exact ht), pow2_getElem,
    ofNat_iterate_square t generator_lt, ofNat_generator]

theorem inv128_lt {x : ℕ} (hx : x < 2 ^ 128) : inv128 x < 2 ^ 128 := by
  rw [← toNat_ofNat (K := GF128) x hx, ← toNat_inv128]
  exact toNat_lt _

theorem npow2_getD {t : ℕ} (ht : t < 128) : npow2.getD t 0 = inv128 (pow2.getD t 0) := by
  rw [npow2, getD_lt (by rw [List.length_map, length_pow2]; exact ht), List.getElem_map,
    getD_lt (by rw [length_pow2]; exact ht)]

theorem npow2_lt {t : ℕ} : npow2.getD t 0 < 2 ^ 128 := by
  rcases Nat.lt_or_ge t 128 with ht | ht
  · rw [npow2_getD ht]
    exact inv128_lt pow2_lt
  · rw [getD_ge (by rw [npow2, List.length_map, length_pow2]; exact ht)]
    exact Nat.two_pow_pos 128

theorem ofNat_npow2 {t : ℕ} (ht : t < 128) :
    (ofNat (npow2.getD t 0) : GF256) = (generator256 ^ 2 ^ t)⁻¹ := by
  rw [npow2_getD ht, ofNat_inv128 pow2_lt, ofNat_pow2 ht]

/-- κ reads as G^(2^(β+d)) over G^(2^β), β being the carry width less one. -/
theorem ofNat_kappa {g : Geometry} (h : g.carryBits - 1 + g.digit < 128) :
    (ofNat (Consts.new g).kappa : GF256) = generator256 ^ 2 ^ (g.carryBits - 1 + g.digit) *
      (generator256 ^ 2 ^ (g.carryBits - 1))⁻¹ := by
  rw [Consts.new, ofNat_mul128 pow2_lt npow2_lt, ofNat_pow2 h, ofNat_npow2 (by omega)]

theorem ofNat_gBeta {g : Geometry} (h : g.carryBits - 1 + g.digit < 128) :
    (ofNat (Consts.new g).gBeta : GF256) = generator256 ^ 2 ^ (g.carryBits - 1) :=
  ofNat_pow2 (by omega)

theorem ofNat_frobGBeta {g : Geometry} (h : g.carryBits - 1 + g.digit < 128) :
    (ofNat (Consts.new g).frobGBeta : GF256) = generator256 ^ 2 ^ (g.carryBits - 1 + g.digit) :=
  ofNat_pow2 h

/-! ## Products of bit factors -/

variable (read : ProgramCell → GF256)

theorem Item.eval_bitFactor {bit : Cell} {base : ℕ} (hbit : IsBit (bit.eval read))
    (hbase : base < 2 ^ 128) :
    (bitFactor bit base).eval read = (ofNat base : GF256) ^ toNat (bit.eval read) := by
  simp only [bitFactor, Item.eval, Factor.eval, Step.eval]
  rw [ofNat_xor (by omega) (by norm_num), ofNat_one]
  exact bitFactor_eq _ hbit

theorem Item.eval_cellFactor {bit step : Cell} (hbit : IsBit (bit.eval read)) :
    (Item.factor ⟨bit, .cell step⟩).eval read = step.eval read ^ toNat (bit.eval read) := by
  simp only [Item.eval, Factor.eval, Step.eval]
  exact bitFactor_eq _ hbit

theorem prod_pow_two_pow (x : GF256) (e : ℕ → ℕ) : ∀ n,
    ((List.range n).map fun t => (x ^ 2 ^ t) ^ e t).prod = x ^ ∑ t ∈ Finset.range n, 2 ^ t * e t
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, prod_pow_two_pow x e n,
      Finset.sum_range_succ, pow_add, List.map_singleton, List.prod_singleton, ← pow_mul]

/-! ## Carry cells -/

theorem mk_zero_pow {K : Type*} [CommRing K] {τ : K} {m : ℕ} {x : K} (hx : x ^ 2 ^ m = x) :
    (⟨x, 0⟩ : QuadraticAlgebra K τ 1) ^ 2 ^ m = ⟨x, 0⟩ := by
  change (algebraMap K (QuadraticAlgebra K τ 1) x) ^ 2 ^ m = algebraMap K _ x
  rw [← map_pow, hx]

theorem peel {K : Type*} [CommRing K] [Coords K] {τ : K} {m : ℕ} (hm : m ≤ Coords.width K)
    (hK : ∀ x : K, toNat x < 2 ^ m → x ^ 2 ^ m = x) :
    ∀ z : QuadraticAlgebra K τ 1, toNat z < 2 ^ m → z ^ 2 ^ m = z := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (toNat_lt_two_pow_iff_mk hm).mp hz
  exact mk_zero_pow (hK x hx)

/-- Each value below 2^w, for w of 8, 16 or 32, lies in GF(2^w) and equals its own 2^w power. -/
theorem pow_narrow {v : GF256} {w : ℕ} (hw : w = 8 ∨ w = 16 ∨ w = 32) (hv : toNat v < 2 ^ w) :
    v ^ 2 ^ w = v := by
  rcases hw with rfl | rfl | rfl
  · exact peel (K := GF128) (by decide) (peel (K := GF64) (by decide)
      (peel (K := GF32) (by decide) (peel (K := GF16) (by decide)
        (peel (K := GF8) (by decide) fun x _ => pow_two_pow_card GF8.card x)))) v hv
  · exact peel (K := GF128) (by decide) (peel (K := GF64) (by decide)
      (peel (K := GF32) (by decide) (peel (K := GF16) (by decide)
        fun x _ => pow_two_pow_card GF16.card x))) v hv
  · exact peel (K := GF128) (by decide) (peel (K := GF64) (by decide)
      (peel (K := GF32) (by decide) fun x _ => pow_two_pow_card GF32.card x)) v hv

theorem Lin.eval_coords (start : ℕ) (ws : List ℕ) :
    (Lin.coords start ws).eval read =
      (ws.zipIdx.map fun p => ofNat p.1 * (here (start + p.2)).eval read).sum := by
  simp [Lin.eval, Lin.coords, ofNat_zero, List.map_map, Function.comp_def]

theorem sum_zipIdx_pow {d : ℕ} (hd : d < 128) (v : ℕ → GF256) :
    ∀ (ws : List ℕ) (k : ℕ), (∀ w ∈ ws, w < 2 ^ 128) →
      (∀ i, k ≤ i → i < k + ws.length → v i ^ 2 ^ d = v i) →
        (((ws.map fun b => frobenius b d).zipIdx k).map fun p => ofNat p.1 * v p.2).sum =
          ((ws.zipIdx k).map fun p => ofNat p.1 * v p.2).sum ^ 2 ^ d
  | [], _, _, _ => by simp
  | w :: ws, k, hw, hv => by
    have hrest := sum_zipIdx_pow hd v ws (k + 1) (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      fun i h₁ h₂ => hv i (by omega) (by simp only [List.length_cons]; omega)
    rw [List.map_cons, List.zipIdx_cons, List.zipIdx_cons, List.map_cons, List.map_cons,
      List.sum_cons, List.sum_cons, hrest, add_pow_char_pow, mul_pow,
      ofNat_frobenius (hw w List.mem_cons_self), Nat.mod_eq_of_lt hd,
      hv k le_rfl (by simp only [List.length_cons]; omega)]

/-- The weights `frobBasis` read each carry raised to 2^d, once the 2^d power fixes its cells. -/
theorem coords_frob {g : Geometry} (hd : g.digit < 128) (start : ℕ)
    (hb : ∀ w ∈ (Consts.new g).basis, w < 2 ^ 128)
    (hv : ∀ i < g.coords,
      (here (start + i)).eval read ^ 2 ^ g.digit = (here (start + i)).eval read) :
    (Lin.coords start (Consts.new g).frobBasis).eval read =
      (Lin.coords start (Consts.new g).basis).eval read ^ 2 ^ g.digit := by
  rw [Lin.eval_coords, Lin.eval_coords]
  exact sum_zipIdx_pow hd (fun i => (here (start + i)).eval read) _ 0 hb
    fun i _ hi => hv i (by simpa [Consts.new] using hi)

theorem sum_scaled {m : ℕ} (hm : m < 2 ^ 128) : ∀ (ts : List (Cell × ℕ)),
    (∀ t ∈ ts, t.2 < 2 ^ 128) →
      ((ts.map fun (c, w) => (c, mul128 w m)).map fun t =>
        (ofNat t.2 : GF256) * t.1.eval read).sum =
          (ts.map fun t => (ofNat t.2 : GF256) * t.1.eval read).sum * ofNat m
  | [], _ => by simp
  | (c, w) :: ts, hw => by
    simp only [List.map_cons, List.sum_cons, add_mul]
    rw [ofNat_mul128 (hw _ List.mem_cons_self) hm, mul_right_comm,
      sum_scaled hm ts fun t ht => hw t (List.mem_cons_of_mem _ ht)]

theorem Lin.eval_scaled {a : Lin} {m : ℕ} (hc : a.constant < 2 ^ 128)
    (hw : ∀ t ∈ a.terms, t.2 < 2 ^ 128) (hm : m < 2 ^ 128) :
    (a.scaled m).eval read = a.eval read * ofNat m := by
  obtain ⟨c, ts⟩ := a
  simp only [Lin.scaled, Lin.eval]
  rw [sum_scaled read hm ts hw, ofNat_mul128 hc hm, add_mul]

/-! ## Columns in the integers -/

theorem generator256_ne_zero : generator256 ≠ 0 := by
  intro h
  have := congrArg toNat h
  rw [generator256, GF128.toNat_toGF256, toNat_zero] at this
  exact generator_ne_zero (toNat_injective (by rw [this, toNat_zero]))

/-- Two powers of G with exponents below its order are equal only when the exponents are. -/
theorem exp_eq {a b : ℕ} (ha : a < groupOrder) (hb : b < groupOrder)
    (h : generator256 ^ a = generator256 ^ b) : a = b :=
  Nat.ModEq.eq_of_lt_of_lt (generator256_pow_eq_pow_iff.mp h) ha hb

/-- With weights 2^(dk), relations `c k + p k = 2^d · c (k+1) + q k` cancel every inner carry. -/
theorem telescope (d : ℕ) (c p q : ℕ → ℤ) : ∀ n, (∀ k < n, c k + p k = 2 ^ d * c (k + 1) + q k) →
    ∑ k ∈ Finset.range n, 2 ^ (d * k) * p k =
      ∑ k ∈ Finset.range n, 2 ^ (d * k) * q k + 2 ^ (d * n) * c n - c 0
  | 0, _ => by simp
  | n + 1, h => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      telescope d c p q n fun k hk => h k (by omega)]
    have hn := h n (by omega)
    have hpow : (2 : ℤ) ^ (d * (n + 1)) = 2 ^ (d * n) * 2 ^ d := by
      rw [Nat.mul_succ, pow_add]
    rw [hpow]
    linear_combination (2 : ℤ) ^ (d * n) * hn

/-! ## The bound -/

theorem checked_eq {v w : ℕ} (h : checked v = some w) : v = w ∧ v < 2 ^ 128 := by
  unfold checked at h
  split_ifs at h with hv
  · exact ⟨Option.some.inj h, hv⟩

theorem foldlM_keeps {f : List ℕ × ℕ → ℕ → Option (List ℕ × ℕ)} {P : ℕ → ℕ → Prop}
    (hf : ∀ acc k acc', f acc k = some acc' → ∃ v, P k v ∧ acc'.1 = acc.1 ++ [v]) :
    ∀ (ks : List ℕ) (acc out : List ℕ × ℕ), ks.foldlM f acc = some out →
      acc.1 <+: out.1 ∧ ∀ k ∈ ks, ∃ v, P k v ∧ v ∈ out.1
  | [], acc, out, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨List.prefix_refl _, fun k hk => by simp at hk⟩
  | k :: ks, acc, out, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨acc', hacc', hrest⟩ := h
    obtain ⟨v, hP, hv⟩ := hf acc k acc' hacc'
    obtain ⟨hpre, hall⟩ := foldlM_keeps hf ks acc' out hrest
    have hpre' : acc.1 ++ [v] <+: out.1 := hv ▸ hpre
    refine ⟨(List.prefix_append _ _).trans hpre', fun k' hk' => ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact ⟨v, hP, hpre'.subset (List.mem_append_right _ (List.mem_singleton_self v))⟩
    · exact hall k' hk'

/-- Every carry width that `boundCarries` returns keeps each column relation below 2¹²⁷. -/
theorem boundCarries_spec {g : Geometry} {cb : ℕ} (h : g.boundCarries = some cb) :
    1 ≤ cb ∧ cb + g.digit ≤ 127 ∧ ∀ k < g.columns, ∃ a b, g.columnSides k = some (a, b) ∧
      max a b + 2 ^ (cb - 1) * (2 ^ g.digit + 1) < 2 ^ 127 := by
  simp only [Geometry.boundCarries, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨sides, carry⟩, hfold, h⟩ := h
  have hkeep := foldlM_keeps (P := fun k v => ∃ a b, g.columnSides k = some (a, b) ∧ v = max a b)
    (fun acc k acc' hstep => by
      simp only [Option.bind_eq_some_iff] at hstep
      obtain ⟨⟨a, b⟩, hab, value, -, hacc⟩ := hstep
      simp only [Option.pure_def, Option.some.injEq] at hacc
      exact ⟨max a b, ⟨a, b, hab, rfl⟩, by rw [← hacc]⟩)
    _ _ _ hfold
  split_ifs at h with hrel
  · simp [failure] at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨reach, hreach, h⟩ := h
  obtain ⟨hreach, -⟩ := checked_eq hreach
  split_ifs at h with hall
  · simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    simp only at hrel
    refine ⟨by omega, by unfold relationBits at hrel; omega, fun k hk => ?_⟩
    obtain ⟨v, ⟨a, b, hab, rfl⟩, hmem⟩ := hkeep.2 k (List.mem_range.mpr hk)
    have := of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
    exact ⟨a, b, hab, by rw [hreach]; simpa [relationBits] using this⟩

/-! ## Integers in bits -/

/-- The integer that `len` bits of `b` spell from bit `start` on, the lowest bit first. -/
def spell (b : ℕ → GF256) (start len : ℕ) : ℕ :=
  ∑ s ∈ Finset.range len, 2 ^ s * toNat (b (start + s))

theorem spell_eq {b : ℕ → GF256} {W bound : ℕ}
    (hb : ∀ i < bound, toNat (b i) = (W.testBit i).toNat) (start : ℕ) :
    ∀ len, start + len ≤ bound → spell b start len = W / 2 ^ start % 2 ^ len
  | 0, _ => by simp [spell, Nat.mod_one]
  | len + 1, h => by
    have ih := spell_eq hb start len (by omega)
    simp only [spell] at ih ⊢
    rw [Finset.sum_range_succ, ih, hb _ (by omega), Nat.toNat_testBit, Nat.mod_pow_succ,
      Nat.div_div_eq_div_mul, ← pow_add]

theorem spell_lt {b : ℕ → GF256} {start : ℕ} :
    ∀ len, (∀ s < len, IsBit (b (start + s))) → spell b start len < 2 ^ len
  | 0, _ => by simp [spell]
  | len + 1, h => by
    have ih := spell_lt len fun s hs => h s (by omega)
    have hb := Nat.mul_le_mul_left (2 ^ len) (toNat_le_one (h len (by omega)))
    simp only [spell] at ih ⊢
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem toNat_read_bit (P : ℕ → ℕ → GF256) (r c k : ℕ) :
    toNat ((Source.bit c k).read P r) = ((toNat (P c r)).testBit k).toNat := by
  by_cases h : (toNat (P c r)).testBit k
  · simp [Source.read, h, ColumnType.toNat_one]
  · simp [Source.read, h, toNat_zero]

/-- The integer that `count` committed words from column `phys` hold on row `r`. -/
def wordsValue (P : ℕ → ℕ → GF256) (r phys count : ℕ) : ℕ :=
  limbsValue ((List.range count).map fun j => toNat (P (phys + j) r))

theorem wordsValue_lt {P : ℕ → ℕ → GF256} {r phys count : ℕ}
    (hw : ∀ j < count, toNat (P (phys + j) r) < 2 ^ 32) :
    wordsValue P r phys count < 2 ^ (32 * count) := by
  have := limbsValue_lt (limbs := (List.range count).map fun j => toNat (P (phys + j) r))
    fun l hl => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
      exact hw j (List.mem_range.mp hj)
  simpa [wordsValue] using this

theorem testBit_wordsValue {P : ℕ → ℕ → GF256} {r phys count : ℕ}
    (hw : ∀ j < count, toNat (P (phys + j) r) < 2 ^ 32) {i : ℕ} (hi : i < 32 * count) :
    (wordsValue P r phys count).testBit i = (toNat (P (phys + i / 32) r)).testBit (i % 32) := by
  rw [wordsValue, ← limbBit_eq fun l hl => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
      exact hw j (List.mem_range.mp hj),
    limbBit, getD_lt (by simp; omega), List.getElem_map, List.getElem_range]

theorem limbsValue_append (l l' : List ℕ) :
    limbsValue (l ++ l') = limbsValue l + 2 ^ (32 * l.length) * limbsValue l' := by
  induction l with
  | nil => simp [limbsValue]
  | cons a l ih =>
    simp only [List.cons_append, limbsValue, ih, List.length_cons]
    rw [Nat.mul_succ, pow_add]
    ring

theorem testBit_limbsValue_append {l : List ℕ} (l' : List ℕ) (hw : ∀ w ∈ l ++ l', w < 2 ^ 32)
    {t : ℕ} (ht : t < 32 * l.length) :
    (limbsValue (l ++ l')).testBit t = (limbsValue l).testBit t := by
  rw [← limbBit_eq hw, ← limbBit_eq fun w h => hw w (List.mem_append_left _ h)]
  unfold limbBit
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
    ← List.getD_eq_getElem?_getD]

theorem limbsValue_shift {l l' : List ℕ} {k : ℕ} (hw : ∀ w ∈ l, w < 2 ^ 32)
    (hl : l'.length = l.length) (hs : ∀ j < l.length, l'.getD j 0 = l.getD (j + k) 0) :
    limbsValue l' = limbsValue l / 2 ^ (32 * k) := by
  have hdrop : l' = l.drop k ++ List.replicate (min k l.length) 0 := by
    refine List.ext_getElem (by simp [hl]; omega) fun j h₁ h₂ => ?_
    have := hs j (by omega)
    rw [getD_lt h₁] at this
    rw [this]
    by_cases hj : j + k < l.length
    · rw [getD_lt hj, List.getElem_append_left (by simp; omega), List.getElem_drop]
      simp [Nat.add_comm]
    · rw [getD_ge (by omega), List.getElem_append_right (by simp; omega),
        List.getElem_replicate]
  have hzero : ∀ n, limbsValue (List.replicate n 0) = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, limbsValue, ih]
  rw [hdrop, limbsValue_append, hzero, mul_zero, add_zero]
  clear hdrop hs hl
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp [limbsValue]
    | cons a l =>
      simp only [List.drop_succ_cons, limbsValue]
      rw [ih fun w hw' => hw w (List.mem_cons_of_mem a hw'),
        show 32 * (k + 1) = 32 + 32 * k by ring, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (hw a (by simp)), zero_add]

/-- The integer that the words of `cols` hold on row `r`. -/
def colsValue (V : ℕ → ℕ → GF256) (r : ℕ) (cols : List ℕ) : ℕ :=
  limbsValue (cols.map fun c => toNat (V c r))

theorem colsValue_shift {V : ℕ → ℕ → GF256} {r r' k : ℕ} {cols : List ℕ}
    (hw : ∀ c ∈ cols, toNat (V c r) < 2 ^ 32)
    (h : ∀ p ∈ cols.zipIdx, V p.1 r' = match cols[p.2 + k]? with
      | some src => V src r
      | none => 0) :
    colsValue V r' cols = colsValue V r cols / 2 ^ (32 * k) := by
  unfold colsValue
  refine limbsValue_shift (by simpa using hw) (by simp) fun j hj => ?_
  simp only [List.length_map] at hj
  have hp : (cols[j], j) ∈ cols.zipIdx := by
    have := List.getElem_mem (l := cols.zipIdx) (n := j) (by simpa using hj)
    simpa [List.getElem_zipIdx] using this
  have hv := h _ hp
  rw [getD_lt (by simpa using hj), List.getElem_map]
  dsimp only at hv ⊢
  rw [hv]
  by_cases hjk : j + k < cols.length
  · rw [List.getElem?_eq_getElem hjk, getD_lt (by simpa using hjk), List.getElem_map]
  · rw [List.getElem?_eq_none (by omega), getD_ge (by simp; omega), toNat_zero]

theorem two_pow_of_isPowerOfTwo {m : ℕ} (h : m.isPowerOfTwo) : ∃ k, m = 2 ^ k := by
  obtain ⟨h0, hand⟩ := Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mpr h
  have hle : 2 ^ m.log2 ≤ m := Nat.log2_self_le h0
  have hlt : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
  have hbit : ∀ x, 2 ^ m.log2 ≤ x → x < 2 ^ (m.log2 + 1) → x.testBit m.log2 = true := by
    intro x h1 h2
    rw [Nat.pow_succ] at h2
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt_le (by rw [Nat.one_mul]; exact h1)
      (by rw [Nat.succ_mul, Nat.one_mul]; omega)]
    rfl
  refine ⟨m.log2, Nat.le_antisymm (Nat.not_lt.mp fun hgt => ?_) hle⟩
  have := congrArg (fun x => x.testBit m.log2) hand
  simp only [Nat.testBit_and, hbit m hle hlt, hbit (m - 1) (by omega) (by omega),
    Nat.zero_testBit] at this
  exact Bool.noConfusion this

/-! ## Products as powers -/

theorem prod_map_pow {α : Type*} (x : GF256) (e : α → ℕ) :
    ∀ l : List α, (l.map fun a => x ^ e a).prod = x ^ (l.map e).sum
  | [] => by simp
  | a :: l => by simp [prod_map_pow x e l, pow_add]

theorem prod_flatMap_eval {α : Type*} (f : α → List Item) :
    ∀ l : List α, ((l.flatMap f).map (Item.eval read)).prod =
      (l.map fun a => ((f a).map (Item.eval read)).prod).prod
  | [] => by simp
  | a :: l => by simp [prod_flatMap_eval f l]

theorem sum_takeWhile_zipIdx {α : Type*} {p : α × ℕ → Bool} {m col : ℕ}
    (hp : ∀ x, p x = decide (m * x.2 ≤ col)) (f : α × ℕ → ℕ) (h : ℕ → ℕ) :
    ∀ (l : List α) (k : ℕ), (∀ x ∈ l.zipIdx k, f x = h x.2) →
      (((l.zipIdx k).takeWhile p).map f).sum =
        ∑ i ∈ Finset.range l.length, if m * (k + i) ≤ col then h (k + i) else 0
  | [], _, _ => by simp
  | a :: l, k, hf => by
    have hrest : ∀ x ∈ l.zipIdx (k + 1), f x = h x.2 :=
      fun x hx => hf x (by simp only [List.zipIdx_cons, List.mem_cons]; exact Or.inr hx)
    have ha : f (a, k) = h k := hf (a, k) (by simp)
    rw [List.zipIdx_cons, List.length_cons, Finset.sum_range_succ']
    by_cases hk : m * k ≤ col
    · rw [List.takeWhile_cons_of_pos (by rw [hp]; simpa using hk), List.map_cons, List.sum_cons,
        sum_takeWhile_zipIdx hp f h l (k + 1) hrest, ha, add_zero, ite_eq_left hk, add_comm]
      refine congrArg (· + h k) (Finset.sum_congr rfl fun i _ => ?_)
      rw [show k + 1 + i = k + (i + 1) by omega]
    · rw [List.takeWhile_cons_of_neg (by rw [hp]; simpa using hk), List.map_nil, List.sum_nil,
        add_zero, ite_eq_right hk, add_zero]
      exact (Finset.sum_eq_zero fun i _ =>
        ite_eq_right fun h' => hk (le_trans (Nat.mul_le_mul_left m (by omega)) h')).symm

theorem prod_flatMap_takeWhile {α : Type*} (x : GF256) {p : α × ℕ → Bool} {m col : ℕ}
    (hp : ∀ y, p y = decide (m * y.2 ≤ col)) (l : List α) (F : α × ℕ → List Item) (h : ℕ → ℕ)
    (hF : ∀ y ∈ l.zipIdx, ((F y).map (Item.eval read)).prod = x ^ h y.2) :
    ((((l.zipIdx.takeWhile p).flatMap F).map (Item.eval read))).prod =
      x ^ ∑ i ∈ Finset.range l.length, if m * i ≤ col then h i else 0 := by
  rw [prod_flatMap_eval,
    List.map_congr_left fun y hy => hF y ((List.takeWhile_sublist p).subset hy), prod_map_pow,
    sum_takeWhile_zipIdx hp (fun y => h y.2) h l 0 fun _ _ => rfl]
  simp only [zero_add]

theorem prod_cellFactors (w : Words) (start n : ℕ) {x : GF256} {cells : List Cell}
    (hb : ∀ s < n, IsBit ((here (w.bit (start + s))).eval read))
    (hc : ∀ s < n, (cells.getD s (here 0)).eval read = x ^ 2 ^ s) :
    (((List.range n).map fun s =>
        Item.factor ⟨here (w.bit (start + s)), .cell (cells.getD s (here 0))⟩).map
      (Item.eval read)).prod = x ^ spell (fun t => (here (w.bit t)).eval read) start n := by
  rw [List.map_map, spell, ← prod_pow_two_pow]
  refine congrArg List.prod (List.map_congr_left fun s hs => ?_)
  have hs := List.mem_range.mp hs
  simp only [Function.comp_apply]
  rw [Item.eval_cellFactor read (hb s hs), hc s hs]

theorem prod_bitFactors (w : Words) (start n : ℕ) {x : GF256} (bases : ℕ → ℕ)
    (hb : ∀ s < n, IsBit ((here (w.bit (start + s))).eval read))
    (hbase : ∀ s < n, bases s < 2 ^ 128) (hx : ∀ s < n, (ofNat (bases s) : GF256) = x ^ 2 ^ s) :
    (((List.range n).map fun s => bitFactor (here (w.bit (start + s))) (bases s)).map
      (Item.eval read)).prod = x ^ spell (fun t => (here (w.bit t)).eval read) start n := by
  rw [List.map_map, spell, ← prod_pow_two_pow]
  refine congrArg List.prod (List.map_congr_left fun s hs => ?_)
  have hs := List.mem_range.mp hs
  simp only [Function.comp_apply]
  rw [Item.eval_bitFactor read (hb s hs) (hbase s hs), hx s hs]

/-! ## Limbs of the modulus -/

/-- G^(−limb) on its coordinates, the product of G^(−2^t) over the bits of the limb that are set. -/
def limbInverse (limb : ℕ) : ℕ :=
  ((List.range groupBits).filter fun t => limb.testBit t).foldl
    (fun acc t => mul128 acc (npow2.getD t 0)) 1

theorem foldl_npow2_lt : ∀ (l : List ℕ) {acc : ℕ}, acc < 2 ^ 128 →
    l.foldl (fun acc t => mul128 acc (npow2.getD t 0)) acc < 2 ^ 128
  | [], _, hacc => hacc
  | _ :: l, _, hacc => foldl_npow2_lt l (mul128_lt hacc npow2_lt)

theorem ofNat_foldl_npow2 : ∀ (l : List ℕ) {acc : ℕ}, acc < 2 ^ 128 → (∀ t ∈ l, t < 128) →
    (ofNat (l.foldl (fun acc t => mul128 acc (npow2.getD t 0)) acc) : GF256) =
      ofNat acc * generator256⁻¹ ^ (l.map (2 ^ ·)).sum
  | [], acc, _, _ => by simp
  | t :: l, acc, hacc, hl => by
    rw [List.foldl_cons, ofNat_foldl_npow2 l (mul128_lt hacc npow2_lt)
        fun u hu => hl u (List.mem_cons_of_mem t hu),
      ofNat_mul128 hacc npow2_lt, ofNat_npow2 (hl t List.mem_cons_self), ← inv_pow,
      List.map_cons, List.sum_cons, pow_add, mul_assoc]

theorem sum_filter_testBit (M : ℕ) : ∀ n,
    (((List.range n).filter fun t => M.testBit t).map (2 ^ ·)).sum = M % 2 ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    have hbit := Nat.toNat_testBit M n
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append,
      sum_filter_testBit M n, Nat.mod_pow_succ]
    by_cases h : M.testBit n
    · rw [h] at hbit
      simp [h, ← hbit]
    · rw [Bool.not_eq_true] at h
      rw [h] at hbit
      simp [h, ← hbit]

theorem limbInverse_lt (limb : ℕ) : limbInverse limb < 2 ^ 128 :=
  foldl_npow2_lt _ (by norm_num)

theorem ofNat_limbInverse {m : ℕ} (hm : m < 2 ^ 128) :
    (ofNat (limbInverse m) : GF256) = generator256⁻¹ ^ m := by
  rw [limbInverse, ofNat_foldl_npow2 _ (by norm_num) fun t ht => by
      simpa [groupBits] using (List.mem_filter.mp ht).1,
    ofNat_one, one_mul, groupBits, sum_filter_testBit, Nat.mod_eq_of_lt hm]

/-! ## Factors of one column -/

theorem singleItems_eq (g : Geometry) (c : SingleCols) (frob : List (List Cell)) (col : ℕ) :
    singleItems g (Consts.new g) c frob col =
      ((frob.zipIdx.takeWhile fun y => decide (g.limbDigits * y.2 ≤ col)).flatMap fun y =>
        if col - g.limbDigits * y.2 < g.yDigits then
          (List.range (g.yDigitBits (col - g.limbDigits * y.2))).map fun s =>
            Item.factor ⟨here (c.y.bit (g.digit * (col - g.limbDigits * y.2) + s)),
              .cell (y.1.getD s (here 0))⟩
        else []) ++
      (match c.reduction with
        | some red => ((Consts.new g).fixedSteps.zipIdx.takeWhile fun y =>
            decide (g.limbDigits * y.2 ≤ col)).flatMap fun y =>
              if col - g.limbDigits * y.2 < g.qDigits ∧ y.1 ≠ [] then
                (List.range (g.qDigitBits (col - g.limbDigits * y.2))).map fun s =>
                  Item.factor ⟨here (red.q.bit (g.digit * (col - g.limbDigits * y.2) + s)),
                    .const (y.1.getD s 0)⟩
              else []
        | none => []) ++
      (if col < g.rDigits then
        (List.range (g.rDigitBits col)).map fun s =>
          bitFactor (here (c.r.bit (g.digit * col + s))) (npow2.getD s 0)
      else []) := rfl

theorem prod_yItems (g : Geometry) (c : SingleCols) (frob : List (List Cell)) (col : ℕ)
    (xl : ℕ → ℕ) (hyd : ∀ j, g.yDigitBits j ≤ g.digit)
    (hyb : ∀ j < g.yDigits, ∀ s < g.yDigitBits j,
      IsBit ((here (c.y.bit (g.digit * j + s))).eval read))
    (hfrob : ∀ y ∈ frob.zipIdx, ∀ s < g.digit,
      (y.1.getD s (here 0)).eval read = (generator256 ^ xl y.2) ^ 2 ^ s) :
    (((frob.zipIdx.takeWhile fun y => decide (g.limbDigits * y.2 ≤ col)).flatMap fun y =>
        if col - g.limbDigits * y.2 < g.yDigits then
          (List.range (g.yDigitBits (col - g.limbDigits * y.2))).map fun s =>
            Item.factor ⟨here (c.y.bit (g.digit * (col - g.limbDigits * y.2) + s)),
              .cell (y.1.getD s (here 0))⟩
        else []).map (Item.eval read)).prod =
      generator256 ^ ∑ i ∈ Finset.range frob.length, if g.limbDigits * i ≤ col then
        (if col - g.limbDigits * i < g.yDigits then
          xl i * spell (fun t => (here (c.y.bit t)).eval read) (g.digit * (col - g.limbDigits * i))
            (g.yDigitBits (col - g.limbDigits * i))
        else 0) else 0 := by
  refine prod_flatMap_takeWhile read _ (fun _ => rfl) frob _ _ fun y hy => ?_
  by_cases hj : col - g.limbDigits * y.2 < g.yDigits
  · rw [ite_eq_left hj, ite_eq_left hj, prod_cellFactors read c.y _ _ (fun s hs => hyb _ hj s hs)
      (fun s hs => hfrob y hy s (lt_of_lt_of_le hs (hyd _))), ← pow_mul]
  · rw [ite_eq_right hj, ite_eq_right hj, List.map_nil, List.prod_nil, pow_zero]

theorem fixedSteps_getElem (g : Geometry) {i : ℕ} (h : i < (Consts.new g).fixedSteps.length) :
    ∃ hi : i < g.modulusLimbs.length, (Consts.new g).fixedSteps[i] =
      if g.modulusLimbs[i] = 0 then [] else
        (List.range g.digit).map fun s => frobenius (limbInverse g.modulusLimbs[i]) s ^^^ 1 :=
  ⟨by simpa [Consts.new] using h, by simp [Consts.new, limbInverse]⟩

theorem prod_qItems (g : Geometry) (q : Words) (col : ℕ) (hd : 0 < g.digit)
    (hd128 : g.digit ≤ 128) (hqd : ∀ j, g.qDigitBits j ≤ g.digit)
    (hqb : ∀ j < g.qDigits, ∀ s < g.qDigitBits j,
      IsBit ((here (q.bit (g.digit * j + s))).eval read))
    (hml : ∀ m ∈ g.modulusLimbs, m < 2 ^ 128) :
    ((((Consts.new g).fixedSteps.zipIdx.takeWhile fun y =>
        decide (g.limbDigits * y.2 ≤ col)).flatMap fun y =>
          if col - g.limbDigits * y.2 < g.qDigits ∧ y.1 ≠ [] then
            (List.range (g.qDigitBits (col - g.limbDigits * y.2))).map fun s =>
              Item.factor ⟨here (q.bit (g.digit * (col - g.limbDigits * y.2) + s)),
                .const (y.1.getD s 0)⟩
          else []).map (Item.eval read)).prod =
      generator256⁻¹ ^ ∑ i ∈ Finset.range (Consts.new g).fixedSteps.length,
        if g.limbDigits * i ≤ col then
          (if col - g.limbDigits * i < g.qDigits then
            g.modulusLimbs.getD i 0 * spell (fun t => (here (q.bit t)).eval read)
              (g.digit * (col - g.limbDigits * i)) (g.qDigitBits (col - g.limbDigits * i))
          else 0) else 0 := by
  refine prod_flatMap_takeWhile read _ (fun _ => rfl) _ _ _ fun y hy => ?_
  obtain ⟨-, hlt, hy1⟩ := List.mem_zipIdx hy
  simp only [Nat.sub_zero] at hy1
  obtain ⟨hi, hsteps⟩ := fixedSteps_getElem g (i := y.2) (by omega)
  have hml' : g.modulusLimbs.getD y.2 0 = g.modulusLimbs[y.2] := getD_lt hi
  rw [hy1, hsteps, hml']
  by_cases hj : col - g.limbDigits * y.2 < g.qDigits
  · rw [ite_eq_left hj]
    by_cases hm : g.modulusLimbs[y.2] = 0
    · rw [ite_eq_left hm, hm, zero_mul, pow_zero]
      simp
    · rw [ite_eq_right hm, ite_eq_left ⟨hj, by simp; omega⟩]
      have hm128 := hml _ (List.getElem_mem hi)
      have hfactors : ∀ s ∈ List.range (g.qDigitBits (col - g.limbDigits * y.2)),
          Item.factor ⟨here (q.bit (g.digit * (col - g.limbDigits * y.2) + s)),
            .const (((List.range g.digit).map fun s =>
              frobenius (limbInverse g.modulusLimbs[y.2]) s ^^^ 1).getD s 0)⟩ =
          bitFactor (here (q.bit (g.digit * (col - g.limbDigits * y.2) + s)))
            (frobenius (limbInverse g.modulusLimbs[y.2]) s) := by
        intro s hs
        have hs := lt_of_lt_of_le (List.mem_range.mp hs) (hqd _)
        rw [getD_lt (by simpa using hs), List.getElem_map, List.getElem_range]
        rfl
      rw [List.map_congr_left hfactors, prod_bitFactors read q _ _ _ (fun s hs => hqb _ hj s hs)
        (fun _ _ => frobenius_lt (limbInverse_lt _) _) (x := generator256⁻¹ ^ g.modulusLimbs[y.2])
        fun s hs => by
          rw [ofNat_frobenius (limbInverse_lt _), ofNat_limbInverse hm128,
            Nat.mod_eq_of_lt (by have := hqd (col - g.limbDigits * y.2); omega)],
        ← pow_mul]
  · rw [ite_eq_right hj, ite_eq_right fun h => hj h.1, List.map_nil, List.prod_nil, pow_zero]

theorem prod_rItems (g : Geometry) (c : SingleCols) (col : ℕ) (hrd : g.rDigitBits col ≤ 128)
    (hrb : ∀ s < g.rDigitBits col, IsBit ((here (c.r.bit (g.digit * col + s))).eval read)) :
    ((if col < g.rDigits then
        (List.range (g.rDigitBits col)).map fun s =>
          bitFactor (here (c.r.bit (g.digit * col + s))) (npow2.getD s 0)
      else []).map (Item.eval read)).prod =
      generator256⁻¹ ^ if col < g.rDigits then
        spell (fun t => (here (c.r.bit t)).eval read) (g.digit * col) (g.rDigitBits col)
      else 0 := by
  by_cases hc : col < g.rDigits
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact prod_bitFactors read c.r _ _ _ hrb (fun _ _ => npow2_lt) fun s hs => by
      rw [ofNat_npow2 (by omega), inv_pow]
  · rw [ite_eq_right hc, ite_eq_right hc, List.map_nil, List.prod_nil, pow_zero]

/-! ## Columns over the integers -/

theorem cancel_two {K : Type*} [Field K] {x y z u w : K} (hu : u ≠ 0) (hw : w ≠ 0) :
    x * (y * u⁻¹) * (z * w⁻¹) * (u * w) = x * y * z := by
  field_simp

theorem cancel_inv {K : Type*} [Field K] {a b c : K} (hb : b ≠ 0) (hc : c ≠ 0)
    (h : b = a * (b * c⁻¹)) : a = c := by
  have h1 : a * c⁻¹ * b = 1 * b := by
    rw [one_mul]
    nth_rw 2 [h]
    ring
  exact (mul_inv_eq_one₀ hc).mp (mul_right_cancel₀ hb h1)

theorem exp_balance {a b c d e f : ℕ}
    (h : generator256 ^ a = generator256 ^ b * (generator256 ^ e * (generator256 ^ f)⁻¹) *
      (generator256 ^ c * generator256⁻¹ ^ d)) :
    generator256 ^ (a + f + d) = generator256 ^ (b + e + c) := by
  rw [pow_add generator256 (a + f) d, pow_add generator256 a f, mul_assoc, h, inv_pow,
    cancel_two (pow_ne_zero f generator256_ne_zero) (pow_ne_zero d generator256_ne_zero),
    pow_add generator256 (b + e) c, pow_add generator256 b e]

/-- Below the bound of `boundCarries`, each column relation between powers of G holds over ℕ. -/
theorem column_nat {cb d cin cout A B a b : ℕ} (hcb : 1 ≤ cb) (hcbd : cb + d ≤ 127)
    (hcin : cin < 2 ^ cb) (hcout : cout < 2 ^ cb) (hA : A ≤ a) (hB : B ≤ b)
    (hab : max a b + 2 ^ (cb - 1) * (2 ^ d + 1) < 2 ^ 127)
    (h : generator256 ^ (2 ^ d * cout + 2 ^ (cb - 1) + B) =
      generator256 ^ (cin + 2 ^ (cb - 1 + d) + A)) :
    2 ^ d * cout + 2 ^ (cb - 1) + B = cin + 2 ^ (cb - 1 + d) + A := by
  have hP : 2 ^ cb = 2 * 2 ^ (cb - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hT : 2 ^ (cb - 1 + d) = 2 ^ (cb - 1) * 2 ^ d := pow_add _ _ _
  have hreach : 2 ^ (cb - 1) * (2 ^ d + 1) = 2 ^ (cb - 1 + d) + 2 ^ (cb - 1) := by
    rw [hT]
    ring
  have hTQ : 2 * 2 ^ (cb - 1 + d) ≤ 2 ^ 127 := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPQ : 2 * 2 ^ (cb - 1) ≤ 2 ^ 127 := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hX : 2 ^ d * cout + 2 ^ d ≤ 2 * 2 ^ (cb - 1 + d) :=
    calc 2 ^ d * cout + 2 ^ d = 2 ^ d * (cout + 1) := by ring
      _ ≤ 2 ^ d * 2 ^ cb := Nat.mul_le_mul_left _ hcout
      _ = 2 * 2 ^ (cb - 1 + d) := by rw [hP, hT]; ring
  have ha := le_max_left a b
  have hb := le_max_right a b
  rw [hreach] at hab
  exact exp_eq (by rw [groupOrder]; omega) (by rw [groupOrder]; omega) h

/-- The sum of `u i · v j` over `i` below `n` and `j` below `D` with `L·i + j = col`. -/
def colSum (L col n D : ℕ) (u v : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n,
    if L * i ≤ col then (if col - L * i < D then u i * v (col - L * i) else 0) else 0

/-- Digit `j` of q in a one-row table, read from its bits, and 0 when the table does not reduce. -/
def qDigit (g : Geometry) (c : SingleCols) (j : ℕ) : ℕ :=
  match c.reduction with
  | some red => spell (fun t => (here (red.q.bit t)).eval read) (g.digit * j) (g.qDigitBits j)
  | none => 0

theorem qDigit_lt (g : Geometry) (c : SingleCols) {j : ℕ}
    (hb : ∀ red, c.reduction = some red → ∀ s < g.qDigitBits j,
      IsBit ((here (red.q.bit (g.digit * j + s))).eval read)) :
    qDigit read g c j < 2 ^ g.qDigitBits j := by
  unfold qDigit
  cases hc : c.reduction with
  | some red => exact spell_lt _ (hb red hc)
  | none => positivity

/-- Column `col` multiplies to G^(xy sum) over G raised to its Mq sum plus its digit of r. -/
theorem prod_singleItems (g : Geometry) (c : SingleCols) (frob : List (List Cell)) (col : ℕ)
    (xl : ℕ → ℕ) (hd : 0 < g.digit) (hd128 : g.digit ≤ 128)
    (hyd : ∀ j, g.yDigitBits j ≤ g.digit) (hqd : ∀ j, g.qDigitBits j ≤ g.digit)
    (hrd : g.rDigitBits col ≤ 128)
    (hyb : ∀ j < g.yDigits, ∀ s < g.yDigitBits j,
      IsBit ((here (c.y.bit (g.digit * j + s))).eval read))
    (hqb : ∀ red, c.reduction = some red → ∀ j < g.qDigits, ∀ s < g.qDigitBits j,
      IsBit ((here (red.q.bit (g.digit * j + s))).eval read))
    (hrb : ∀ s < g.rDigitBits col, IsBit ((here (c.r.bit (g.digit * col + s))).eval read))
    (hml : ∀ m ∈ g.modulusLimbs, m < 2 ^ 128)
    (hfrob : ∀ y ∈ frob.zipIdx, ∀ s < g.digit,
      (y.1.getD s (here 0)).eval read = (generator256 ^ xl y.2) ^ 2 ^ s) :
    ((singleItems g (Consts.new g) c frob col).map (Item.eval read)).prod =
      generator256 ^ colSum g.limbDigits col frob.length g.yDigits xl
          (fun j => spell (fun t => (here (c.y.bit t)).eval read) (g.digit * j) (g.yDigitBits j)) *
        generator256⁻¹ ^ (colSum g.limbDigits col (Consts.new g).fixedSteps.length g.qDigits
            (fun i => g.modulusLimbs.getD i 0) (qDigit read g c) +
          if col < g.rDigits then
            spell (fun t => (here (c.r.bit t)).eval read) (g.digit * col) (g.rDigitBits col)
          else 0) := by
  rw [singleItems_eq, List.map_append, List.map_append, List.prod_append, List.prod_append,
    prod_yItems read g c frob col xl hyd hyb hfrob, prod_rItems read g c col hrd hrb]
  unfold qDigit
  cases hc : c.reduction with
  | some red =>
    rw [prod_qItems read g red.q col hd hd128 hqd (hqb red hc) hml, mul_assoc, ← pow_add]
    simp only [colSum]
  | none => simp [colSum]

theorem sum_shifted (d L i C D u : ℕ) (v : ℕ → ℕ) (h : L * i + D ≤ C) :
    ∑ col ∈ Finset.range C, 2 ^ (d * col) *
        (if L * i ≤ col then (if col - L * i < D then u * v (col - L * i) else 0) else 0) =
      ∑ j ∈ Finset.range D, 2 ^ (d * (L * i + j)) * (u * v j) := by
  obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∀ x ∈ Finset.range (L * i), 2 ^ (d * x) *
      (if L * i ≤ x then (if x - L * i < D then u * v (x - L * i) else 0) else 0) = 0 :=
    fun x hx => by rw [ite_eq_right (by simp at hx; omega), mul_zero]
  have h3 : ∀ x ∈ Finset.range rest, 2 ^ (d * (L * i + D + x)) *
      (if L * i ≤ L * i + D + x then
        (if L * i + D + x - L * i < D then u * v (L * i + D + x - L * i) else 0) else 0) = 0 :=
    fun x _ => by rw [ite_eq_left (by omega), ite_eq_right (by omega), mul_zero]
  rw [Finset.sum_eq_zero h1, Finset.sum_eq_zero h3, zero_add, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ite_eq_left (by omega), ite_eq_left (by simp at hj; omega), Nat.add_sub_cancel_left]

/-- Weighted by 2^(d·col), the column sums add up to the product of the two weighted operands. -/
theorem sum_colSum (d L C n D : ℕ) (u v : ℕ → ℕ) (hC : ∀ i < n, u i ≠ 0 → L * i + D ≤ C) :
    ∑ col ∈ Finset.range C, 2 ^ (d * col) * colSum L col n D u v =
      (∑ i ∈ Finset.range n, 2 ^ (d * L * i) * u i) *
        ∑ j ∈ Finset.range D, 2 ^ (d * j) * v j := by
  rw [Finset.sum_mul]
  simp only [colSum, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hu : u i = 0
  · simp [hu]
  · rw [sum_shifted d L i C D (u i) v (hC i (Finset.mem_range.mp hi) hu)]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- Column relations whose carries start and end at `P` add up to X·Y = M·Q + R. -/
theorem sum_relations {d L C P nx ny nm nq nr : ℕ} {cin x y m q r : ℕ → ℕ}
    (h0 : cin 0 = P) (hC : cin C = P)
    (hx : ∀ i < nx, x i ≠ 0 → L * i + ny ≤ C) (hm : ∀ i < nm, m i ≠ 0 → L * i + nq ≤ C)
    (hr : nr ≤ C)
    (hcol : ∀ col < C, 2 ^ d * cin (col + 1) + P +
        (colSum L col nm nq m q + if col < nr then r col else 0) =
      cin col + 2 ^ d * P + colSum L col nx ny x y) :
    (∑ i ∈ Finset.range nx, 2 ^ (d * L * i) * x i) * ∑ j ∈ Finset.range ny, 2 ^ (d * j) * y j =
      (∑ i ∈ Finset.range nm, 2 ^ (d * L * i) * m i) *
          ∑ j ∈ Finset.range nq, 2 ^ (d * j) * q j +
        ∑ j ∈ Finset.range nr, 2 ^ (d * j) * r j := by
  have h := telescope d (fun k => (cin k : ℤ) - P) (fun k => (colSum L k nx ny x y : ℤ))
    (fun k => ((colSum L k nm nq m q + if k < nr then r k else 0 : ℕ) : ℤ)) C fun k hk => by
      have hz := congrArg (fun n : ℕ => (n : ℤ)) (hcol k hk)
      push_cast at hz ⊢
      linear_combination -hz
  simp only [h0, hC, sub_self, mul_zero, add_zero, sub_zero] at h
  have hsum : ∑ col ∈ Finset.range C, 2 ^ (d * col) * colSum L col nx ny x y =
      ∑ col ∈ Finset.range C, 2 ^ (d * col) *
        (colSum L col nm nq m q + if col < nr then r col else 0) := by
    exact_mod_cast h
  have hR : ∑ col ∈ Finset.range C, 2 ^ (d * col) * (if col < nr then r col else 0) =
      ∑ j ∈ Finset.range nr, 2 ^ (d * j) * r j := by
    obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le hr
    have hz : ∑ k ∈ Finset.range rest,
        2 ^ (d * (nr + k)) * (if nr + k < nr then r (nr + k) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [ite_eq_right (by omega), mul_zero]
    rw [Finset.sum_range_add, hz, add_zero]
    exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_left (Finset.mem_range.mp hk)]
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  rwa [sum_colSum d L C nx ny x y hx, sum_colSum d L C nm nq m q hm, hR] at hsum

theorem colSum_succ (L col n D : ℕ) (u v : ℕ → ℕ) :
    colSum L col (n + 1) D u v = colSum L col n D u v +
      if L * n ≤ col then (if col - L * n < D then u n * v (col - L * n) else 0) else 0 := by
  simp only [colSum, Finset.sum_range_succ]

theorem colSum_eq_zero {L col n D : ℕ} {u v : ℕ → ℕ}
    (h : ∀ i < n, L * i ≤ col → D ≤ col - L * i) : colSum L col n D u v = 0 :=
  Finset.sum_eq_zero fun i hi => by
    have hi := Finset.mem_range.mp hi
    split_ifs with h₁ h₂
    · exact absurd h₂ (not_lt.mpr (h i hi h₁))
    · rfl
    · rfl

theorem colSum_stable {L col n D : ℕ} {u v : ℕ → ℕ} : ∀ k,
    (∀ i, n ≤ i → i < n + k → col < L * i) → colSum L col (n + k) D u v = colSum L col n D u v
  | 0, _ => rfl
  | k + 1, h => by
    rw [← Nat.add_assoc, colSum_succ, colSum_stable k fun i h1 h2 => h i h1 (by omega),
      ite_eq_right (not_le.mpr (h _ (by omega) (by omega))), add_zero]

/-! ## Digits and borrows -/

theorem sum_digits (W p : ℕ) : ∀ n,
    ∑ i ∈ Finset.range n, 2 ^ (p * i) * (W / 2 ^ (p * i) % 2 ^ p) = W % 2 ^ (p * n)
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_digits W p n, Nat.mul_succ, pow_add, Nat.mod_mul]

theorem piece_eq (W T a p : ℕ) :
    W / 2 ^ a % 2 ^ min (T - a) p = W % 2 ^ T / 2 ^ a % 2 ^ p := by
  rcases Nat.lt_or_ge T a with hTa | haT
  · have h0 : W % 2 ^ T / 2 ^ a = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le
      (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hTa.le))
    rw [h0, Nat.zero_mod, show T - a = 0 by omega, Nat.zero_min, pow_zero, Nat.mod_one]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le haT
    rw [Nat.add_sub_cancel_left, pow_add, Nat.mod_mul_right_div_self]
    rcases Nat.le_total k p with hk | hk
    · rw [min_eq_left hk, Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
        (Nat.pow_le_pow_right (by norm_num) hk))]
    · rw [min_eq_right hk, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]

/-- Pieces of `p` bits, the last cut at bit `T`, add back up to the integer's bits below `T`. -/
theorem sum_pieces (W : ℕ) {T p n : ℕ} (hT : T ≤ p * n) :
    ∑ i ∈ Finset.range n, 2 ^ (p * i) * (W / 2 ^ (p * i) % 2 ^ present T p i) = W % 2 ^ T := by
  simp only [present, piece_eq W T]
  rw [sum_digits, Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by norm_num) hT))]

theorem present_le {T p j : ℕ} (hp : 0 < p) (hj : j < (T + p - 1) / p) :
    p * j + present T p j ≤ T := by
  have h := (Nat.le_div_iff_mul_le hp).mp hj
  rw [Nat.succ_mul, mul_comm] at h
  unfold present
  omega

theorem le_cover {T p : ℕ} (hp : 0 < p) : T ≤ p * ((T + p - 1) / p) := by
  have h1 := Nat.div_add_mod (T + p - 1) p
  have h2 := Nat.mod_lt (T + p - 1) hp
  omega

/-- Digits of `p` bits spelled from the bits of `W` below bit `T` rebuild `W` mod 2^T. -/
theorem sum_spell {b : ℕ → GF256} {W bound : ℕ}
    (hb : ∀ i < bound, toNat (b i) = (W.testBit i).toNat) {T p n : ℕ} (hT : T ≤ bound)
    (hn : T ≤ p * n) :
    ∑ i ∈ Finset.range n, 2 ^ (p * i) * spell b (p * i) (present T p i) = W % 2 ^ T := by
  rw [← sum_pieces W hn]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p * i ≤ T
  · rw [spell_eq hb _ _ (by unfold present; omega)]
  · rw [show present T p i = 0 by unfold present; omega]
    simp [spell, Nat.mod_one]

theorem digit_lt {W T p i : ℕ} (hW : W < 2 ^ T) :
    W / 2 ^ (p * i) % 2 ^ p < 2 ^ present T p i := by
  unfold present
  by_cases hi : p * i ≤ T
  · have h1 : W / 2 ^ (p * i) < 2 ^ (T - p * i) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hi]
      exact hW
    rcases le_total (T - p * i) p with h | h
    · rw [min_eq_left h]
      exact lt_of_le_of_lt (Nat.mod_le _ _) h1
    · rw [min_eq_right h]
      exact Nat.mod_lt _ (by positivity)
  · rw [show T - p * i = 0 by omega, Nat.zero_min, pow_zero, Nat.div_eq_of_lt
      (lt_of_lt_of_le hW (Nat.pow_le_pow_right (by norm_num) (by omega))), Nat.zero_mod]
    exact Nat.one_pos

theorem length_decrement : ∀ (ws : List ℕ) (b : ℕ), (decrement ws b).length = ws.length
  | [], _ => rfl
  | w :: ws, b => by
    unfold decrement
    split_ifs <;> simp [length_decrement ws]

theorem decrement_lt : ∀ (ws : List ℕ) (b : ℕ), (∀ w ∈ ws, w < 2 ^ 32) →
    ∀ w ∈ decrement ws b, w < 2 ^ 32
  | [], _, _ => by simp [decrement]
  | w :: ws, b, h => by
    have hw := h w List.mem_cons_self
    have hrest := fun b => decrement_lt ws b fun x hx => h x (List.mem_cons_of_mem w hx)
    unfold decrement
    split_ifs
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by omega, hrest 0⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by omega, hrest 1⟩

/-- `decrement` takes a borrow of one or none off the integer its words hold. -/
theorem limbsValue_decrement : ∀ (ws : List ℕ) {b : ℕ}, b ≤ 1 → b ≤ limbsValue ws →
    (∀ w ∈ ws, w < 2 ^ 32) → limbsValue (decrement ws b) = limbsValue ws - b
  | [], b, _, hb, _ => by simp_all [decrement, limbsValue]
  | w :: ws, b, h1, hb, hw => by
    have hw0 := hw w List.mem_cons_self
    have hrest := fun {b : ℕ} (h1 : b ≤ 1) (hb : b ≤ limbsValue ws) =>
      limbsValue_decrement ws h1 hb fun x hx => hw x (List.mem_cons_of_mem w hx)
    unfold decrement
    split_ifs with hbw
    · rw [limbsValue, limbsValue, hrest (by omega) (Nat.zero_le _)]
      omega
    · rw [limbsValue] at hb
      have hpos : 1 ≤ limbsValue ws := by
        by_contra hz
        rw [Nat.lt_one_iff.mp (not_le.mp hz)] at hb
        omega
      rw [limbsValue, limbsValue, hrest le_rfl hpos]
      have : 2 ^ 32 * (limbsValue ws - 1) = 2 ^ 32 * limbsValue ws - 2 ^ 32 := by
        rw [Nat.mul_sub_one]
      omega

theorem sum_testBit (W : ℕ) (n : ℕ) :
    ∑ t ∈ Finset.range n, 2 ^ t * (W.testBit t).toNat = W % 2 ^ n := by
  have := sum_digits W 1 n
  simp only [one_mul, pow_one] at this
  rw [← this]
  exact Finset.sum_congr rfl fun t _ => by rw [Nat.toNat_testBit]

theorem borrow_bit {o w r : GF256} {a : Bool} (hr : IsBit r) (hw : IsBit w)
    (h : o + w = (ofNat (if a then 0 else 1) + w) * (r + w)) :
    toNat r + toNat w ≤ a.toNat + 2 * toNat o := by
  have ho : o = borrowOut (if a then 1 else 0 : GF256) r (some w) := by
    have h' : o = (ofNat (if a then 0 else 1) + w) * (r + w) + w := by
      rw [← h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [h', borrowOut]
    cases a <;> simp [ofNat_zero, ofNat_one, CharTwo.add_self_eq_zero]
  have hstep := (borrow_step (a := if a then 1 else 0) (by cases a <;> simp [IsBit]) hr
    (win := some w) hw).2
  rw [← ho, inVal_some] at hstep
  cases a <;> simpa [toNat_zero, ColumnType.toNat_one] using hstep

/-- Borrow steps that end without a borrow keep `r` at or below the minuend `a`. -/
theorem chain_le (r a bo : ℕ → ℕ) : ∀ n,
    (∀ t < n, r t + (if t = 0 then 0 else bo (t - 1)) ≤ a t + 2 * bo t) →
      ∑ t ∈ Finset.range n, 2 ^ t * r t ≤
        ∑ t ∈ Finset.range n, 2 ^ t * a t + if n = 0 then 0 else 2 ^ n * bo (n - 1)
  | 0, _ => by simp
  | n + 1, h => by
    have ih := chain_le r a bo n fun t ht => h t (by omega)
    have hn := Nat.mul_le_mul_left (2 ^ n) (h n (by omega))
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ite_eq_right (Nat.succ_ne_zero n),
      Nat.add_sub_cancel, pow_succ]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at hn ⊢
      linarith
    · rw [ite_eq_right (by omega)] at ih hn
      linarith

theorem borrow_le {b cin r m : GF256} (hb : IsBit b) (hc : IsBit cin) (hr : IsBit r)
    (hm : IsBit m) (h : b + cin = (1 + r + cin) * (m + cin)) :
    toNat r + 2 * toNat b ≤ toNat m + toNat cin + 1 := by
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hr with rfl | rfl <;>
    rcases hm with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero, toNat_zero, ColumnType.toNat_one] at h ⊢

/-- Borrow steps that start at no borrow and end in one keep `r` below `m`. -/
theorem chain_lt (r m b : ℕ → ℕ) (b0 : ℕ) : ∀ n,
    (∀ t < n, r t + 2 * b t ≤ m t + (if t = 0 then b0 else b (t - 1)) + 1) →
      ∑ t ∈ Finset.range n, 2 ^ t * r t + 2 ^ n * (if n = 0 then b0 else b (n - 1)) + 1 ≤
        ∑ t ∈ Finset.range n, 2 ^ t * m t + b0 + 2 ^ n
  | 0, _ => by simp
  | n + 1, h => by
    have ih := chain_lt r m b b0 n fun t ht => h t (by omega)
    have hn := Nat.mul_le_mul_left (2 ^ n) (h n (by omega))
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ite_eq_right (Nat.succ_ne_zero n),
      Nat.add_sub_cancel, pow_succ]
    linarith

/-! ## Column bounds -/

theorem foldlM_sums {f : ℕ × ℕ → ℕ → Option (ℕ × ℕ)} {fa fb : ℕ → ℕ}
    (hf : ∀ a b i a' b', f (a, b) i = some (a', b') → a' = a + fa i ∧ b' = b + fb i) :
    ∀ (l : List ℕ) (a0 b0 a b : ℕ), l.foldlM f (a0, b0) = some (a, b) →
      a = a0 + (l.map fa).sum ∧ b = b0 + (l.map fb).sum
  | [], a0, b0, a, b, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    simp [h.1, h.2]
  | i :: l, a0, b0, a, b, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a1, b1⟩, h1, h2⟩ := h
    obtain ⟨ha1, hb1⟩ := hf _ _ _ _ _ h1
    obtain ⟨ha, hb⟩ := foldlM_sums hf l a1 b1 a b h2
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_takeWhile_range' {p : ℕ → Bool} {m col : ℕ} (hp : ∀ i, p i = decide (m * i ≤ col))
    (f : ℕ → ℕ) : ∀ n k, (((List.range' k n).takeWhile p).map f).sum =
      ∑ i ∈ Finset.range n, if m * (k + i) ≤ col then f (k + i) else 0
  | 0, _ => by simp
  | n + 1, k => by
    rw [List.range'_succ, Finset.sum_range_succ']
    by_cases hk : m * k ≤ col
    · rw [List.takeWhile_cons_of_pos (by rw [hp]; simpa using hk), List.map_cons, List.sum_cons,
        sum_takeWhile_range' hp f n (k + 1), add_zero, ite_eq_left hk, add_comm]
      refine congrArg (· + f k) (Finset.sum_congr rfl fun i _ => ?_)
      rw [show k + 1 + i = k + (i + 1) by omega]
    · rw [List.takeWhile_cons_of_neg (by rw [hp]; simpa using hk), List.map_nil, List.sum_nil,
        add_zero, ite_eq_right hk, add_zero]
      exact (Finset.sum_eq_zero fun i _ =>
        ite_eq_right fun h' => hk (le_trans (Nat.mul_le_mul_left m (by omega)) h')).symm

/-- The sides `columnSides` returns are the column sums of the largest limbs and digits. -/
theorem columnSides_eq {g : Geometry} {k a b : ℕ} (h : g.columnSides k = some (a, b)) :
    a = colSum g.limbDigits k g.limbs g.yDigits (fun i => mask (g.limbBits i))
        (fun j => mask (g.yDigitBits j)) ∧
      b = mask (g.rDigitBits k) + colSum g.limbDigits k g.limbs g.qDigits g.modulusLimbMax
        (fun j => mask (g.qDigitBits j)) := by
  unfold Geometry.columnSides at h
  obtain ⟨ha, hb⟩ := foldlM_sums
    (fa := fun i => if k - g.limbDigits * i < g.yDigits then
      mask (g.limbBits i) * mask (g.yDigitBits (k - g.limbDigits * i)) else 0)
    (fb := fun i => if k - g.limbDigits * i < g.qDigits then
      g.modulusLimbMax i * mask (g.qDigitBits (k - g.limbDigits * i)) else 0)
    (fun a b i a' b' hstep => by
      by_cases hy : k - g.limbDigits * i < g.yDigits <;>
        by_cases hq : k - g.limbDigits * i < g.qDigits <;>
          simp [hy, hq, checked, Option.bind_eq_some_iff] at hstep ⊢ <;> omega) _ _ _ _ _ h
  rw [List.range_eq_range', sum_takeWhile_range' (fun _ => rfl)] at ha hb
  simp only [zero_add] at ha hb
  exact ⟨by rw [ha]; simp only [colSum], by rw [hb]; simp only [colSum]⟩

theorem colSum_le {L col n D : ℕ} {u v u' v' : ℕ → ℕ} (hu : ∀ i < n, u i ≤ u' i)
    (hv : ∀ j < D, v j ≤ v' j) : colSum L col n D u v ≤ colSum L col n D u' v' := by
  refine Finset.sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  split_ifs with h₁ h₂
  · exact Nat.mul_le_mul (hu i hi) (hv _ h₂)
  · exact le_rfl
  · exact le_rfl

theorem le_mask {x n : ℕ} (hn : n ≤ 128) (hx : x < 2 ^ n) : x ≤ mask n := by
  rw [mask, min_eq_left hn]
  omega

/-- Within the operand widths, the bound of `boundCarries` lifts each column relation to ℕ. -/
theorem sides_nat {g : Geometry} (hd : g.digit ≤ 32) (hlimb : g.limb ≤ 96)
    (hbound : g.boundCarries = some g.carryBits) {col : ℕ} (hcol : col < g.columns)
    {x y m q : ℕ → ℕ} {rd cin cout : ℕ}
    (hx : ∀ i < g.limbs, x i < 2 ^ g.limbBits i) (hy : ∀ j < g.yDigits, y j < 2 ^ g.yDigitBits j)
    (hm : ∀ i < g.limbs, m i ≤ g.modulusLimbMax i)
    (hq : ∀ j < g.qDigits, q j < 2 ^ g.qDigitBits j) (hr : rd < 2 ^ g.rDigitBits col)
    (hcin : cin < 2 ^ g.carryBits) (hcout : cout < 2 ^ g.carryBits)
    (h : generator256 ^ (2 ^ g.digit * cout) =
      generator256 ^ cin * (generator256 ^ 2 ^ (g.carryBits - 1 + g.digit) *
        (generator256 ^ 2 ^ (g.carryBits - 1))⁻¹) *
      (generator256 ^ colSum g.limbDigits col g.limbs g.yDigits x y *
        generator256⁻¹ ^ (colSum g.limbDigits col g.limbs g.qDigits m q + rd))) :
    2 ^ g.digit * cout + 2 ^ (g.carryBits - 1) +
        (colSum g.limbDigits col g.limbs g.qDigits m q + rd) =
      cin + 2 ^ g.digit * 2 ^ (g.carryBits - 1) +
        colSum g.limbDigits col g.limbs g.yDigits x y := by
  obtain ⟨hcb, hcbd, hsides⟩ := boundCarries_spec hbound
  obtain ⟨a, b, hab, hbound⟩ := hsides col hcol
  obtain ⟨ha, hb⟩ := columnSides_eq hab
  have hlb : ∀ i, g.limbBits i ≤ 128 := fun i => le_trans (Nat.min_le_right _ _) (by omega)
  have hdb : ∀ T j, present T g.digit j ≤ 128 := fun T j =>
    le_trans (Nat.min_le_right _ _) (by omega)
  have hA : colSum g.limbDigits col g.limbs g.yDigits x y ≤ a := by
    rw [ha]
    exact colSum_le (fun i hi => le_mask (hlb i) (hx i hi)) fun j hj => le_mask (hdb _ _) (hy j hj)
  have hB : colSum g.limbDigits col g.limbs g.qDigits m q + rd ≤ b := by
    rw [hb, add_comm (mask _)]
    exact Nat.add_le_add (colSum_le hm fun j hj => le_mask (hdb _ _) (hq j hj))
      (le_mask (hdb _ _) hr)
  have hnat := column_nat hcb hcbd hcin hcout hA hB hbound (exp_balance h)
  rwa [pow_add 2 (g.carryBits - 1) g.digit, mul_comm (2 ^ (g.carryBits - 1))] at hnat

/-! ## Pinned words -/

theorem toNat_one32 : toNat (1 : GF32) = 1 := by decide +kernel

theorem mul32_one {a : ℕ} (ha : a < 2 ^ 32) : mul32 a 1 = a := by
  have h := toNat_mul32 (ofNat a) 1
  rw [mul_one, toNat_ofNat (K := GF32) a ha, toNat_one32] at h
  exact h.symm

theorem mul32_zero_left {c : ℕ} (hc : c < 2 ^ 32) : mul32 0 c = 0 := by
  have h := toNat_mul32 0 (ofNat c)
  rw [zero_mul, toNat_zero, toNat_ofNat (K := GF32) c hc] at h
  exact h.symm

theorem mul64_zero_left {c : ℕ} (hc : c < 2 ^ 64) : mul64 0 c = 0 := by
  have h := toNat_mul64 0 (ofNat c)
  rw [zero_mul, toNat_zero, toNat_ofNat (K := GF64) c hc] at h
  exact h.symm

theorem mulStep_high {mul : ℕ → ℕ → ℕ} (h0 : ∀ c, mul c 0 = 0) {w t a c : ℕ} (ha : a < 2 ^ w)
    (hz : mul 0 c = 0) : mulStep mul w t a (2 ^ w * c) = 2 ^ w * mul a c := by
  simp [mulStep, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha,
    Nat.mul_div_cancel_left c (Nat.two_pow_pos w), h0, hz]

/-- A word below 2³² times the tower element at bit 32·k, k below 4, is the word 32·k bits up. -/
theorem mul128_word {a k : ℕ} (ha : a < 2 ^ 32) (hk : k < 4) :
    mul128 a (2 ^ (32 * k)) = 2 ^ (32 * k) * a := by
  have h1 : mul64 a 1 = a := by rw [mul64_low ha (by norm_num), mul32_one ha]
  have h32 : mul64 a (2 ^ 32) = 2 ^ 32 * a := by
    have h := mulStep_high (mul := mul32) mul32_zero (w := 32) (t := toNat τ32) (c := 1) ha
      (mul32_zero_left (by norm_num))
    rw [mul_one, mul32_one ha] at h
    exact h
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · rw [mul_zero, pow_zero, one_mul, mul128_low (ha.trans (by norm_num)) (by norm_num), h1]
  · rw [mul_one, mul128_low (ha.trans (by norm_num)) (by norm_num), h32]
  · have h := mulStep_high (mul := mul64) mul64_zero (w := 64) (t := toNat τ64) (c := 1)
      (ha.trans (by norm_num)) (mul64_zero_left (by norm_num))
    rw [mul_one, h1] at h
    exact h
  · have h := mulStep_high (mul := mul64) mul64_zero (w := 64) (t := toNat τ64) (c := 2 ^ 32)
      (ha.trans (by norm_num)) (mul64_zero_left (by norm_num))
    rw [h32, ← mul_assoc, ← pow_add] at h
    exact h

theorem toNat_mul_word {u : GF256} {k : ℕ} (hu : toNat u < 2 ^ 32) (hk : k < 4) :
    toNat (u * ofNat (2 ^ (32 * k))) = 2 ^ (32 * k) * toNat u := by
  have hpow : 2 ^ (32 * k) < 2 ^ 128 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlt : 2 ^ (32 * k) * toNat u < 2 ^ 256 :=
    calc 2 ^ (32 * k) * toNat u < 2 ^ (32 * k) * 2 ^ 32 :=
          Nat.mul_lt_mul_of_pos_left hu (Nat.two_pow_pos _)
      _ = 2 ^ (32 * k + 32) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h := ofNat_mul128 (hu.trans (by norm_num)) hpow
  rw [ofNat_toNat, mul128_word hu hk] at h
  rw [← h, toNat_ofNat _ (by rw [width_gf256]; exact hlt)]

theorem xor_limb {a w : ℕ} (L : ℕ) (ha : a < 2 ^ 32) :
    2 ^ w * a ^^^ 2 ^ (w + 32) * L = 2 ^ w * (a + 2 ^ 32 * L) := by
  have h1 := toNat_two_pow_mul_add_xor (w := w) (hi := a) (hi' := 2 ^ 32 * L)
    (Nat.two_pow_pos w) (Nat.two_pow_pos w)
  have h2 := toNat_two_pow_mul_add_xor (w := 32) (hi := 0) (hi' := L) ha (Nat.two_pow_pos 32)
  simp only [add_zero, mul_zero, zero_add, Nat.zero_xor, Nat.xor_zero] at h1 h2
  rw [pow_add, mul_assoc, h1, h2, add_comm]

/-- Words below 2³², each times the tower element at bit 32·i from index `k` on,
sum to the element whose coordinates are their limbs, 32·k bits up. -/
theorem toNat_packed_words {α : Type} (f : α → GF256) : ∀ (us : List α) (k : ℕ),
    (∀ u ∈ us, toNat (f u) < 2 ^ 32) → k + us.length ≤ 4 →
    toNat ((us.zipIdx k).map fun p => f p.1 * ofNat (2 ^ (32 * p.2))).sum =
      2 ^ (32 * k) * limbsValue (us.map fun u => toNat (f u))
  | [], _, _, _ => by simp [limbsValue, toNat_zero]
  | u :: us, k, hu, hk => by
    have hlen : k + 1 + us.length ≤ 4 := by simp only [List.length_cons] at hk; omega
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, limbsValue]
    rw [toNat_add, toNat_packed_words f us (k + 1)
        (fun v hv => hu v (List.mem_cons_of_mem u hv)) hlen,
      toNat_mul_word (hu u List.mem_cons_self) (by omega),
      show 32 * (k + 1) = 32 * k + 32 by ring]
    exact xor_limb _ (hu u List.mem_cons_self)

theorem limbs_zero : ∀ {l : List ℕ}, limbsValue l = 0 → ∀ a ∈ l, a = 0
  | [], _, _, ha => absurd ha List.not_mem_nil
  | b :: l, h, a, ha => by
    simp only [limbsValue] at h
    obtain ⟨hb, hl⟩ := Nat.add_eq_zero_iff.mp h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hb
    · exact limbs_zero ((Nat.mul_eq_zero.mp hl).resolve_left (by positivity)) a ha

theorem packed_words_zero {α : Type} (f : α → GF256) {us : List α}
    (hu : ∀ u ∈ us, toNat (f u) < 2 ^ 32) (hlen : us.length ≤ 4)
    (h : ((us.zipIdx 0).map fun p => f p.1 * ofNat (2 ^ (32 * p.2))).sum = 0) :
    ∀ u ∈ us, f u = 0 := by
  have ht := toNat_packed_words f us 0 hu (by omega)
  rw [h, toNat_zero, mul_zero, pow_zero, one_mul] at ht
  intro u hmem
  apply toNat_injective
  rw [toNat_zero]
  exact limbs_zero ht.symm _ (List.mem_map_of_mem hmem)

/-- The form `pin` packs is the sum of each word times the tower element at bit 32·i from `k` on. -/
theorem packed_eval : ∀ (q : List Lin) (k : ℕ) (acc : Lin), acc.constant < 2 ^ 128 →
    (∀ w ∈ q, w.constant < 2 ^ 128 ∧ ∀ t ∈ w.terms, t.2 < 2 ^ 128) → k + q.length ≤ 4 →
    ((q.zipIdx k).foldl (fun acc p => acc.plus (p.1.scaled (2 ^ (32 * p.2)))) acc).constant <
        2 ^ 128 ∧
      ((q.zipIdx k).foldl (fun acc p => acc.plus (p.1.scaled (2 ^ (32 * p.2)))) acc).eval read =
        acc.eval read + ((q.zipIdx k).map fun p => p.1.eval read * ofNat (2 ^ (32 * p.2))).sum
  | [], _, _, hacc, _, _ => ⟨hacc, by simp⟩
  | w :: q, k, acc, hacc, hw, hk => by
    obtain ⟨hwc, hwt⟩ := hw w List.mem_cons_self
    have hpow : 2 ^ (32 * k) < 2 ^ 128 :=
      Nat.pow_lt_pow_right (by norm_num) (by simp only [List.length_cons] at hk; omega)
    have hsc : mul128 w.constant (2 ^ (32 * k)) < 2 ^ 128 := mul128_lt hwc hpow
    obtain ⟨hc, he⟩ := packed_eval q (k + 1) (acc.plus (w.scaled (2 ^ (32 * k))))
      (Nat.xor_lt_two_pow hacc hsc) (fun v hv => hw v (List.mem_cons_of_mem w hv))
      (by simp only [List.length_cons] at hk; omega)
    simp only [List.zipIdx_cons, List.foldl_cons, List.map_cons, List.sum_cons]
    refine ⟨hc, ?_⟩
    rw [he, Lin.eval_plus read (hacc.trans (by norm_num)) (hsc.trans (by norm_num)),
      Lin.eval_scaled read hwc hwt hpow, add_assoc]

theorem quads_spec {α : Type} : ∀ l : List α,
    (quads l).flatten = l ∧ ∀ q ∈ quads l, q.length ≤ 4
  | a :: b :: c :: d :: rest => by
    obtain ⟨hf, hl⟩ := quads_spec rest
    refine ⟨by simp [quads, hf], fun q hq => ?_⟩
    rw [quads, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp
    · exact hl q hq
  | [] => ⟨rfl, by simp [quads]⟩
  | [_] => ⟨rfl, fun q hq => by simp_all [quads]⟩
  | [_, _] => ⟨rfl, fun q hq => by simp_all [quads]⟩
  | [_, _, _] => ⟨rfl, fun q hq => by simp_all [quads]⟩

theorem pin_eq (gate : Lin) (words : List Lin) (s : State) :
    pin gate words s = (quads words).foldl (fun s quad => product Lin.zero
      [gate, quad.zipIdx.foldl (fun acc p => acc.plus (p.1.scaled (2 ^ (32 * p.2)))) Lin.zero]
      [] s) s := rfl

/-- Where the roots of `pin` vanish and its gate is nonzero, each word below 2³² is zero. -/
theorem pin_zero {gate : Lin} {words : List Lin} {s : State}
    (hv : Vanish read (pin gate words s).roots) (hgate : gate.eval read ≠ 0)
    (hb : ∀ w ∈ words, w.constant < 2 ^ 128 ∧ ∀ t ∈ w.terms, t.2 < 2 ^ 128)
    (hw : ∀ w ∈ words, toNat (w.eval read) < 2 ^ 32) : ∀ w ∈ words, w.eval read = 0 := by
  intro w hmem
  have hflat : w ∈ (quads words).flatten := by rw [(quads_spec words).1]; exact hmem
  obtain ⟨q, hq, hwq⟩ := List.mem_flatten.mp hflat
  have hin : ∀ v ∈ q, v ∈ words := fun v hv => by
    rw [← (quads_spec words).1]
    exact List.mem_flatten.mpr ⟨q, hq, hv⟩
  rw [pin_eq] at hv
  obtain ⟨s₀, -, hle, -⟩ := foldl_spec (fun s quad => product Lin.zero
      [gate, quad.zipIdx.foldl (fun acc p => acc.plus (p.1.scaled (2 ^ (32 * p.2)))) Lin.zero]
      [] s) (fun _ _ _ => True) (fun _ _ => ⟨le_push _ _, trivial⟩) (quads words) s q hq
  have heq := product_eq read (Vanish.of_le read hle hv)
  obtain ⟨-, hval⟩ := packed_eval read q 0 Lin.zero (by simp [Lin.zero])
    (fun v hv => hb v (hin v hv)) (by simpa using (quads_spec words).2 q hq)
  rw [Lin.eval_zero, Form.eval_product] at heq
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at heq
  rw [hval, Lin.eval_zero, zero_add] at heq
  exact packed_words_zero (Lin.eval read) (fun v hv => hw v (hin v hv))
    ((quads_spec words).2 q hq) ((mul_eq_zero.mp heq.symm).resolve_left hgate) w hwq

theorem limbsValue_zero : ∀ {l : List ℕ}, (∀ a ∈ l, a = 0) → limbsValue l = 0
  | [], _ => rfl
  | a :: l, h => by
    rw [limbsValue, h a List.mem_cons_self,
      limbsValue_zero fun b hb => h b (List.mem_cons_of_mem a hb), mul_zero, add_zero]

theorem colsValue_zero {V : ℕ → ℕ → GF256} {r : ℕ} {cols : List ℕ}
    (h : ∀ c ∈ cols, V c r = 0) : colsValue V r cols = 0 :=
  limbsValue_zero fun a ha => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    rw [h c hc, toNat_zero]

/-- Cells that hold one at index 0 and zero past it spell the integer one. -/
theorem colsValue_idle {V : ℕ → ℕ → GF256} {r : ℕ} {cols : List ℕ} (hne : cols ≠ [])
    (h : ∀ p ∈ cols.zipIdx, V p.1 r = if p.2 = 0 then 1 else 0) : colsValue V r cols = 1 := by
  obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h1 : V c r = 1 := by simpa using h (c, 0) (by simp [List.zipIdx_cons])
  have h0 : ∀ c' ∈ rest, V c' r = 0 := fun c' hc' => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
    have hmem : (rest[j], 1 + j) ∈ rest.zipIdx 1 :=
      List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp [List.getElem_zipIdx]⟩
    have := h (rest[j], 1 + j) (by rw [List.zipIdx_cons]; exact List.mem_cons_of_mem _ hmem)
    simp only [show 1 + j ≠ 0 by omega, ↓reduceIte] at this
    exact this
  have hz := colsValue_zero h0
  simp only [colsValue, List.map_cons, limbsValue] at hz ⊢
  rw [h1, ColumnType.toNat_one, hz, mul_zero, add_zero]

end HekateGadgets.Modmul
