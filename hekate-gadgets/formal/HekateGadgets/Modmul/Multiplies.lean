-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import HekateGadgets.Modmul.Columns

/-!
# The table multiplies

The verifier accepts each call's answer only through the roots of the modmul table, which
must therefore force the product the call names. The proof reads the facts `Geometry.new`
checks, turns the roots that vanish on each row into one relation per column and one per
borrow, and sums the columns into X·Y = M·Q + R, with R < M from the borrows when the table
reduces and M zero when it does not. `table_multiplies` gives every call's answer from
them, R = X·Y mod M for nonzero M in a table that reduces and R = X·Y in one that does not.
`single_idle` and `systolic_idle` give X = Y = R = 0 on the rows without a call, and M = 1 on
the first row of each block past the calls of a table of several rows, up to its built height.
-/

@[expose] public section

namespace HekateGadgets.Modmul

open Hekate Coords IntArith

/-! ## Geometry -/

/-- The facts `Geometry.new` checks or sets for either shape. -/
structure Geometry.Facts (g : Geometry) : Prop where
  words : 1 ≤ g.words
  digit : 8 ≤ g.digit ∧ g.digit ≤ 32 ∧ g.digit % 8 = 0
  limb : g.limb = g.limbDigits * g.digit ∧ 1 ≤ g.limbDigits ∧ g.limb ≤ 96 ∧ g.limb % 32 = 0
  limbWords : g.limbWords = g.limb / 32
  limbs : g.limbs = (g.width + g.limb - 1) / g.limb
  yDigits : g.yDigits = (g.width + g.digit - 1) / g.digit
  rDigits : g.rDigits = (32 * g.rWords + g.digit - 1) / g.digit
  qDigits : g.qDigits = (g.qBits + g.digit - 1) / g.digit
  qWords : g.qWords = (g.qBits + 31) / 32
  slots : g.slots = max g.yDigits g.qDigits
  coordBits : g.coordBits = coordWidth g.digit
  bound : g.boundCarries = some g.carryBits

/-! ## Geometry of one-row calls -/

/-- The facts `Geometry.new` checks or sets for calls of one row under a fixed modulus. -/
structure Geometry.OneRow (g : Geometry) : Prop extends Geometry.Facts g where
  rows : g.rowsPerCall = 1
  reduces : g.reduces = true
  qBits : g.qBits = 2 * g.width + 1 - bitLength g.modulus
  modulusLength : g.modulus.length = g.words
  modulusBits : 2 ≤ bitLength g.modulus
  modulusLimbs : g.modulusLimbs =
    (List.range g.limbs).map fun i => bits g.modulus (g.limb * i) g.limb
  rMax : g.rMax = decrement g.modulus 1
  rWords : g.rWords = g.words
  columns : g.columns = max (if lastNonzero g.modulusLimbs = 0 then
      g.limbDigits * (g.limbs - 1) + g.yDigits - 1 else
      max (g.limbDigits * (g.limbs - 1) + g.yDigits - 1)
        (g.limbDigits * (lastNonzero g.modulusLimbs - 1) + g.qDigits - 1)) (g.rDigits - 1) + 1

/-- The facts `Geometry.new` checks or sets for calls of one row in a table that does not reduce. -/
structure Geometry.Whole (g : Geometry) : Prop extends Geometry.Facts g where
  rows : g.rowsPerCall = 1
  reduces : g.reduces = false
  qBits : g.qBits = 0
  modulus : g.modulus = []
  modulusLimbs : g.modulusLimbs = []
  rWords : g.rWords = 2 * g.words
  columns : g.columns = max (g.limbDigits * (g.limbs - 1) + g.yDigits - 1) (g.rDigits - 1) + 1

/-! ## Geometry of calls of several rows -/

/-- The facts `Geometry.new` checks or sets for calls of several rows. -/
structure Geometry.ManyRows (g : Geometry) : Prop extends Geometry.Facts g where
  rows : g.rowsPerCall = g.limbs
  many : 2 ≤ g.limbs
  reduces : g.reduces = true
  rWords : g.rWords = g.words
  qBits : g.qBits = g.width + 1
  modulus : g.modulus = []
  modulusLimbs : g.modulusLimbs = []
  tail : g.limbDigits ≤ g.slots - g.limbDigits ∧ g.slots - g.limbDigits ≤ g.limbDigits * g.limbs
  columns : g.columns = max (max (g.limbDigits * (g.limbs - 1) + g.yDigits - 1)
    (g.limbDigits * (g.limbs - 1) + g.qDigits - 1)) (g.yDigits - 1) + 1

/-- `Geometry.new` keeps the words of `p` and gives the facts of the shape it picks, one row
with a fixed modulus or with none, or several rows with the modulus carried on the bus. -/
theorem Geometry.new_spec {p : Params} {g : Geometry} (h : Geometry.new p = some g) :
    g.words = p.words ∧
      (g.shape = .single →
        p.modulus = .fixed g.modulus ∧ g.OneRow ∨ p.modulus = .unreduced ∧ g.Whole) ∧
      (g.shape = .systolic → p.modulus = .onBus ∧ g.ManyRows) := by
  obtain ⟨name, busId, words, digit, limbDigits, perRow, degree, modulus⟩ := p
  cases modulus with
  | fixed ws =>
    simp [Geometry.new, resultWords] at h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    split at h₆
    · rename_i hrows _
      split_ifs at h₆ with h₇ h₈ h₉ <;>
      · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h₆
        obtain ⟨cb, hcb, rfl⟩ := h₆
        refine ⟨rfl, fun _ => Or.inl ⟨rfl, ⟨⟨by dsimp only; omega, ⟨h₂.1.1, h₂.1.2, h₂.2⟩,
          ⟨rfl, by dsimp only; omega, h₃.2.2, h₃.2.1⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          hcb⟩, hrows, rfl, rfl, h₇, by dsimp only; omega, rfl, rfl, rfl,
          by simp only [h₉, ↓reduceIte]⟩⟩, fun hs => by cases hs⟩
    all_goals simp_all
  | onBus =>
    simp [Geometry.new, resultWords] at h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    split at h₆
    · simp_all
    · simp_all
    · rename_i k hrows
      split_ifs at h₆ with h₇ h₈ h₉ h₁₀
      · simp only [h₇, Nat.div_one] at k
        omega
      · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h₆
        obtain ⟨cb, hcb, rfl⟩ := h₆
        simp only [h₇, Nat.div_one] at k h₉
        refine ⟨rfl, fun hs => (by cases hs), fun _ => ⟨rfl, ⟨⟨by dsimp only; omega,
          ⟨h₂.1.1, h₂.1.2, h₂.2⟩, ⟨rfl, by dsimp only; omega, h₃.2.2, h₃.2.1⟩, rfl, rfl, rfl,
          rfl, by simp, rfl, rfl, rfl, hcb⟩, by simp [h₇], by dsimp only; omega, rfl, rfl, rfl,
          rfl, rfl, ⟨by dsimp only; omega, not_lt.mp h₉⟩, by simp⟩⟩⟩
    · simp_all
  | unreduced =>
    simp [Geometry.new, resultWords] at h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    split at h₆
    · simp_all
    · rename_i hrows _
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h₆
      obtain ⟨cb, hcb, rfl⟩ := h₆
      refine ⟨rfl, fun _ => Or.inr ⟨rfl, ⟨⟨by dsimp only; omega, ⟨h₂.1.1, h₂.1.2, h₂.2⟩,
        ⟨rfl, by dsimp only; omega, h₃.2.2, h₃.2.1⟩, rfl, rfl, rfl, rfl, by simp, by simp, rfl,
        rfl, hcb⟩, hrows, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, fun hs => by cases hs⟩
    all_goals simp_all

/-! ## Reads of the table -/

theorem here_eval (V : ℕ → ℕ → GF256) (height r col : ℕ) :
    (here col).eval (ProgramCell.read V height r) = V col r := rfl

theorem next_eval (V : ℕ → ℕ → GF256) (height r col : ℕ) :
    (next col).eval (ProgramCell.read V height r) =
      V col (if r + 1 = height then 0 else r + 1) := rfl

/-- Bits and words of `w` read their committed words through the virtual trace. -/
theorem Words.reads {w : Words} {srcs : List Source} {phys : List ColumnType}
    (hw : w.At srcs phys) {P V : ℕ → ℕ → GF256} {r : ℕ}
    (hV : ∀ v, V v r = match srcs[v]? with | some s => s.read P r | none => 0)
    (htypes : ∀ c (hc : c < phys.length), (phys[c]'hc).Contains (P c r)) :
    (∀ j < w.count, toNat (P (w.phys + j) r) < 2 ^ 32) ∧
      (∀ j < w.count, V (w.whole + j) r = P (w.phys + j) r) ∧
      ∀ i < 32 * w.count, IsBit (V (w.bit i) r) ∧
        toNat (V (w.bit i) r) = ((wordsValue P r w.phys w.count).testBit i).toNat := by
  have hword : ∀ j < w.count, toNat (P (w.phys + j) r) < 2 ^ 32 := fun j hj => by
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (hw.2 j hj).2
    have := htypes _ hlt
    rw [heq] at this
    exact this
  refine ⟨hword, fun j hj => by rw [hV, (hw.2 j hj).1]; rfl, fun i hi => ?_⟩
  rw [hV, hw.1 i hi]
  exact ⟨Source.read_bit _ _ _ _, by rw [toNat_read_bit, ← testBit_wordsValue hword hi]⟩

/-- The words of `w` stay below 2³², and its bits are those of the integer the words spell. -/
theorem Words.cols_reads {w : Words} {srcs : List Source} {phys : List ColumnType}
    (hw : w.At srcs phys) {P V : ℕ → ℕ → GF256} {r : ℕ}
    (hV : ∀ v, V v r = match srcs[v]? with | some s => s.read P r | none => 0)
    (htypes : ∀ c (hc : c < phys.length), (phys[c]'hc).Contains (P c r)) :
    (∀ c ∈ w.cols, toNat (V c r) < 2 ^ 32) ∧
      ∀ i < 32 * w.count, IsBit (V (w.bit i) r) ∧
        toNat (V (w.bit i) r) = ((colsValue V r w.cols).testBit i).toNat := by
  obtain ⟨hword, hwhole, hbits⟩ := Words.reads hw hV htypes
  have hcols : colsValue V r w.cols = wordsValue P r w.phys w.count := by
    unfold colsValue wordsValue Words.cols
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun j hj => by
      simp only [Function.comp, hwhole j (List.mem_range.mp hj)]
  refine ⟨fun c hc => ?_, fun i hi => by rw [hcols]; exact hbits i hi⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
  rw [hwhole j (List.mem_range.mp hj)]
  exact hword j (List.mem_range.mp hj)

/-- Each word of `p` stays below 2³². -/
theorem Plain.reads {p : Plain} {srcs : List Source} {phys : List ColumnType}
    (hp : p.At srcs phys) {P V : ℕ → ℕ → GF256} {r : ℕ}
    (hV : ∀ v, V v r = match srcs[v]? with | some s => s.read P r | none => 0)
    (htypes : ∀ c (hc : c < phys.length), (phys[c]'hc).Contains (P c r)) :
    ∀ j < p.count, toNat (V (p.whole + j) r) < 2 ^ 32 := fun j hj => by
  obtain ⟨hsrc, hty⟩ := hp j hj
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hty
  have := htypes _ hlt
  rw [heq] at this
  rw [hV, hsrc]
  exact this

/-- The words of `sh` stay below 2³², and its head bits are the low bits of the integer it holds. -/
theorem Shift.reads {sh : Shift} {srcs : List Source} {phys : List ColumnType}
    (hsh : sh.At srcs phys) {P V : ℕ → ℕ → GF256} {r : ℕ}
    (hV : ∀ v, V v r = match srcs[v]? with | some s => s.read P r | none => 0)
    (htypes : ∀ c (hc : c < phys.length), (phys[c]'hc).Contains (P c r)) :
    (∀ c ∈ sh.cols, toNat (V c r) < 2 ^ 32) ∧
      ∀ i < 32 * sh.head.count, IsBit (V (sh.bit i) r) ∧
        toNat (V (sh.bit i) r) = ((colsValue V r sh.cols).testBit i).toNat := by
  obtain ⟨hhw, hhb⟩ := Words.cols_reads hsh.1 hV htypes
  have htw := Plain.reads hsh.2 hV htypes
  have hall : ∀ c ∈ sh.cols, toNat (V c r) < 2 ^ 32 := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact hhw c h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      exact htw j (List.mem_range.mp hj)
  refine ⟨hall, fun i hi => ⟨(hhb i hi).1, ?_⟩⟩
  show toNat (V (sh.head.bit i) r) = _
  rw [(hhb i hi).2]
  unfold colsValue Shift.cols
  rw [List.map_append, testBit_limbsValue_append _ (fun w hw => by
      rw [← List.map_append] at hw
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
      exact hall c hc)
    (by simpa [Words.cols] using hi)]

/-- The column of `f` holds zero or one. -/
theorem Flag.reads {f : Flag} {srcs : List Source} {phys : List ColumnType}
    (hf : f.At srcs phys) {P V : ℕ → ℕ → GF256} {r : ℕ}
    (hV : ∀ v, V v r = match srcs[v]? with | some s => s.read P r | none => 0) :
    IsBit (V f.col r) := by
  rw [hV, hf.1]
  exact Source.read_bit _ _ _ _

/-- The columns of one carry read their committed cells, each of the type the carry declares. -/
theorem Circ.columns_at {c c' : Circ} (hc : c.Sound) {count : ℕ} {ty : ColumnType}
    (hty : ty ≠ .bit) (hg : Circ.Grows (c.columns count ty).2 c') {i : ℕ} (hi : i < count) :
    c'.sources[c.numVirtual + i]? = some (.whole (c.physical.length + i)) ∧
      c'.physical[c.physical.length + i]? = some ty := by
  obtain ⟨-, hsrc, hphys⟩ := hg.sound (Circ.sound_columns hc count ty)
  refine ⟨getElem?_of_prefix hsrc ?_, getElem?_of_prefix hphys ?_⟩
  · rw [Circ.sources_columns hc, List.getElem?_append_right (by rw [hc.2]; omega), hc.2,
      Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hi, Option.map_some]
    cases ty <;> simp_all [wholeSource]
  · rw [Circ.physical_columns, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_replicate_of_lt hi]

theorem getD_of_map_eq {α β : Type*} {f : α → β} {h : ℕ → β} {l : List α} {n s : ℕ} (d : α)
    (hl : l.map f = (List.range n).map h) (hs : s < n) : f (l.getD s d) = h s := by
  have hlen : l.length = n := by simpa using congrArg List.length hl
  have := congrArg (fun m => m[s]?) hl
  simp only [List.getElem?_map, List.getElem?_range hs, Option.map_some] at this
  rw [List.getElem?_eq_getElem (by omega), Option.map_some, Option.some.injEq] at this
  rw [getD_lt (by omega), this]

/-! ## Cells of one-row calls -/

theorem prod_bits_zip (read : ProgramCell → GF256) (w : Words) (start n : ℕ) {bases : List ℕ}
    {x : GF256} (hn : n ≤ bases.length) (hlt : ∀ t < n, bases.getD t 0 < 2 ^ 128)
    (hx : ∀ t < n, (ofNat (bases.getD t 0) : GF256) = x ^ 2 ^ t)
    (hb : ∀ t < n, IsBit ((here (w.bit (start + t))).eval read)) :
    ((((List.range n).map fun t => here (w.bit (start + t))).zip bases).map
      fun p => (bitFactor p.1 p.2).eval read).prod =
      x ^ spell (fun t => (here (w.bit t)).eval read) start n := by
  have hzip : (((List.range n).map fun t => here (w.bit (start + t))).zip bases).map
      (fun p => (bitFactor p.1 p.2).eval read) =
      ((List.range n).map fun t => bitFactor (here (w.bit (start + t))) (bases.getD t 0)).map
        (Item.eval read) := by
    refine List.ext_getElem (by simp [min_eq_left hn]) fun i h₁ h₂ => ?_
    have hi : i < n := by simpa using h₂
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
    rw [getD_lt (by omega)]
  rw [hzip]
  exact prod_bitFactors read w start n _ hb hlt hx

/-- Each cell of a limb's chain holds G raised to the limb that x's bits spell, times 2^s. -/
theorem single_frob (read : ProgramCell → GF256) {g : Geometry} (hd : 0 < g.digit)
    (hlimb : ∀ i, g.limbBits i ≤ 128) (c : SingleCols) (s fin : State)
    (hle : (singleFrobs g c s).2.Le fin) (hvan : Vanish read fin.roots)
    (hxb : ∀ i < g.limbs, ∀ t < g.limbBits i,
      IsBit ((here (c.x.bit (g.limb * i + t))).eval read)) :
    (singleFrobs g c s).1.length = g.limbs ∧ ∀ y ∈ (singleFrobs g c s).1.zipIdx, ∀ e < g.digit,
      (y.1.getD e (here 0)).eval read =
        (generator256 ^ spell (fun t => (here (c.x.bit t)).eval read)
          (g.limb * y.2) (g.limbBits y.2)) ^ 2 ^ e := by
  obtain ⟨-, hlen, hall⟩ := singleFrobs_spec read g hd c s
  refine ⟨hlen, fun y hy e he => ?_⟩
  obtain ⟨-, hlt, hy1⟩ := List.mem_zipIdx hy
  simp only [Nat.sub_zero, zero_add] at hy1 hlt
  obtain ⟨cells, s₁, hcells, h₁, hP⟩ := hall y.2 (by omega)
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq, ← hy1] at hcells
  rw [hcells, getD_of_map_eq _ (hP (Vanish.of_le read (h₁.trans hle) hvan)) he,
    prod_bits_zip read c.x _ _ (by rw [length_pow2]; exact hlimb _) (fun _ _ => pow2_lt)
      (fun t ht => ofNat_pow2 (by have := hlimb y.2; omega)) (hxb _ (by omega))]

theorem coordWidth_cases {d : ℕ} (hd : d % 8 = 0) :
    (coordWidth d = 8 ∨ coordWidth d = 16 ∨ coordWidth d = 32) ∧ coordWidth d ∣ d := by
  unfold coordWidth
  split_ifs with h32 h16
  · exact ⟨Or.inr (Or.inr rfl), Nat.dvd_of_mod_eq_zero h32⟩
  · exact ⟨Or.inr (Or.inl rfl), Nat.dvd_of_mod_eq_zero h16⟩
  · exact ⟨Or.inl rfl, Nat.dvd_of_mod_eq_zero hd⟩

theorem pow_two_pow_dvd {v : GF256} {w d : ℕ} (hv : v ^ 2 ^ w = v) (hwd : w ∣ d) :
    v ^ 2 ^ d = v := by
  obtain ⟨m, rfl⟩ := hwd
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hv]

theorem coordType_facts {g : Geometry} (hg : g.Facts) :
    g.coordType ≠ .bit ∧ g.coordType.width = g.coordBits ∧
      (g.coordBits = 8 ∨ g.coordBits = 16 ∨ g.coordBits = 32) ∧ g.coordBits ∣ g.digit := by
  obtain ⟨hw, hdvd⟩ := coordWidth_cases hg.digit.2.2
  rw [← hg.coordBits] at hw hdvd
  refine ⟨?_, ?_, hw, hdvd⟩ <;> rcases hw with h | h | h <;>
    simp [Geometry.coordType, h, ColumnType.width]

theorem basis_lt {g : Geometry} (hg : g.Facts) : ∀ w ∈ (Consts.new g).basis, w < 2 ^ 128 := by
  intro w hw
  simp only [Consts.new, List.mem_map, List.mem_range] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  have hcb := (coordType_facts hg).2.2.1
  refine Nat.pow_lt_pow_right (by norm_num) ?_
  simp only [Geometry.coords] at hi
  rcases hcb with h | h | h <;> rw [h] at hi ⊢ <;> omega

theorem eval_scaled_coords (read : ProgramCell → GF256) {g : Geometry} (hg : g.Facts)
    (start : ℕ) {m : ℕ} (hm : m < 2 ^ 128) :
    ((Lin.coords start (Consts.new g).basis).scaled m).eval read =
      (Lin.coords start (Consts.new g).basis).eval read * ofNat m := by
  refine Lin.eval_scaled read (by simp [Lin.coords]) (fun t ht => ?_) hm
  simp only [Lin.coords, List.mem_map] at ht
  obtain ⟨⟨w, i⟩, hw, rfl⟩ := ht
  obtain ⟨hlt, hweq⟩ := List.mem_zipIdx' hw
  show w < 2 ^ 128
  rw [hweq]
  exact basis_lt hg _ (List.getElem_mem hlt)

/-- One carry holds G to the power its bits spell, and `frobBasis` reads it raised to 2^d. -/
theorem carry_value (read : ProgramCell → GF256) {g : Geometry} (hg : g.Facts) (w : Words)
    (off : ℕ) {s₀ s₁ fin : State} (hs₀ : s₀.circ.Sound)
    (hgrow : Circ.Grows (s₀.circ.columns g.coords g.coordType).2 s₁.circ) (hle : s₁.Le fin)
    (hval : Vanish read s₁.roots →
      (Lin.coords s₀.circ.numVirtual (Consts.new g).basis).eval read =
        (((List.range g.carryBits).map fun t =>
          bitFactor (here (w.bit (off + t))) (pow2.getD t 0)).map (Item.eval read)).prod)
    {P V : ℕ → ℕ → GF256} {r : ℕ} (hread : ∀ col, (here col).eval read = V col r)
    (hV : ∀ v, V v r = match fin.circ.sources[v]? with | some x => x.read P r | none => 0)
    (htypes : ∀ c (hc : c < fin.circ.physical.length), (fin.circ.physical[c]'hc).Contains (P c r))
    (hvan : Vanish read fin.roots)
    (hbits : ∀ t < g.carryBits, IsBit ((here (w.bit (off + t))).eval read)) :
    (Lin.coords s₀.circ.numVirtual (Consts.new g).basis).eval read =
        generator256 ^ spell (fun t => (here (w.bit t)).eval read) off g.carryBits ∧
      (Lin.coords s₀.circ.numVirtual (Consts.new g).frobBasis).eval read =
        generator256 ^
          (2 ^ g.digit * spell (fun t => (here (w.bit t)).eval read) off g.carryBits) := by
  obtain ⟨-, hcbd, -⟩ := boundCarries_spec hg.bound
  have hprod : (Lin.coords s₀.circ.numVirtual (Consts.new g).basis).eval read =
      generator256 ^ spell (fun t => (here (w.bit t)).eval read) off g.carryBits := by
    rw [hval (Vanish.of_le read hle hvan)]
    exact prod_bitFactors read w off _ _ hbits (fun _ _ => pow2_lt)
      fun t ht => ofNat_pow2 (by omega)
  refine ⟨hprod, ?_⟩
  obtain ⟨hty, hwidth, hcases, hdvd⟩ := coordType_facts hg
  rw [coords_frob read (by omega) _ (basis_lt hg) fun i hi => ?_, hprod, ← pow_mul, mul_comm]
  obtain ⟨hsrc, hphys⟩ := Circ.columns_at hs₀ hty (hgrow.trans hle.2) hi
  obtain ⟨hlt, hty'⟩ := List.getElem?_eq_some_iff.mp hphys
  have hcontains := htypes _ hlt
  rw [hty'] at hcontains
  have hread' : (here (s₀.circ.numVirtual + i)).eval read =
      P (s₀.circ.physical.length + i) r := by
    rw [hread, hV, hsrc]
    rfl
  rw [hread']
  refine pow_two_pow_dvd (pow_narrow hcases ?_) hdvd
  have := hcontains
  simp only [ColumnType.Contains, hwidth] at this
  exact this

theorem borrow_nat (read : ProgramCell → GF256) (g : Geometry) (r borrow : Words) {t : ℕ}
    (heq : SingleBorrowEq read g r borrow t) (hr : IsBit ((here (r.bit t)).eval read))
    (hin : t ≠ 0 → IsBit ((here (borrow.bit (t - 1))).eval read)) :
    toNat ((here (r.bit t)).eval read) +
        (if t = 0 then 0 else toNat ((here (borrow.bit (t - 1))).eval read)) ≤
      ((g.rMax.getD (t / 32) 0).testBit (t % 32)).toNat +
        2 * (if t + 1 < g.width then toNat ((here (borrow.bit t)).eval read) else 0) := by
  unfold SingleBorrowEq at heq
  generalize hci : (if t = 0 then Lin.zero else Lin.cell (here (borrow.bit (t - 1)))) = ci
    at heq
  generalize hco : (if t + 1 < g.width then Lin.cell (here (borrow.bit t)) else Lin.zero) = co
    at heq
  have hci0 : ci.constant < 2 ^ 256 := by
    rw [← hci]
    split_ifs <;> simp [Lin.zero, Lin.cell]
  have hco0 : co.constant < 2 ^ 256 := by
    rw [← hco]
    split_ifs <;> simp [Lin.zero, Lin.cell]
  have hconst : (Lin.const (if (g.rMax.getD (t / 32) 0).testBit (t % 32) then 0 else 1)).constant <
      2 ^ 256 := by
    split_ifs <;> simp [Lin.const]
  have hcieval : ci.eval read = if t = 0 then 0 else (here (borrow.bit (t - 1))).eval read := by
    rw [← hci]
    split_ifs <;> simp [Lin.eval_zero read, Lin.eval_cell read]
  have hcoeval : co.eval read =
      if t + 1 < g.width then (here (borrow.bit t)).eval read else 0 := by
    rw [← hco]
    split_ifs <;> simp [Lin.eval_zero read, Lin.eval_cell read]
  dsimp only at heq
  rw [Lin.eval_plus read hco0 hci0, Lin.eval_plus read hconst hci0,
    Lin.eval_plus read (by simp [Lin.cell]) hci0, Lin.eval_const, Lin.eval_cell] at heq
  have hstep := borrow_bit hr (by rw [hcieval]; split_ifs with h0; exacts [Or.inl rfl, hin h0]) heq
  rw [hcieval, hcoeval] at hstep
  split_ifs at hstep ⊢ <;> simpa [toNat_zero] using hstep

/-- The carry into column `col` as the roots read it, 2^β at either end and its bits inside. -/
def carryIn (g : Geometry) (b : ℕ → GF256) (col : ℕ) : ℕ :=
  if col = 0 ∨ col = g.columns then 2 ^ (g.carryBits - 1)
  else spell b ((col - 1) * g.carryBits) g.carryBits

/-- Each carry reads in as G^(carryIn) times κ and reads out as G^(2^d · carryIn). -/
theorem single_carries (read : ProgramCell → GF256) {g : Geometry} (hg : g.Facts)
    (c : SingleCols) {s fin : State} (hs : s.circ.Sound) {P V : ℕ → ℕ → GF256} {r : ℕ}
    (hread : ∀ col, (here col).eval read = V col r)
    (hV : ∀ v, V v r = match fin.circ.sources[v]? with | some x => x.read P r | none => 0)
    (htypes : ∀ c (hc : c < fin.circ.physical.length), (fin.circ.physical[c]'hc).Contains (P c r))
    (hle : (singleGammas g (Consts.new g) c s).2.Le fin) (hvan : Vanish read fin.roots)
    (hbits : ∀ col, 0 < col → col < g.columns → ∀ t < g.carryBits,
      IsBit ((here (c.carry.bit ((col - 1) * g.carryBits + t))).eval read))
    {col : ℕ} (hcol : col ≤ g.columns) :
    carryIn g (fun t => (here (c.carry.bit t)).eval read) col < 2 ^ g.carryBits ∧
      ((gamma (Consts.new g) ((singleGammas g (Consts.new g) c s).1.getD col none)).scaled
          (Consts.new g).kappa).eval read =
        generator256 ^ carryIn g (fun t => (here (c.carry.bit t)).eval read) col *
          (generator256 ^ 2 ^ (g.carryBits - 1 + g.digit) *
            (generator256 ^ 2 ^ (g.carryBits - 1))⁻¹) ∧
      (frobGamma (Consts.new g) ((singleGammas g (Consts.new g) c s).1.getD col none)).eval read =
        generator256 ^
          (2 ^ g.digit * carryIn g (fun t => (here (c.carry.bit t)).eval read) col) := by
  obtain ⟨hcb, hcbd, -⟩ := boundCarries_spec hg.bound
  obtain ⟨-, -, hall⟩ := singleGammas_spec read g (Consts.new g) c s
  obtain ⟨γ, s₀, s₁, hγ, h₀, h₁, hnone, hsome⟩ := hall col (by omega)
  have hγ' : (singleGammas g (Consts.new g) c s).1.getD col none = γ := by
    rw [List.getD_eq_getElem?_getD, hγ, Option.getD_some]
  have hκ := ofNat_kappa (g := g) (by omega)
  have hκlt : (Consts.new g).kappa < 2 ^ 128 := mul128_lt pow2_lt npow2_lt
  rw [hγ']
  by_cases hend : col = 0 ∨ col = g.columns
  · rw [hnone hend]
    simp only [carryIn, ite_eq_left hend]
    refine ⟨Nat.pow_lt_pow_right (by norm_num) (by omega), ?_, ?_⟩
    · rw [gamma, Lin.eval_scaled read pow2_lt (by simp [Lin.const]) hκlt, Lin.eval_const,
        ofNat_gBeta (by omega), hκ]
    · rw [frobGamma, Lin.eval_const, ofNat_frobGBeta (by omega), pow_add, mul_comm, pow_mul]
  · obtain ⟨hγs, hgrow, hval⟩ := hsome hend
    rw [hγs]
    simp only [carryIn, ite_eq_right hend]
    obtain ⟨hprod, hfrob⟩ := carry_value read hg c.carry ((col - 1) * g.carryBits)
      (h₀.2.sound hs).1 hgrow (h₁.trans hle) hval hread hV htypes hvan
      (hbits col (by omega) (by omega))
    refine ⟨spell_lt _ (hbits col (by omega) (by omega)), ?_, hfrob⟩
    rw [gamma, eval_scaled_coords read hg _ hκlt, hprod, hκ]

/-! ## The product on one row -/

theorem getD_lastNonzero {l : List ℕ} {i : ℕ} (h : lastNonzero l ≤ i) : l.getD i 0 = 0 := by
  unfold lastNonzero at h
  by_cases hi : i < l.length
  · rw [getD_lt hi]
    have hk : l.length - 1 - i < (l.reverse.takeWhile fun v => v == 0).length := by omega
    have hp := List.all_eq_true.mp List.all_takeWhile _ (List.getElem_mem hk)
    rw [(List.takeWhile_prefix _).getElem hk, List.getElem_reverse] at hp
    simp only [beq_iff_eq] at hp
    convert hp using 2
    omega
  · rw [getD_ge (by omega)]

/-- The facts the column relations of one-row calls rest on in either mode, M's limbs spelling M
and the columns reaching past every product of a limb with a digit and every digit of r. -/
structure Geometry.Relations (g : Geometry) : Prop where
  limbs128 : ∀ m ∈ g.modulusLimbs, m < 2 ^ 128
  limbMax : ∀ i < g.limbs, g.modulusLimbs.getD i 0 ≤ g.modulusLimbMax i
  steps : ∀ col (u v : ℕ → ℕ), colSum g.limbDigits col (Consts.new g).fixedSteps.length
    g.qDigits u v = colSum g.limbDigits col g.limbs g.qDigits u v
  modulus : ∑ i ∈ Finset.range g.limbs, 2 ^ (g.digit * g.limbDigits * i) *
    g.modulusLimbs.getD i 0 = limbsValue g.modulus
  xy : g.limbDigits * (g.limbs - 1) + g.yDigits - 1 < g.columns
  mq : ∀ i < g.limbs, g.modulusLimbs.getD i 0 ≠ 0 → g.limbDigits * i + g.qDigits ≤ g.columns
  r : g.rDigits ≤ g.columns

theorem Geometry.OneRow.relations {g : Geometry} (hg : g.OneRow)
    (hws : ∀ w ∈ g.modulus, w < 2 ^ 32) : g.Relations := by
  obtain ⟨hlimb, hL, hlimb96, -⟩ := hg.limb
  have hd : 0 < g.digit := by have := hg.digit; omega
  have hlimbPos : 0 < g.limb := by rw [hlimb]; exact Nat.mul_pos (by omega) (by omega)
  have hmlen : g.modulusLimbs.length = g.limbs := by simp [hg.modulusLimbs]
  have hcols := hg.columns
  refine ⟨fun m hm => ?_, fun i hi => ?_, fun col u v => ?_, ?_, ?_, fun i hi hne => ?_, ?_⟩
  · rw [hg.modulusLimbs] at hm
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _))
  · have hi' : i < g.modulusLimbs.length := by omega
    unfold Geometry.modulusLimbMax
    rw [List.getElem?_eq_getElem hi', getD_lt hi']
  · rw [show (Consts.new g).fixedSteps.length = g.limbs by simp [Consts.new, hg.modulusLimbs]]
  · have hM := limbsValue_lt hws
    rw [hg.modulusLength] at hM
    have h := sum_digits (limbsValue g.modulus) g.limb g.limbs
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by norm_num)
      (by rw [hg.limbs]; exact le_cover hlimbPos)))] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    rw [hg.modulusLimbs, getD_lt (by simpa using hi), List.getElem_map, List.getElem_range, bits,
      min_eq_left (by omega), show g.digit * g.limbDigits * i = g.limb * i by rw [hlimb]; ring]
  · split_ifs at hcols <;> omega
  · have hlast : i < lastNonzero g.modulusLimbs := by
      by_contra h
      exact hne (getD_lastNonzero (not_lt.mp h))
    have hmul : g.limbDigits * i ≤ g.limbDigits * (lastNonzero g.modulusLimbs - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    split_ifs at hcols <;> omega
  · split_ifs at hcols <;> omega

theorem Geometry.Whole.relations {g : Geometry} (hg : g.Whole) : g.Relations := by
  have hd : 0 < g.digit := by have := hg.digit; omega
  have hq0 : g.qDigits = 0 := by
    rw [hg.qDigits, hg.qBits, zero_add]
    exact Nat.div_eq_of_lt (by omega)
  have hcols := hg.columns
  refine ⟨by simp [hg.modulusLimbs], fun i _ => by simp [hg.modulusLimbs],
    fun col u v => by simp [colSum, hq0], by simp [hg.modulus, hg.modulusLimbs, limbsValue],
    by omega, fun i _ h => by simp [hg.modulusLimbs] at h, by omega⟩

/-- Wherever the roots of one-row calls vanish, the words of x, y and r spell
X·Y = M·Q + R for some Q, with M zero in a table that does not reduce. -/
theorem single_product {g : Geometry} (hf : g.Facts) (hgr : g.Relations)
    {sc : SingleCols} {c' : Circ} (hc' : c'.Sound)
    (hx : sc.x.count = g.words) (hy : sc.y.count = g.words) (hr : sc.r.count = g.rWords)
    (hcar : sc.carry.count = ((g.columns - 1) * g.carryBits + 31) / 32)
    (hat : ∀ w ∈ [sc.x, sc.y, sc.r, sc.carry], w.At c'.sources c'.physical)
    (hq : ∀ red, sc.reduction = some red →
      red.q.count = g.qWords ∧ red.q.At c'.sources c'.physical)
    {P V : ℕ → ℕ → GF256} {height row : ℕ}
    (hV : ∀ v, V v row = match (single g (Consts.new g) sc ⟨c', []⟩).circ.sources[v]? with
      | some x => x.read P row | none => 0)
    (htypes : ∀ c (hc : c < (single g (Consts.new g) sc ⟨c', []⟩).circ.physical.length),
      ((single g (Consts.new g) sc ⟨c', []⟩).circ.physical[c]'hc).Contains (P c row))
    (hvan : Vanish (ProgramCell.read V height row)
      (single g (Consts.new g) sc ⟨c', []⟩).roots) :
    ∃ Q, wordsValue P row sc.x.phys g.words * wordsValue P row sc.y.phys g.words =
      limbsValue g.modulus * Q + wordsValue P row sc.r.phys g.rWords := by
  obtain ⟨hd8, hd32, hd8m⟩ := hf.digit
  obtain ⟨hlimb, hL, hlimb96, -⟩ := hf.limb
  obtain ⟨hcb, hcbd, hsides⟩ := boundCarries_spec hf.bound
  have hd : 0 < g.digit := by omega
  have hread : ∀ col, (here col).eval (ProgramCell.read V height row) = V col row :=
    fun col => rfl
  have hF := singleFrobs_spec (ProgramCell.read V height row) g hd sc ⟨c', []⟩
  have hG := singleGammas_spec (ProgramCell.read V height row) g (Consts.new g) sc
    (singleFrobs g sc ⟨c', []⟩).2
  have hC := singleChains_spec (ProgramCell.read V height row) g (Consts.new g) sc
    (singleFrobs g sc ⟨c', []⟩).1
    (singleGammas g (Consts.new g) sc (singleFrobs g sc ⟨c', []⟩).2).1
    (singleGammas g (Consts.new g) sc (singleFrobs g sc ⟨c', []⟩).2).2
  have hCf := singleColumns_le g (Consts.new g) sc ⟨c', []⟩
  have hGf := hC.1.trans hCf
  have hle0 : (⟨c', []⟩ : State).Le (single g (Consts.new g) sc ⟨c', []⟩) :=
    hF.1.trans (hG.1.trans hGf)
  obtain ⟨-, hsrc, hphys⟩ := hle0.2.sound hc'
  have hF2 : (singleFrobs g sc ⟨c', []⟩).2.circ.Sound := (hF.1.2.sound hc').1
  have hreads := fun w hw => Words.reads ((hat w hw).mono hsrc hphys) hV htypes
  obtain ⟨hxw, -, hxb⟩ := hreads sc.x (by simp)
  obtain ⟨hyw, -, hyb⟩ := hreads sc.y (by simp)
  obtain ⟨hrw, -, hrb⟩ := hreads sc.r (by simp)
  obtain ⟨-, -, hcb'⟩ := hreads sc.carry (by simp)
  have hqb : ∀ red, sc.reduction = some red → ∀ t < 32 * g.qWords,
      IsBit ((here (red.q.bit t)).eval (ProgramCell.read V height row)) := by
    intro red hred t ht
    obtain ⟨hqc, hqa⟩ := hq red hred
    obtain ⟨-, -, hbits⟩ := Words.reads (hqa.mono hsrc hphys) hV htypes
    rw [hqc] at hbits
    exact (hbits t ht).1
  rw [hx] at hxw hxb
  rw [hy] at hyw hyb
  rw [hr] at hrw hrb
  rw [hcar] at hcb'
  have hlimbPos : 0 < g.limb := by rw [hlimb]; exact Nat.mul_pos (by omega) (by omega)
  have hlimbBits : ∀ i, g.limbBits i ≤ 128 := fun i =>
    le_trans (Nat.min_le_right _ _) (by omega)
  have hxpos : ∀ i < g.limbs, ∀ t < g.limbBits i, g.limb * i + t < 32 * g.words := by
    intro i hi t ht
    rw [hf.limbs] at hi
    have h1 : g.limb * i + g.limbBits i ≤ 32 * g.words := present_le hlimbPos hi
    omega
  have hypos : ∀ j < g.yDigits, ∀ s < g.yDigitBits j, g.digit * j + s < 32 * g.words := by
    intro j hj s hs
    rw [hf.yDigits] at hj
    have h1 : g.digit * j + g.yDigitBits j ≤ 32 * g.words := present_le hd hj
    omega
  have hrpos : ∀ j < g.rDigits, ∀ s < g.rDigitBits j, g.digit * j + s < 32 * g.rWords := by
    intro j hj s hs
    rw [hf.rDigits] at hj
    have h1 : g.digit * j + g.rDigitBits j ≤ 32 * g.rWords := present_le hd hj
    omega
  have hqpos : ∀ j < g.qDigits, ∀ s < g.qDigitBits j, g.digit * j + s < 32 * g.qWords := by
    intro j hj s hs
    rw [hf.qDigits] at hj
    have h1 : g.digit * j + g.qDigitBits j ≤ g.qBits := present_le hd hj
    have := hf.qWords
    omega
  obtain ⟨hflen, hfrob⟩ := single_frob (ProgramCell.read V height row) hd hlimbBits sc
    ⟨c', []⟩ _ (hG.1.trans hGf) hvan fun i hi t ht => (hxb _ (hxpos i hi t ht)).1
  have hcarryBits : ∀ col, 0 < col → col < g.columns → ∀ t < g.carryBits,
      IsBit ((here (sc.carry.bit ((col - 1) * g.carryBits + t))).eval
        (ProgramCell.read V height row)) := by
    intro col h0 hcol t ht
    have hmul : (col - 1) * g.carryBits + g.carryBits ≤ (g.columns - 1) * g.carryBits := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    exact (hcb' _ (by omega)).1
  have hrel : ∀ col < g.columns,
      2 ^ g.digit * carryIn g (fun t => (here (sc.carry.bit t)).eval
          (ProgramCell.read V height row)) (col + 1) + 2 ^ (g.carryBits - 1) +
        (colSum g.limbDigits col g.limbs g.qDigits
            (fun i => g.modulusLimbs.getD i 0) (qDigit (ProgramCell.read V height row) g sc) +
          if col < g.rDigits then
            spell (fun t => (here (sc.r.bit t)).eval (ProgramCell.read V height row))
              (g.digit * col) (g.rDigitBits col)
          else 0) =
      carryIn g (fun t => (here (sc.carry.bit t)).eval (ProgramCell.read V height row)) col +
        2 ^ g.digit * 2 ^ (g.carryBits - 1) +
        colSum g.limbDigits col g.limbs g.yDigits
          (fun i => spell (fun t => (here (sc.x.bit t)).eval (ProgramCell.read V height row))
            (g.limb * i) (g.limbBits i))
          (fun j => spell (fun t => (here (sc.y.bit t)).eval (ProgramCell.read V height row))
            (g.digit * j) (g.yDigitBits j)) := by
    intro col hcol
    obtain ⟨s₁, hs₁, hchain⟩ := hC.2 col hcol
    have heq := hchain (Vanish.of_le _ (hs₁.trans hCf) hvan)
    obtain ⟨hin, hgin, -⟩ := single_carries (ProgramCell.read V height row) hf sc hF2
      hread hV htypes hGf hvan hcarryBits (le_of_lt hcol)
    obtain ⟨hout, -, hgout⟩ := single_carries (ProgramCell.read V height row) hf sc hF2
      hread hV htypes hGf hvan hcarryBits (col := col + 1) (by omega)
    rw [hgout, hgin, prod_singleItems (ProgramCell.read V height row) g sc _ col
      (fun i => spell (fun t => (here (sc.x.bit t)).eval (ProgramCell.read V height row))
        (g.limb * i) (g.limbBits i)) hd (by omega)
      (fun j => Nat.min_le_right _ _) (fun j => Nat.min_le_right _ _)
      (le_trans (Nat.min_le_right _ _) (by omega))
      (fun j hj s hs => (hyb _ (hypos j hj s hs)).1)
      (fun red hred j hj s hs => hqb red hred _ (hqpos j hj s hs))
      (fun s hs => by
        by_cases hc : col < g.rDigits
        · exact (hrb _ (hrpos col hc s hs)).1
        · exfalso
          have h1 : (32 * g.rWords + g.digit - 1) / g.digit < col + 1 := by
            rw [← hf.rDigits]
            omega
          have h2 := (Nat.div_lt_iff_lt_mul hd).mp h1
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm col g.digit] at h2
          unfold Geometry.rDigitBits present at hs
          omega) hgr.limbs128 hfrob, hflen, hgr.steps] at heq
    refine sides_nat hd32 hlimb96 hf.bound hcol
      (fun i hi => spell_lt _ fun t ht => (hxb _ (hxpos i hi t ht)).1)
      (fun j hj => spell_lt _ fun s hs => (hyb _ (hypos j hj s hs)).1) hgr.limbMax
      (fun j hj => qDigit_lt _ g sc fun red hred s hs => hqb red hred _ (hqpos j hj s hs)) ?_
      hin hout heq
    split_ifs with hc
    · exact spell_lt _ fun s hs => (hrb _ (hrpos col hc s hs)).1
    · positivity
  have hprod := sum_relations (by simp [carryIn]) (by simp [carryIn])
    (fun i hi _ => by
      have hmul : g.limbDigits * i ≤ g.limbDigits * (g.limbs - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have := hgr.xy
      omega)
    hgr.mq hgr.r hrel
  have hX : ∑ i ∈ Finset.range g.limbs, 2 ^ (g.digit * g.limbDigits * i) *
      spell (fun t => (here (sc.x.bit t)).eval (ProgramCell.read V height row))
        (g.limb * i) (g.limbBits i) = wordsValue P row sc.x.phys g.words := by
    have h := sum_spell (b := fun t => (here (sc.x.bit t)).eval (ProgramCell.read V height row))
      (fun t ht => (hxb t ht).2) (T := 32 * g.words) (p := g.limb) (n := g.limbs) le_rfl
      (by rw [hf.limbs]; exact le_cover hlimbPos)
    rw [Nat.mod_eq_of_lt (wordsValue_lt hxw)] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show g.digit * g.limbDigits * i = g.limb * i by rw [hlimb]; ring]
    rfl
  have hY : ∑ j ∈ Finset.range g.yDigits, 2 ^ (g.digit * j) *
      spell (fun t => (here (sc.y.bit t)).eval (ProgramCell.read V height row))
        (g.digit * j) (g.yDigitBits j) = wordsValue P row sc.y.phys g.words := by
    have h := sum_spell (b := fun t => (here (sc.y.bit t)).eval (ProgramCell.read V height row))
      (fun t ht => (hyb t ht).2) (T := 32 * g.words) (p := g.digit) (n := g.yDigits) le_rfl
      (by rw [hf.yDigits]; exact le_cover hd)
    rw [Nat.mod_eq_of_lt (wordsValue_lt hyw)] at h
    exact h
  have hR : ∑ j ∈ Finset.range g.rDigits, 2 ^ (g.digit * j) *
      spell (fun t => (here (sc.r.bit t)).eval (ProgramCell.read V height row))
        (g.digit * j) (g.rDigitBits j) = wordsValue P row sc.r.phys g.rWords := by
    have h := sum_spell (b := fun t => (here (sc.r.bit t)).eval (ProgramCell.read V height row))
      (fun t ht => (hrb t ht).2) (T := 32 * g.rWords) (p := g.digit) (n := g.rDigits) le_rfl
      (by rw [hf.rDigits]; exact le_cover hd)
    rw [Nat.mod_eq_of_lt (wordsValue_lt hrw)] at h
    exact h
  rw [hX, hY, hgr.modulus, hR] at hprod
  exact ⟨_, hprod⟩

/-- Wherever the roots of one-row calls vanish, the words of r hold X·Y mod M, below M. -/
theorem single_row {g : Geometry} (hg : g.OneRow) (hws : ∀ w ∈ g.modulus, w < 2 ^ 32)
    {sc : SingleCols} {red : Reduction} (hred : sc.reduction = some red) {c' : Circ}
    (hc' : c'.Sound)
    (hx : sc.x.count = g.words) (hy : sc.y.count = g.words) (hr : sc.r.count = g.words)
    (hq : red.q.count = g.qWords)
    (hcar : sc.carry.count = ((g.columns - 1) * g.carryBits + 31) / 32)
    (hb : red.borrow.count = g.words)
    (hat : ∀ w ∈ [sc.x, sc.y, sc.r, red.q, sc.carry, red.borrow], w.At c'.sources c'.physical)
    {P V : ℕ → ℕ → GF256} {height row : ℕ}
    (hV : ∀ v, V v row = match (single g (Consts.new g) sc ⟨c', []⟩).circ.sources[v]? with
      | some x => x.read P row | none => 0)
    (htypes : ∀ c (hc : c < (single g (Consts.new g) sc ⟨c', []⟩).circ.physical.length),
      ((single g (Consts.new g) sc ⟨c', []⟩).circ.physical[c]'hc).Contains (P c row))
    (hvan : Vanish (ProgramCell.read V height row)
      (single g (Consts.new g) sc ⟨c', []⟩).roots) :
    wordsValue P row sc.r.phys g.words < limbsValue g.modulus ∧
      wordsValue P row sc.x.phys g.words * wordsValue P row sc.y.phys g.words %
        limbsValue g.modulus = wordsValue P row sc.r.phys g.words := by
  have hd : 0 < g.digit := by have := hg.digit; omega
  obtain ⟨Q, hprod⟩ := single_product hg.toFacts (hg.relations hws) hc' hx hy
    (hr.trans hg.rWords.symm) hcar
    (fun w hw => hat w (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto))
    (fun red' h => by
      rw [hred] at h
      cases h
      exact ⟨hq, hat _ (by simp)⟩) hV htypes hvan
  rw [hg.rWords] at hprod
  have hB := singleBorrows_spec (ProgramCell.read V height row) g sc.r red.borrow
    (singleColumns g (Consts.new g) sc ⟨c', []⟩)
  have hBf : ((List.range g.width).foldl (fun s t => singleBorrow g sc.r red.borrow t s)
      (singleColumns g (Consts.new g) sc ⟨c', []⟩)).Le
      (single g (Consts.new g) sc ⟨c', []⟩) := by
    rw [single_eq, hred]
    exact ((le_spare _ _ _).trans ((le_spare _ _ _).trans (le_spare _ _ _))).trans (le_pin _ _ _)
  obtain ⟨-, hsrc, hphys⟩ := (le_single g hd (Consts.new g) sc ⟨c', []⟩).2.sound hc'
  have hreads := fun w hw => Words.reads ((hat w hw).mono hsrc hphys) hV htypes
  obtain ⟨hrw, -, hrb⟩ := hreads sc.r (by simp)
  obtain ⟨-, -, hbb⟩ := hreads red.borrow (by simp)
  rw [hr] at hrw hrb
  rw [hb] at hbb
  have hR' : wordsValue P row sc.r.phys g.words < 2 ^ g.width := wordsValue_lt hrw
  have hsteps : ∀ t < g.width,
      toNat ((here (sc.r.bit t)).eval (ProgramCell.read V height row)) +
          (if t = 0 then 0 else
            (if t - 1 + 1 < g.width then
              toNat ((here (red.borrow.bit (t - 1))).eval (ProgramCell.read V height row))
            else 0)) ≤
        ((g.rMax.getD (t / 32) 0).testBit (t % 32)).toNat +
          2 * (if t + 1 < g.width then
            toNat ((here (red.borrow.bit t)).eval (ProgramCell.read V height row)) else 0) := by
    intro t ht
    obtain ⟨s₁, hs₁, hP⟩ := hB.2 t ht
    have hstep := borrow_nat (ProgramCell.read V height row) g sc.r red.borrow
      (hP (Vanish.of_le _ (hs₁.trans hBf) hvan)) (hrb t ht).1 (fun _ => (hbb (t - 1) (by
        unfold Geometry.width at ht
        omega)).1)
    by_cases h0 : t = 0
    · simpa [h0] using hstep
    · rw [ite_eq_right h0, ite_eq_left (show t - 1 + 1 < g.width by omega)]
      rw [ite_eq_right h0] at hstep
      exact hstep
  have hwpos : g.width ≠ 0 := by unfold Geometry.width; have := hg.words; omega
  have hchain := chain_le
    (fun t => toNat ((here (sc.r.bit t)).eval (ProgramCell.read V height row)))
    (fun t => ((g.rMax.getD (t / 32) 0).testBit (t % 32)).toNat)
    (fun t => if t + 1 < g.width then
      toNat ((here (red.borrow.bit t)).eval (ProgramCell.read V height row)) else 0) g.width hsteps
  beta_reduce at hchain
  rw [ite_eq_right hwpos, ite_eq_right (show ¬(g.width - 1 + 1 < g.width) by omega), mul_zero,
    add_zero] at hchain
  have hRbits := spell_eq
    (b := fun t => (here (sc.r.bit t)).eval (ProgramCell.read V height row))
    (bound := 32 * g.words) (fun t ht => (hrb t ht).2) 0 g.width (by unfold Geometry.width; omega)
  simp only [spell, zero_add, pow_zero, Nat.div_one] at hRbits
  rw [hRbits, Nat.mod_eq_of_lt hR'] at hchain
  have hrmaxw : ∀ w ∈ g.rMax, w < 2 ^ 32 := by rw [hg.rMax]; exact decrement_lt _ _ hws
  have hAbits : ∑ t ∈ Finset.range g.width, 2 ^ t *
      ((g.rMax.getD (t / 32) 0).testBit (t % 32)).toNat = limbsValue g.rMax % 2 ^ g.width := by
    rw [← sum_testBit]
    exact Finset.sum_congr rfl fun t _ => by rw [← limbBit_eq hrmaxw]; rfl
  rw [hAbits] at hchain
  have hMpos : 1 ≤ limbsValue g.modulus := by
    have h2 := hg.modulusBits
    unfold bitLength bitWidth at h2
    by_contra h
    rw [show limbsValue g.modulus = 0 by omega] at h2
    simp at h2
  have hrmax : limbsValue g.rMax = limbsValue g.modulus - 1 := by
    rw [hg.rMax]
    exact limbsValue_decrement g.modulus le_rfl hMpos hws
  have hRlt : wordsValue P row sc.r.phys g.words < limbsValue g.modulus := by
    have := Nat.mod_le (limbsValue g.rMax) (2 ^ g.width)
    omega
  refine ⟨hRlt, ?_⟩
  rw [hprod, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hRlt]

/-- Wherever the roots of unreduced one-row calls vanish, the words of r hold the product X·Y. -/
theorem whole_row {g : Geometry} (hg : g.Whole) {sc : SingleCols} (hred : sc.reduction = none)
    {c' : Circ} (hc' : c'.Sound)
    (hx : sc.x.count = g.words) (hy : sc.y.count = g.words) (hr : sc.r.count = g.rWords)
    (hcar : sc.carry.count = ((g.columns - 1) * g.carryBits + 31) / 32)
    (hat : ∀ w ∈ [sc.x, sc.y, sc.r, sc.carry], w.At c'.sources c'.physical)
    {P V : ℕ → ℕ → GF256} {height row : ℕ}
    (hV : ∀ v, V v row = match (single g (Consts.new g) sc ⟨c', []⟩).circ.sources[v]? with
      | some x => x.read P row | none => 0)
    (htypes : ∀ c (hc : c < (single g (Consts.new g) sc ⟨c', []⟩).circ.physical.length),
      ((single g (Consts.new g) sc ⟨c', []⟩).circ.physical[c]'hc).Contains (P c row))
    (hvan : Vanish (ProgramCell.read V height row)
      (single g (Consts.new g) sc ⟨c', []⟩).roots) :
    wordsValue P row sc.x.phys g.words * wordsValue P row sc.y.phys g.words =
      wordsValue P row sc.r.phys g.rWords := by
  obtain ⟨Q, hprod⟩ := single_product hg.toFacts hg.relations hc' hx hy hr hcar hat
    (fun red h => by rw [hred] at h; cases h) hV htypes hvan
  simpa [hg.modulus, limbsValue] using hprod

/-! ## Keys on the bus -/

/-- The integer that `count` words of key `k` spell, starting at word `start`. -/
def keyValue (k : List GF256) (start count : ℕ) : ℕ :=
  limbsValue (((k.drop start).take count).map toNat)

/-- The modulus of key `k` under `p`, the fixed one or the key's
fourth group of words, and 0 when `p` does not reduce. -/
def keyModulus (p : Params) (k : List GF256) : ℕ :=
  match p.modulus with
  | .fixed ws => limbsValue ws
  | .onBus => keyValue k (3 * p.words) p.words
  | .unreduced => 0

/-- The words of key `k` spell X, Y and R, with R the whole product X·Y when
`p` does not reduce, and otherwise R below M and equal to X·Y mod M. -/
def Answers (p : Params) (k : List GF256) : Prop :=
  match p.modulus with
  | .unreduced => keyValue k 0 p.words * keyValue k p.words p.words =
      keyValue k (2 * p.words) (2 * p.words)
  | .fixed _ | .onBus => keyValue k (2 * p.words) p.words < keyModulus p k ∧
      keyValue k 0 p.words * keyValue k p.words p.words % keyModulus p k =
        keyValue k (2 * p.words) p.words

theorem spec_slots (cols : Cols) :
    (spec cols).slots = cols.busValues.map Slot.column ++ [.emitRank] := by
  have h : ∀ l : List ℕ, (l.map BusSource.column).flatMap BusSource.slots = l.map Slot.column :=
    fun l => by induction l <;> simp_all [BusSource.slots]
  simp [spec, BusSpec.slots, List.flatMap_append, h, BusSource.slots]

theorem keyValue_words {k : List GF256} {V P : ℕ → ℕ → GF256} {row : ℕ} (pre : List ℕ)
    (w : Words) (post : List GF256)
    (hk : k = pre.map (V · row) ++ (w.cols.map (V · row) ++ post))
    (hw : ∀ j < w.count, V (w.whole + j) row = P (w.phys + j) row) :
    keyValue k pre.length w.count = wordsValue P row w.phys w.count := by
  subst hk
  rw [keyValue, List.drop_left' (List.length_map _), List.take_left' (by simp [Words.cols])]
  simp only [Words.cols, List.map_map, wordsValue]
  congr 1
  exact List.map_congr_left fun j hj => by
    simp only [Function.comp, hw j (List.mem_range.mp hj)]

theorem keyValue_cols {k : List GF256} {V : ℕ → ℕ → GF256} {row start count : ℕ}
    (pre cols : List ℕ) (post : List GF256)
    (hk : k = pre.map (V · row) ++ (cols.map (V · row) ++ post)) (hs : pre.length = start)
    (hc : cols.length = count) : keyValue k start count = colsValue V row cols := by
  subst hk hs hc
  rw [keyValue, List.drop_left' (List.length_map _), List.take_left' (List.length_map _)]
  simp only [colsValue, List.map_map]
  rfl

/-! ## The one-row table -/

/-- For calls of one row, `Decl.declare` lays out word groups of the sizes
`single` reads, q and the borrows among them when the table reduces. -/
theorem declare_single {g : Geometry} (hs : g.shape = .single) :
    ∃ sc : SingleCols, (Decl.declare g ⟨[], 0, none, []⟩).1 = .single sc ∧
      (Decl.declare g ⟨[], 0, none, []⟩).2.Sound ∧
      sc.x.count = g.words ∧ sc.y.count = g.words ∧ sc.r.count = g.rWords ∧
      sc.carry.count = ((g.columns - 1) * g.carryBits + 31) / 32 ∧
      (∀ w ∈ [sc.x, sc.y, sc.r, sc.carry],
        w.At (Decl.declare g ⟨[], 0, none, []⟩).2.sources
          (Decl.declare g ⟨[], 0, none, []⟩).2.physical) ∧
      (g.reduces = true → ∃ red, sc.reduction = some red ∧ red.q.count = g.qWords ∧
        red.borrow.count = g.words ∧ ∀ w ∈ [red.q, red.borrow],
          w.At (Decl.declare g ⟨[], 0, none, []⟩).2.sources
            (Decl.declare g ⟨[], 0, none, []⟩).2.physical) ∧
      (g.reduces = false → sc.reduction = none) := by
  simp only [Decl.declare, hs]
  obtain ⟨h1, n1, -, -, a1⟩ := Decl.words_spec Circ.sound_empty g.words
  obtain ⟨h2, n2, s2, p2, a2⟩ := Decl.words_spec h1 g.words
  obtain ⟨h3, n3, s3, p3, a3⟩ := Decl.words_spec h2 g.rWords
  cases hred : g.reduces with
  | true =>
    obtain ⟨h4, n4, s4, p4, a4⟩ := Decl.words_spec h3 g.qWords
    obtain ⟨h5, n5, s5, p5, a5⟩ := Decl.words_spec h4 (((g.columns - 1) * g.carryBits + 31) / 32)
    obtain ⟨h6, n6, s6, p6, a6⟩ := Decl.words_spec h5 g.words
    obtain ⟨h7, s7, p7, -⟩ := Decl.flag_spec h6
    refine ⟨_, rfl, h7, n1, n2, n3, n5, ?_, fun _ => ⟨_, rfl, n4, n6, ?_⟩, fun h => by cases h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨a1.mono (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
          (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans p7))))),
        a2.mono (s3.trans (s4.trans (s5.trans (s6.trans s7)))) (p3.trans (p4.trans (p5.trans
          (p6.trans p7)))),
        a3.mono (s4.trans (s5.trans (s6.trans s7))) (p4.trans (p5.trans (p6.trans p7))),
        a5.mono (s6.trans s7) (p6.trans p7)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨a4.mono (s5.trans (s6.trans s7)) (p5.trans (p6.trans p7)), a6.mono s7 p7⟩
  | false =>
    obtain ⟨h5, n5, s5, p5, a5⟩ := Decl.words_spec h3 (((g.columns - 1) * g.carryBits + 31) / 32)
    obtain ⟨h7, s7, p7, -⟩ := Decl.flag_spec h5
    refine ⟨_, rfl, h7, n1, n2, n3, n5, ?_, fun h => (by cases h), fun _ => rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨a1.mono (s2.trans (s3.trans (s5.trans s7))) (p2.trans (p3.trans (p5.trans p7))),
      a2.mono (s3.trans (s5.trans s7)) (p3.trans (p5.trans p7)),
      a3.mono (s5.trans s7) (p5.trans p7), a5.mono s7 p7⟩

/-- When the table holds for calls of one row, the key of each row spells R = X·Y
in a table that does not reduce, and R = X·Y mod M below M in one that does. -/
theorem single_answers {p : Params} {calls : ℕ} {t : Table} (ht : table p calls = some t)
    {g : Geometry} (hgeo : Geometry.new p = some g) (hs : g.shape = .single)
    (hws : ∀ ws, p.modulus = .fixed ws → ∀ w ∈ ws, w < 2 ^ 32)
    {P : ℕ → ℕ → GF256} {n : ℕ} {pub : List GF256} (hh : t.Holds P n pub)
    {e : Endpoint} (he : (e.busId, e.spec) ∈ t.buses) (hV : e.V = t.virtualTrace P)
    {x : ℕ} (hx : x < 2 ^ n) : Answers p (e.key x) := by
  obtain ⟨hwords, hsingle, -⟩ := Geometry.new_spec hgeo
  obtain ⟨sc, hdecl, hc', hxc, hyc, hrc, hcc, hat, hsome, hnone⟩ := declare_single hs
  have hd : 0 < g.digit := by
    rcases hsingle hs with ⟨-, hg⟩ | ⟨-, hg⟩ <;> (have := hg.digit; omega)
  set c' := (Decl.declare g ⟨[], 0, none, []⟩).2
  have hdecl' : Decl.declare g ⟨[], 0, none, []⟩ = (.single sc, c') := Prod.ext hdecl rfl
  have hbuild : build g (Consts.new g) = (.single sc,
      (single g (Consts.new g) sc ⟨c', []⟩).circ.flush,
      (single g (Consts.new g) sc ⟨c', []⟩).roots) := by
    rw [build, hdecl']
    rfl
  unfold table at ht
  rw [hgeo] at ht
  dsimp only [bind, Option.bind] at ht
  cases hrows : tableRows g calls with
  | none => rw [hrows] at ht; cases ht
  | some rows =>
    rw [hrows] at ht
    dsimp only at ht
    rw [hbuild] at ht
    obtain rfl := Option.some.inj ht
    set s := single g (Consts.new g) sc ⟨c', []⟩
    have hV' : ∀ v, e.V v x = match s.circ.sources[v]? with
        | some y => y.read P x | none => 0 := fun v => by rw [hV]; rfl
    have htypes : ∀ c (hc : c < s.circ.physical.length),
        (s.circ.physical[c]'hc).Contains (P c x) :=
      fun c hc => hh.1 c hc x hx
    have hvan : Vanish (ProgramCell.read e.V (2 ^ n) x) s.roots := by
      rw [hV]
      exact (holds_emit _ _ _).mp hh.2.1 x hx
    simp only [List.mem_singleton, Prod.mk.injEq] at he
    have hkey : e.key x = (sc.x.cols ++ sc.y.cols ++ sc.r.cols).map (e.V · x) ++ [e.clock x] := by
      simp only [Endpoint.key, he.2, spec_slots, Cols.busValues, List.map_append, List.map_map]
      rfl
    obtain ⟨-, hsrc, hphys⟩ := (le_single g hd (Consts.new g) sc ⟨c', []⟩).2.sound hc'
    have hwhole := fun w hw => (Words.reads ((hat w hw).mono hsrc hphys) hV' htypes).2.1
    have hlen : ∀ w : Words, w.cols.length = w.count := fun w => by simp [Words.cols]
    have hX : keyValue (e.key x) 0 p.words = wordsValue P x sc.x.phys g.words := by
      rw [← hwords, ← hxc]
      exact keyValue_words [] sc.x _ (by rw [hkey]; simp; rfl) (hwhole sc.x (by simp))
    have hY : keyValue (e.key x) p.words p.words = wordsValue P x sc.y.phys g.words := by
      rw [show p.words = sc.x.cols.length by rw [hlen, hxc, hwords]]
      nth_rw 2 [show sc.x.cols.length = sc.y.count by rw [hlen, hxc, hyc]]
      rw [← hyc]
      exact keyValue_words sc.x.cols sc.y _ (by rw [hkey]; simp; rfl) (hwhole sc.y (by simp))
    have hR : keyValue (e.key x) (2 * p.words) g.rWords = wordsValue P x sc.r.phys g.rWords := by
      rw [show 2 * p.words = (sc.x.cols ++ sc.y.cols).length by
          simp [hlen, hxc, hyc, hwords]; ring, ← hrc]
      exact keyValue_words (sc.x.cols ++ sc.y.cols) sc.r _ (by rw [hkey]; simp; rfl)
        (hwhole sc.r (by simp))
    rcases hsingle hs with ⟨hmod, hg⟩ | ⟨hmod, hg⟩
    · obtain ⟨red, hred, hqc, hbc, hat'⟩ := hsome hg.reduces
      obtain ⟨hlt, heq⟩ := single_row hg (hws _ hmod) hred hc' hxc hyc (hrc.trans hg.rWords)
        hqc hcc hbc (fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
          exacts [hat _ (by simp), hat _ (by simp), hat _ (by simp), hat' _ (by simp),
            hat _ (by simp), hat' _ (by simp)]) hV' htypes hvan
      have hR' : keyValue (e.key x) (2 * p.words) p.words = wordsValue P x sc.r.phys g.words := by
        rw [← hg.rWords, ← hR, hg.rWords, hwords]
      simp only [Answers, keyModulus, hmod]
      rw [hX, hY, hR']
      exact ⟨hlt, heq⟩
    · have heq := whole_row hg (hnone hg.reduces) hc' hxc hyc hrc hcc hat hV' htypes hvan
      have hR' : keyValue (e.key x) (2 * p.words) (2 * p.words) =
          wordsValue P x sc.r.phys g.rWords := by
        rw [← hR, hg.rWords, hwords]
      simp only [Answers, hmod]
      rw [hX, hY, hR']
      exact heq

/-- On each row without a call of a table of calls of one row, at any
height, a table with the same roots spells X = Y = R = 0 in its key. -/
theorem single_idle {p : Params} {calls : ℕ} {t u : Table} (ht : table p calls = some t)
    (hu : t.SameRoots u) {g : Geometry} (hgeo : Geometry.new p = some g)
    (hs : g.shape = .single) (hws : ∀ ws, p.modulus = .fixed ws → ∀ w ∈ ws, w < 2 ^ 32)
    {P : ℕ → ℕ → GF256} {n : ℕ} {pub : List GF256} (hh : u.Holds P n pub)
    {e : Endpoint} (he : (e.busId, e.spec) ∈ u.buses) (hV : e.V = u.virtualTrace P)
    {x : ℕ} (hx : x < 2 ^ n) (hmult : e.mult x = 0) :
    keyValue (e.key x) 0 p.words = 0 ∧ keyValue (e.key x) p.words p.words = 0 ∧
      keyValue (e.key x) (2 * p.words) (resultWords p) = 0 := by
  have hht := (hu.holds_iff P n pub).mpr hh
  obtain ⟨ast, rfl, -⟩ := hu
  have hans := single_answers ht hgeo hs hws hht he hV hx
  obtain ⟨hwords, hsingle, -⟩ := Geometry.new_spec hgeo
  obtain ⟨sc, hdecl, hc', hxc, hyc, -, -, hat, -, -⟩ := declare_single hs
  have hd : 0 < g.digit := by
    rcases hsingle hs with ⟨-, hg⟩ | ⟨-, hg⟩ <;> (have := hg.digit; omega)
  set c' := (Decl.declare g ⟨[], 0, none, []⟩).2
  have hdecl' : Decl.declare g ⟨[], 0, none, []⟩ = (.single sc, c') := Prod.ext hdecl rfl
  have hbuild : build g (Consts.new g) = (.single sc,
      (single g (Consts.new g) sc ⟨c', []⟩).circ.flush,
      (single g (Consts.new g) sc ⟨c', []⟩).roots) := by
    rw [build, hdecl']
    rfl
  unfold table at ht
  rw [hgeo] at ht
  dsimp only [bind, Option.bind] at ht
  cases hrows : tableRows g calls with
  | none => rw [hrows] at ht; cases ht
  | some rows =>
    rw [hrows] at ht
    dsimp only at ht
    rw [hbuild] at ht
    obtain rfl := Option.some.inj ht
    have hV' : ∀ v, e.V v x = match (single g (Consts.new g) sc ⟨c', []⟩).circ.sources[v]? with
        | some y => y.read P x | none => 0 := fun v => by rw [hV]; rfl
    have htypes : ∀ c (hc : c < (single g (Consts.new g) sc ⟨c', []⟩).circ.physical.length),
        ((single g (Consts.new g) sc ⟨c', []⟩).circ.physical[c]'hc).Contains (P c x) :=
      fun c hc => hht.1 c hc x hx
    have hvan : Vanish (ProgramCell.read e.V (2 ^ n) x)
        (single g (Consts.new g) sc ⟨c', []⟩).roots := by
      rw [hV]
      exact (holds_emit _ _ _).mp hht.2.1 x hx
    simp only [List.mem_singleton, Prod.mk.injEq] at he
    have hkey : e.key x = (sc.x.cols ++ sc.y.cols ++ sc.r.cols).map (e.V · x) ++ [e.clock x] := by
      simp only [Endpoint.key, he.2, spec_slots, Cols.busValues, List.map_append, List.map_map]
      rfl
    have hemit : e.V sc.emit.col x = 0 := by
      simpa [Endpoint.mult, he.2, spec, Cols.emit] using hmult
    obtain ⟨-, hsrc, hphys⟩ := (le_single g hd (Consts.new g) sc ⟨c', []⟩).2.sound hc'
    have hreads := fun w hw => Words.cols_reads ((hat w hw).mono hsrc hphys) hV' htypes
    rw [single_eq] at hvan
    have hz := pin_zero _ hvan
      (by
        rw [Lin.eval_plus _ (by simp [Lin.const]) (by simp [Lin.cell]), Lin.eval_const,
          Lin.eval_cell, here_eval, hemit, add_zero, ofNat_one]
        exact one_ne_zero)
      (fun w hw => by
        obtain ⟨col, -, rfl⟩ := List.mem_map.mp hw
        simp [Lin.cell])
      (fun w hw => by
        obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp hw
        rw [Lin.eval_cell, here_eval]
        rcases List.mem_append.mp hcol with h | h
        · exact (hreads sc.x (by simp)).1 col h
        · exact (hreads sc.y (by simp)).1 col h)
    have hzero : ∀ col ∈ sc.x.cols ++ sc.y.cols, e.V col x = 0 := fun col hcol => by
      have := hz _ (List.mem_map_of_mem hcol)
      rwa [Lin.eval_cell, here_eval] at this
    have hlen : ∀ w : Words, w.cols.length = w.count := fun w => by simp [Words.cols]
    have hXc : keyValue (e.key x) 0 p.words = colsValue e.V x sc.x.cols :=
      keyValue_cols [] sc.x.cols _ (by rw [hkey]; simp; rfl) rfl (by rw [hlen, hxc, hwords])
    have hYc : keyValue (e.key x) p.words p.words = colsValue e.V x sc.y.cols :=
      keyValue_cols sc.x.cols sc.y.cols _ (by rw [hkey]; simp; rfl)
        (by rw [hlen, hxc, hwords]) (by rw [hlen, hyc, hwords])
    have hX : keyValue (e.key x) 0 p.words = 0 := by
      rw [hXc]
      exact colsValue_zero fun col hc => hzero col (List.mem_append_left _ hc)
    have hY : keyValue (e.key x) p.words p.words = 0 := by
      rw [hYc]
      exact colsValue_zero fun col hc => hzero col (List.mem_append_right _ hc)
    refine ⟨hX, hY, ?_⟩
    cases hm : p.modulus with
    | unreduced =>
      simp only [Answers, resultWords, hm] at hans ⊢
      rw [hX, zero_mul] at hans
      exact hans.symm
    | fixed ws =>
      simp only [Answers, keyModulus, resultWords, hm] at hans ⊢
      rw [hX, zero_mul, Nat.zero_mod] at hans
      exact hans.2.symm
    | onBus =>
      simp only [Answers, keyModulus, resultWords, hm] at hans ⊢
      rw [hX, zero_mul, Nat.zero_mod] at hans
      exact hans.2.symm

/-! ## Cells of calls of several rows -/

/-- Cell `e` of the chain over the head bits of `w` holds x to their integer, squared e times. -/
theorem frob_value (read : ProgramCell → GF256) {g : Geometry} (hd : 0 < g.digit)
    (w : Words) {bases : List ℕ} {x : GF256} (hn : g.limb ≤ bases.length)
    (hlt : ∀ t < g.limb, bases.getD t 0 < 2 ^ 128)
    (hx : ∀ t < g.limb, (ofNat (bases.getD t 0) : GF256) = x ^ 2 ^ t) {s fin : State}
    (hle : (frobeniusChain g ((List.range g.limb).map fun t => here (w.bit t)) bases s).2.Le fin)
    (hvan : Vanish read fin.roots) (hb : ∀ t < g.limb, IsBit ((here (w.bit t)).eval read)) :
    ∀ e < g.digit,
      ((frobeniusChain g ((List.range g.limb).map fun t => here (w.bit t)) bases s).1.getD e
        (here 0)).eval read =
          (x ^ spell (fun t => (here (w.bit t)).eval read) 0 g.limb) ^ 2 ^ e := by
  intro e he
  have hv := (frobeniusChain_spec read g hd _ bases s).2 (Vanish.of_le read hle hvan)
  rw [getD_of_map_eq _ hv he]
  have := prod_bits_zip read w 0 g.limb hn hlt hx (fun t ht => by simpa using hb t ht)
  simp only [Nat.zero_add] at this
  rw [← this, List.map_map]
  rfl

/-- Each carry c of the row reads as G^c through `basis` and as G^(2^d·c) through `frobBasis`. -/
theorem carries_value (read : ProgramCell → GF256) {g : Geometry} (hg : g.Facts)
    (w : Words) (off : ℕ → ℕ) (n : ℕ) {s fin : State} (hs : s.circ.Sound)
    {P V : ℕ → ℕ → GF256} {r : ℕ} (hread : ∀ col, (here col).eval read = V col r)
    (hV : ∀ v, V v r = match fin.circ.sources[v]? with | some x => x.read P r | none => 0)
    (htypes : ∀ c (hc : c < fin.circ.physical.length), (fin.circ.physical[c]'hc).Contains (P c r))
    (hle : (mapState (fun u s => carry g (Consts.new g) w (off u) s) (List.range n) s).2.Le fin)
    (hvan : Vanish read fin.roots)
    (hbits : ∀ u < n, ∀ t < g.carryBits, IsBit ((here (w.bit (off u + t))).eval read)) :
    ∀ u < n,
      (Lin.coords ((mapState (fun u s => carry g (Consts.new g) w (off u) s) (List.range n)
          s).1.getD u 0) (Consts.new g).basis).eval read =
        generator256 ^ spell (fun t => (here (w.bit t)).eval read) (off u) g.carryBits ∧
      (Lin.coords ((mapState (fun u s => carry g (Consts.new g) w (off u) s) (List.range n)
          s).1.getD u 0) (Consts.new g).frobBasis).eval read =
        generator256 ^ (2 ^ g.digit *
          spell (fun t => (here (w.bit t)).eval read) (off u) g.carryBits) := by
  intro u hu
  obtain ⟨-, hall⟩ := mapState_spec (fun u s => carry g (Consts.new g) w (off u) s)
    (fun u b s₀ s₁ => carry g (Consts.new g) w (off u) s₀ = (b, s₁))
    (fun u s => ⟨(carry_spec (fun _ => 0) g (Consts.new g) w (off u) s).2.1, rfl⟩)
    (List.range n) s
  obtain ⟨b, s₀, s₁, hb, h₀, h₁, heq⟩ := hall u u (List.getElem?_range hu)
  obtain ⟨hst, -, hgrow, hval⟩ := carry_spec read g (Consts.new g) w (off u) s₀
  have hbget : (mapState (fun u s => carry g (Consts.new g) w (off u) s) (List.range n)
      s).1.getD u 0 = s₀.circ.numVirtual := by
    have hb1 : (carry g (Consts.new g) w (off u) s₀).1 = b := congrArg Prod.fst heq
    rw [List.getD_eq_getElem?_getD, hb, Option.getD_some, ← hb1, hst]
  have hle' : (carry g (Consts.new g) w (off u) s₀).2.Le fin := by
    rw [heq]
    exact h₁.trans hle
  rw [hbget]
  exact carry_value read hg w (off u) (h₀.2.sound hs).1 hgrow hle' hval hread hV htypes hvan
    (hbits u hu)

/-- Slot `j` closes its column of the product or hands its partial product to the next row. -/
theorem slot_value (read : ProgramCell → GF256) {g : Geometry} (hdig : g.digit < 128)
    (c : SystolicCols) (uIn ownIn : ℕ) (f h : List Cell) (own : List ℕ) (j : ℕ) (s fin : State)
    (hle : (slot g (Consts.new g) c uIn ownIn f h own j s).2.Le fin)
    (hvan : Vanish read fin.roots) {x z : GF256}
    (hf : ∀ t < g.digit, (f.getD t (here 0)).eval read = x ^ 2 ^ t)
    (hh : ∀ t < g.digit, (h.getD t (here 0)).eval read = z ^ 2 ^ t)
    (hy : j < g.yDigits → ∀ t < g.yDigitBits j,
      IsBit ((here (c.y.bit (g.digit * j + t))).eval read))
    (hq : j < g.qDigits → ∀ t < g.qDigitBits j,
      IsBit ((here (c.q.bit (g.digit * j + t))).eval read)) :
    (j < g.limbDigits → (∀ t < g.digit, IsBit ((here (c.r.bit (g.digit * j + t))).eval read)) →
      (Lin.coords (own.getD j 0) (Consts.new g).frobBasis).eval read =
        (if j < g.slots - g.limbDigits then (here (uIn + j)).eval read else 1) *
          ((if j < g.yDigits then
              x ^ spell (fun t => (here (c.y.bit t)).eval read) (g.digit * j) (g.yDigitBits j)
            else 1) *
            (if j < g.qDigits then
              z ^ spell (fun t => (here (c.q.bit t)).eval read) (g.digit * j) (g.qDigitBits j)
            else 1)) *
          ((if j = 0 then Lin.cell (here ownIn)
            else Lin.coords (own.getD (j - 1) 0) (Consts.new g).basis).scaled
              (Consts.new g).kappa).eval read *
          generator256⁻¹ ^ spell (fun t => (here (c.r.bit t)).eval read) (g.digit * j)
            g.digit) ∧
    (g.limbDigits ≤ j → ∃ cell, (slot g (Consts.new g) c uIn ownIn f h own j s).1 = some cell ∧
      cell.eval read =
        (if j < g.slots - g.limbDigits then (here (uIn + j)).eval read else 1) *
          ((if j < g.yDigits then
              x ^ spell (fun t => (here (c.y.bit t)).eval read) (g.digit * j) (g.yDigitBits j)
            else 1) *
            (if j < g.qDigits then
              z ^ spell (fun t => (here (c.q.bit t)).eval read) (g.digit * j) (g.qDigitBits j)
            else 1))) := by
  have hU : ((if j < g.slots - g.limbDigits then [Lin.cell (here (uIn + j))] else []).map
      (Lin.eval read)).prod =
      if j < g.slots - g.limbDigits then (here (uIn + j)).eval read else 1 := by
    split_ifs <;> simp [Lin.eval_cell]
  have hY : ((if j < g.yDigits then
      (List.range (g.yDigitBits j)).map fun t =>
        Item.factor ⟨here (c.y.bit (g.digit * j + t)), .cell (f.getD t (here 0))⟩
      else []).map (Item.eval read)).prod =
      if j < g.yDigits then
        x ^ spell (fun t => (here (c.y.bit t)).eval read) (g.digit * j) (g.yDigitBits j)
      else 1 := by
    split_ifs with hj
    · exact prod_cellFactors read c.y _ _ (hy hj) fun t ht =>
        hf t (lt_of_lt_of_le ht (Nat.min_le_right _ _))
    · rfl
  have hQ : ((if j < g.qDigits then
      (List.range (g.qDigitBits j)).map fun t =>
        Item.factor ⟨here (c.q.bit (g.digit * j + t)), .cell (h.getD t (here 0))⟩
      else []).map (Item.eval read)).prod =
      if j < g.qDigits then
        z ^ spell (fun t => (here (c.q.bit t)).eval read) (g.digit * j) (g.qDigitBits j)
      else 1 := by
    split_ifs with hj
    · exact prod_cellFactors read c.q _ _ (hq hj) fun t ht =>
        hh t (lt_of_lt_of_le ht (Nat.min_le_right _ _))
    · rfl
  refine ⟨fun hj hr => ?_, fun hj => ?_⟩
  · simp only [slot, hj, ↓reduceIte] at hle
    have := (chain_spec read g (Consts.new g) _ _ _ s).2 (Vanish.of_le read hle hvan)
    simp only [Out.lin] at this
    have hR : (((List.range g.digit).map fun t =>
        Item.factor ⟨here (c.r.bit (g.digit * j + t)), .const (npow2.getD t 0 ^^^ 1)⟩).map
          (Item.eval read)).prod =
        generator256⁻¹ ^ spell (fun t => (here (c.r.bit t)).eval read) (g.digit * j) g.digit :=
      prod_bitFactors read c.r.head _ _ (fun t => npow2.getD t 0) hr (fun _ _ => npow2_lt)
        fun t ht => by rw [ofNat_npow2 (by omega), inv_pow]
    rw [this, List.map_append, List.map_append, List.map_append, List.prod_append,
      List.prod_append, List.prod_append, hU, hY, hQ, hR]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Item.eval,
      mul_assoc]
  · have hn : ¬j < g.limbDigits := by omega
    simp only [slot, hn, ↓reduceIte] at hle ⊢
    refine ⟨_, rfl, ?_⟩
    rw [(chainCell_spec read g _ _ s).2 (Vanish.of_le read hle hvan), List.map_append,
      List.prod_append, hU, hY, hQ]

/-- The equations of `slot_value` hold for every slot of the row at once. -/
theorem slots_value (read : ProgramCell → GF256) {g : Geometry} (hdig : g.digit < 128)
    (c : SystolicCols) (uIn ownIn : ℕ) (f h : List Cell) (own : List ℕ) {s fin : State}
    (hle : (mapState (slot g (Consts.new g) c uIn ownIn f h own) (List.range g.slots) s).2.Le fin)
    (hvan : Vanish read fin.roots) {x z : GF256}
    (hf : ∀ t < g.digit, (f.getD t (here 0)).eval read = x ^ 2 ^ t)
    (hh : ∀ t < g.digit, (h.getD t (here 0)).eval read = z ^ 2 ^ t)
    (hy : ∀ j < g.yDigits, ∀ t < g.yDigitBits j,
      IsBit ((here (c.y.bit (g.digit * j + t))).eval read))
    (hq : ∀ j < g.qDigits, ∀ t < g.qDigitBits j,
      IsBit ((here (c.q.bit (g.digit * j + t))).eval read))
    (hr : ∀ j < g.limbDigits, ∀ t < g.digit,
      IsBit ((here (c.r.bit (g.digit * j + t))).eval read)) (j : ℕ) (hj : j < g.slots) :
    (j < g.limbDigits →
      (Lin.coords (own.getD j 0) (Consts.new g).frobBasis).eval read =
        (if j < g.slots - g.limbDigits then (here (uIn + j)).eval read else 1) *
          ((if j < g.yDigits then
              x ^ spell (fun t => (here (c.y.bit t)).eval read) (g.digit * j) (g.yDigitBits j)
            else 1) *
            (if j < g.qDigits then
              z ^ spell (fun t => (here (c.q.bit t)).eval read) (g.digit * j) (g.qDigitBits j)
            else 1)) *
          ((if j = 0 then Lin.cell (here ownIn)
            else Lin.coords (own.getD (j - 1) 0) (Consts.new g).basis).scaled
              (Consts.new g).kappa).eval read *
          generator256⁻¹ ^ spell (fun t => (here (c.r.bit t)).eval read) (g.digit * j)
            g.digit) ∧
    (g.limbDigits ≤ j → ∃ cell, (mapState (slot g (Consts.new g) c uIn ownIn f h own)
        (List.range g.slots) s).1.getD j none = some cell ∧
      cell.eval read =
        (if j < g.slots - g.limbDigits then (here (uIn + j)).eval read else 1) *
          ((if j < g.yDigits then
              x ^ spell (fun t => (here (c.y.bit t)).eval read) (g.digit * j) (g.yDigitBits j)
            else 1) *
            (if j < g.qDigits then
              z ^ spell (fun t => (here (c.q.bit t)).eval read) (g.digit * j) (g.qDigitBits j)
            else 1))) := by
  obtain ⟨-, hall⟩ := mapState_spec (slot g (Consts.new g) c uIn ownIn f h own)
    (fun j b s₀ s₁ => slot g (Consts.new g) c uIn ownIn f h own j s₀ = (b, s₁))
    (fun j s => ⟨le_slot g _ c uIn ownIn f h own j s, rfl⟩)
    (List.range g.slots) s
  obtain ⟨b, s₀, s₁, hb, -, h₁, heq⟩ := hall j j (List.getElem?_range hj)
  have hle' : (slot g (Consts.new g) c uIn ownIn f h own j s₀).2.Le fin := by
    rw [heq]
    exact h₁.trans hle
  obtain ⟨hown, hcell⟩ := slot_value read hdig c uIn ownIn f h own j s₀ fin hle' hvan hf hh
    (hy j) (hq j)
  refine ⟨fun hjm => hown hjm (hr j hjm), fun hjm => ?_⟩
  obtain ⟨cell, hc, hv⟩ := hcell hjm
  refine ⟨cell, ?_, hv⟩
  have hb1 : (slot g (Consts.new g) c uIn ownIn f h own j s₀).1 = b := congrArg Prod.fst heq
  rw [List.getD_eq_getElem?_getD, hb, Option.getD_some, ← hb1, hc]

theorem eval_scaled_cell (read : ProgramCell → GF256) (c : Cell) {m : ℕ} (hm : m < 2 ^ 128) :
    ((Lin.cell c).scaled m).eval read = c.eval read * ofNat m := by
  rw [Lin.eval_scaled read (by simp [Lin.cell]) (by simp [Lin.cell]) hm, Lin.eval_cell]

/-- The integer that the bits of carry `u` spell on row `r`. -/
def carryAt (g : Geometry) (sc : SystolicCols) (V : ℕ → ℕ → GF256) (r u : ℕ) : ℕ :=
  spell (fun t => V (sc.carry.bit t) r) (u * g.carryBits) g.carryBits

/-- The limb that the head bits of `sh` spell on row `r`. -/
def headAt (g : Geometry) (sh : Shift) (V : ℕ → ℕ → GF256) (r : ℕ) : ℕ :=
  spell (fun t => V (sh.bit t) r) 0 g.limb

/-- Digit `j` of y as its bits spell it on row `r`, zero past the digits of y. -/
def yDigitAt (g : Geometry) (sc : SystolicCols) (V : ℕ → ℕ → GF256) (r j : ℕ) : ℕ :=
  if j < g.yDigits then spell (fun t => V (sc.y.bit t) r) (g.digit * j) (g.yDigitBits j) else 0

/-- Digit `j` of the quotient q on row `r`, or zero where q has no such digit. -/
def qDigitAt (g : Geometry) (sc : SystolicCols) (V : ℕ → ℕ → GF256) (r j : ℕ) : ℕ :=
  if j < g.qDigits then spell (fun t => V (sc.q.bit t) r) (g.digit * j) (g.qDigitBits j) else 0

/-- The value slot `j` computes on row `r`, its input times the powers of G its digits select. -/
noncomputable def slotValue (g : Geometry) (sc : SystolicCols) (u0 : ℕ) (V : ℕ → ℕ → GF256)
    (r j : ℕ) : GF256 :=
  (if j < g.slots - g.limbDigits then V (u0 + j) r else 1) *
    (generator256 ^ (headAt g sc.x V r * yDigitAt g sc V r j) *
      generator256⁻¹ ^ (headAt g sc.m V r * qDigitAt g sc V r j))

/-- The factor κ that every carry step multiplies in, as G^(2^(β+d)) over G^(2^β). -/
noncomputable def kappaG (g : Geometry) : GF256 :=
  generator256 ^ 2 ^ (g.carryBits - 1 + g.digit) * (generator256 ^ 2 ^ (g.carryBits - 1))⁻¹

/-- The equations the roots of `systolic` force on one row and the row after it. -/
structure SystolicRow (g : Geometry) (sc : SystolicCols) (ins : ℕ × ℕ × ℕ × ℕ)
    (V : ℕ → ℕ → GF256) (r nxt : ℕ) : Prop where
  own : ∀ j < g.limbDigits, generator256 ^ (2 ^ g.digit * carryAt g sc V r j) =
    slotValue g sc ins.1 V r j *
      ((if j = 0 then V ins.2.2.1 r else generator256 ^ carryAt g sc V r (j - 1)) * kappaG g) *
      generator256⁻¹ ^ spell (fun t => V (sc.r.bit t) r) (g.digit * j) g.digit
  tail : ∀ p < g.limbDigits,
    generator256 ^ (2 ^ g.digit * carryAt g sc V r (g.limbDigits + p)) = V (ins.2.1 + p) r *
      ((if p = 0 then V ins.2.2.2 r
        else generator256 ^ carryAt g sc V r (g.limbDigits + (p - 1))) * kappaG g)
  carryLt : ∀ u < 2 * g.limbDigits, carryAt g sc V r u < 2 ^ g.carryBits
  top : V sc.last.col r * (1 + V (sc.borrow.bit (g.limb - 1)) r) = 0
  close : V sc.last.col r *
    (generator256 ^ carryAt g sc V r (g.limbDigits + (g.limbDigits - 1)) +
      generator256 ^ 2 ^ (g.carryBits - 1)) = 0
  hold : ∀ col ∈ sc.y.cols ++ sc.q.cols, (1 + V sc.last.col r) * (V col nxt + V col r) = 0
  shift : ∀ sh ∈ [sc.x, sc.r, sc.m], ∀ p ∈ sh.cols.zipIdx, (1 + V sc.last.col r) *
    (V p.1 nxt + match sh.cols[p.2 + g.limbWords]? with
      | some src => V src r
      | none => 0) = 0
  uNext : ∀ j < g.slots - g.limbDigits, V (ins.1 + j) nxt =
    V sc.last.col r * (1 + slotValue g sc ins.1 V r (j + g.limbDigits)) +
      slotValue g sc ins.1 V r (j + g.limbDigits)
  tNext : ∀ p < g.slots - g.limbDigits, V (ins.2.1 + p) nxt =
    V sc.last.col r * (slotValue g sc ins.1 V r (p + g.limbDigits) +
      if p + g.limbDigits < g.slots - g.limbDigits then V (ins.2.1 + p + g.limbDigits) r
      else 1) +
      if p + g.limbDigits < g.slots - g.limbDigits then V (ins.2.1 + p + g.limbDigits) r else 1
  ownNext : V ins.2.2.1 nxt = V sc.last.col r * (generator256 ^ 2 ^ (g.carryBits - 1) +
    generator256 ^ carryAt g sc V r (g.limbDigits - 1)) +
      generator256 ^ carryAt g sc V r (g.limbDigits - 1)
  tailNext : V ins.2.2.2 nxt = V sc.last.col r *
    (generator256 ^ carryAt g sc V r (g.limbDigits - 1) +
      generator256 ^ carryAt g sc V r (g.limbDigits + (g.limbDigits - 1))) +
      generator256 ^ carryAt g sc V r (g.limbDigits + (g.limbDigits - 1))
  bNext : V sc.bIn.col nxt = V sc.last.col r * V (sc.borrow.bit (g.limb - 1)) r +
    V (sc.borrow.bit (g.limb - 1)) r
  borrow : ∀ t < g.limb,
    V (sc.borrow.bit t) r + (if t = 0 then V sc.bIn.col r else V (sc.borrow.bit (t - 1)) r) =
      (1 + V (sc.r.bit t) r + (if t = 0 then V sc.bIn.col r else V (sc.borrow.bit (t - 1)) r)) *
        (V (sc.m.bit t) r + (if t = 0 then V sc.bIn.col r else V (sc.borrow.bit (t - 1)) r))
  regs : ∀ sh ∈ [sc.x, sc.r, sc.m], (∀ c ∈ sh.cols, toNat (V c r) < 2 ^ 32) ∧
    ∀ t < g.limb, IsBit (V (sh.bit t) r) ∧
      toNat (V (sh.bit t) r) = ((colsValue V r sh.cols).testBit t).toNat
  y : (∀ c ∈ sc.y.cols, toNat (V c r) < 2 ^ 32) ∧ ∀ t < 32 * g.words, IsBit (V (sc.y.bit t) r) ∧
    toNat (V (sc.y.bit t) r) = ((colsValue V r sc.y.cols).testBit t).toNat
  q : ∀ t < 32 * g.qWords, IsBit (V (sc.q.bit t) r) ∧
    toNat (V (sc.q.bit t) r) = ((colsValue V r sc.q.cols).testBit t).toNat
  borrowBits : ∀ t < g.limb, IsBit (V (sc.borrow.bit t) r)
  bIn : IsBit (V sc.bIn.col r)
  idle : V sc.idle.col r ≠ 0 → (∀ p ∈ sc.m.cols.zipIdx, V p.1 r = if p.2 = 0 then 1 else 0) ∧
    ∀ col ∈ sc.x.cols ++ sc.y.cols ++ sc.r.cols ++ sc.q.cols, V col r = 0

/-- Where the roots of `systolic` vanish, each row and the row after it satisfy `SystolicRow`. -/
theorem systolic_row {g : Geometry} (hm : g.ManyRows) {sc : SystolicCols} {c' : Circ}
    (hc' : c'.Sound)
    (hcar : sc.carry.count = (2 * g.limbDigits * g.carryBits + 31) / 32)
    (hbc : sc.borrow.count = g.limbWords)
    (hsh : ∀ sh ∈ [sc.x, sc.r, sc.m], sh.head.count = g.limbWords ∧
      sh.tail.count = g.words - g.limbWords)
    (hyc : sc.y.count = g.words) (hqc : sc.q.count = g.qWords)
    (hatw : ∀ w ∈ [sc.y, sc.q, sc.carry, sc.borrow], w.At c'.sources c'.physical)
    (hats : ∀ sh ∈ [sc.x, sc.r, sc.m], sh.At c'.sources c'.physical)
    (hbin : sc.bIn.At c'.sources c'.physical)
    {P V : ℕ → ℕ → GF256} {height row : ℕ}
    (hV : ∀ v, V v row = match (systolic g (Consts.new g) sc ⟨c', []⟩).circ.sources[v]? with
      | some x => x.read P row | none => 0)
    (htypes : ∀ c (hc : c < (systolic g (Consts.new g) sc ⟨c', []⟩).circ.physical.length),
      ((systolic g (Consts.new g) sc ⟨c', []⟩).circ.physical[c]'hc).Contains (P c row))
    (hvan : Vanish (ProgramCell.read V height row)
      (systolic g (Consts.new g) sc ⟨c', []⟩).roots) :
    SystolicRow g sc (systolicOpen g ⟨c', []⟩).1 V row
      (if row + 1 = height then 0 else row + 1) := by
  obtain ⟨hd8, hd32, hd8m⟩ := hm.digit
  obtain ⟨hlimb, hL, hlimb96, hlimb32⟩ := hm.limb
  obtain ⟨hcb, hcbd, -⟩ := boundCarries_spec hm.bound
  have hd : 0 < g.digit := by omega
  have hdig : g.digit < 128 := by omega
  have hlw : 32 * g.limbWords = g.limb := by rw [hm.limbWords]; omega
  have htl := hm.tail
  have hread : ∀ col, (here col).eval (ProgramCell.read V height row) = V col row :=
    fun _ => rfl
  have hsys := systolic_eq g (Consts.new g) sc ⟨c', []⟩
  dsimp only at hsys
  rw [hsys] at hV htypes hvan
  set O := systolicOpen g ⟨c', []⟩ with hO
  set F := systolicFrobs g sc O.2 with hF
  set C := systolicCarries g (Consts.new g) sc F.2 with hC
  set U := mapState (slot g (Consts.new g) sc O.1.1 O.1.2.2.1 F.1.1 F.1.2 C.1.1)
    (List.range g.slots) C.2 with hU
  have hOle : (⟨c', []⟩ : State).Le O.2 :=
    ⟨List.prefix_refl _,
      ((((Circ.Grows.refl _).columns _ _).columns _ _).columns _ _).columns _ _⟩
  have hF1 := frobeniusChain_spec (ProgramCell.read V height row) g hd
    ((List.range g.limb).map fun t => here (sc.x.bit t)) pow2 O.2
  have hF2 := frobeniusChain_spec (ProgramCell.read V height row) g hd
    ((List.range g.limb).map fun t => here (sc.m.bit t)) npow2
    (frobeniusChain g ((List.range g.limb).map fun t => here (sc.x.bit t)) pow2 O.2).2
  have hC1 := mapState_le (fun u s => carry g (Consts.new g) sc.carry (u * g.carryBits) s)
    (fun u s => (carry_spec (fun _ => 0) g _ sc.carry _ s).2.1) (List.range g.limbDigits) F.2
  have hC2 := mapState_le
    (fun p s => carry g (Consts.new g) sc.carry ((g.limbDigits + p) * g.carryBits) s)
    (fun u s => (carry_spec (fun _ => 0) g _ sc.carry _ s).2.1) (List.range g.limbDigits)
    (mapState (fun u s => carry g (Consts.new g) sc.carry (u * g.carryBits) s)
      (List.range g.limbDigits) F.2).2
  have hUle := mapState_le (slot g (Consts.new g) sc O.1.1 O.1.2.2.1 F.1.1 F.1.2 C.1.1)
    (fun j s => le_slot g _ sc _ _ _ _ _ j s) (List.range g.slots) C.2
  obtain ⟨hfinle, hfinEqs⟩ := systolicFinish_spec (ProgramCell.read V height row) g
    (Consts.new g) sc O.1 C.1.1 C.1.2 U.1 U.2
  have heqs := hfinEqs hvan
  have hUfin := hUle.trans hfinle
  have hCfin := hC2.trans hUfin
  have hC1fin := hC1.trans hCfin
  have hFfin := hF2.1.trans hC1fin
  have hle0 := hOle.trans (hF1.1.trans hFfin)
  obtain ⟨-, hsrc, hphys⟩ := hle0.2.sound hc'
  have hRw := fun w hw => Words.cols_reads ((hatw w hw).mono hsrc hphys) hV htypes
  have hRs := fun sh hsh => Shift.reads ((hats sh hsh).mono hsrc hphys) hV htypes
  obtain ⟨hyw, hyb⟩ := hRw sc.y (by simp)
  obtain ⟨-, hqb⟩ := hRw sc.q (by simp)
  obtain ⟨-, hcab⟩ := hRw sc.carry (by simp)
  obtain ⟨-, hbob⟩ := hRw sc.borrow (by simp)
  rw [hyc] at hyb
  rw [hqc] at hqb
  rw [hcar] at hcab
  rw [hbc, hlw] at hbob
  have hregs : ∀ sh ∈ [sc.x, sc.r, sc.m], (∀ c ∈ sh.cols, toNat (V c row) < 2 ^ 32) ∧
      ∀ t < g.limb, IsBit (V (sh.bit t) row) ∧
        toNat (V (sh.bit t) row) = ((colsValue V row sh.cols).testBit t).toNat := by
    intro sh hmem
    obtain ⟨h1, h2⟩ := hRs sh hmem
    rw [(hsh sh hmem).1, hlw] at h2
    exact ⟨h1, h2⟩
  have hxbits : ∀ t < g.limb, IsBit (V (sc.x.head.bit t) row) := fun t ht =>
    ((hregs sc.x (by simp)).2 t ht).1
  have hmbits : ∀ t < g.limb, IsBit (V (sc.m.head.bit t) row) := fun t ht =>
    ((hregs sc.m (by simp)).2 t ht).1
  have hrbits : ∀ j < g.limbDigits, ∀ t < g.digit,
      IsBit (V (sc.r.head.bit (g.digit * j + t)) row) :=
    fun j hj t ht => ((hregs sc.r (by simp)).2 _ (by
      have h1 := Nat.mul_le_mul_left g.digit (show j + 1 ≤ g.limbDigits by omega)
      rw [Nat.mul_succ, Nat.mul_comm g.digit g.limbDigits, ← hlimb] at h1
      omega)).1
  have hybits : ∀ j < g.yDigits, ∀ t < g.yDigitBits j,
      IsBit (V (sc.y.bit (g.digit * j + t)) row) :=
    fun j hj t ht => (hyb _ (by
      rw [hm.yDigits] at hj
      have h1 : g.digit * j + g.yDigitBits j ≤ 32 * g.words := present_le hd hj
      omega)).1
  have hqbits : ∀ j < g.qDigits, ∀ t < g.qDigitBits j,
      IsBit (V (sc.q.bit (g.digit * j + t)) row) :=
    fun j hj t ht => (hqb _ (by
      rw [hm.qDigits] at hj
      have h1 : g.digit * j + g.qDigitBits j ≤ g.qBits := present_le hd hj
      have := hm.qWords
      omega)).1
  have hcbits : ∀ u < 2 * g.limbDigits, ∀ t < g.carryBits,
      IsBit (V (sc.carry.bit (u * g.carryBits + t)) row) :=
    fun u hu t ht => (hcab _ (by
      have h1 := Nat.mul_le_mul_right g.carryBits (show u + 1 ≤ 2 * g.limbDigits by omega)
      rw [Nat.succ_mul] at h1
      have h2 := Nat.div_add_mod (2 * g.limbDigits * g.carryBits + 31) 32
      have h3 := Nat.mod_lt (2 * g.limbDigits * g.carryBits + 31) (show 0 < 32 by norm_num)
      omega)).1
  have hκlt : (Consts.new g).kappa < 2 ^ 128 := mul128_lt pow2_lt npow2_lt
  have hκ : (ofNat (Consts.new g).kappa : GF256) = kappaG g := ofNat_kappa (by omega)
  have hfv : ∀ t < g.digit, (F.1.1.getD t (here 0)).eval (ProgramCell.read V height row) =
      (generator256 ^ headAt g sc.x V row) ^ 2 ^ t :=
    frob_value _ hd sc.x.head (by rw [length_pow2]; omega) (fun _ _ => pow2_lt)
      (fun t ht => ofNat_pow2 (by omega)) hFfin hvan hxbits
  have hhv : ∀ t < g.digit, (F.1.2.getD t (here 0)).eval (ProgramCell.read V height row) =
      (generator256⁻¹ ^ headAt g sc.m V row) ^ 2 ^ t :=
    frob_value _ hd sc.m.head (by simp [npow2, length_pow2]; omega) (fun _ _ => npow2_lt)
      (fun t ht => by rw [ofNat_npow2 (by omega), inv_pow]) hC1fin hvan hmbits
  have hFs : F.2.circ.Sound := ((hOle.trans (hF1.1.trans hF2.1)).2.sound hc').1
  have hown : ∀ u < g.limbDigits,
      (Lin.coords (C.1.1.getD u 0) (Consts.new g).basis).eval (ProgramCell.read V height row) =
        generator256 ^ carryAt g sc V row u ∧
      (Lin.coords (C.1.1.getD u 0) (Consts.new g).frobBasis).eval
          (ProgramCell.read V height row) =
        generator256 ^ (2 ^ g.digit * carryAt g sc V row u) :=
    carries_value _ hm.toFacts sc.carry (fun u => u * g.carryBits) g.limbDigits hFs hread hV
      htypes hCfin hvan fun u hu t ht => hcbits u (by omega) t ht
  have hCs : (mapState (fun u s => carry g (Consts.new g) sc.carry (u * g.carryBits) s)
      (List.range g.limbDigits) F.2).2.circ.Sound :=
    ((hOle.trans (hF1.1.trans (hF2.1.trans hC1))).2.sound hc').1
  have htail : ∀ p < g.limbDigits,
      (Lin.coords (C.1.2.getD p 0) (Consts.new g).basis).eval (ProgramCell.read V height row) =
        generator256 ^ carryAt g sc V row (g.limbDigits + p) ∧
      (Lin.coords (C.1.2.getD p 0) (Consts.new g).frobBasis).eval
          (ProgramCell.read V height row) =
        generator256 ^ (2 ^ g.digit * carryAt g sc V row (g.limbDigits + p)) :=
    carries_value _ hm.toFacts sc.carry (fun p => (g.limbDigits + p) * g.carryBits)
      g.limbDigits hCs hread hV htypes hUfin hvan
      fun p hp t ht => hcbits (g.limbDigits + p) (by omega) t ht
  have hslots := slots_value (ProgramCell.read V height row) hdig sc O.1.1 O.1.2.2.1 F.1.1
    F.1.2 C.1.1 hfinle hvan hfv hhv hybits hqbits hrbits
  have hslotv : ∀ j, (if j < g.slots - g.limbDigits then
        (here (O.1.1 + j)).eval (ProgramCell.read V height row) else 1) *
      ((if j < g.yDigits then (generator256 ^ headAt g sc.x V row) ^
          spell (fun t => (here (sc.y.bit t)).eval (ProgramCell.read V height row))
            (g.digit * j) (g.yDigitBits j) else 1) *
        (if j < g.qDigits then (generator256⁻¹ ^ headAt g sc.m V row) ^
          spell (fun t => (here (sc.q.bit t)).eval (ProgramCell.read V height row))
            (g.digit * j) (g.qDigitBits j) else 1)) =
      slotValue g sc O.1.1 V row j := by
    intro j
    simp only [slotValue, yDigitAt, qDigitAt, here_eval]
    congr 2 <;> split_ifs <;> simp [pow_mul]
  have hprod : ∀ j < g.slots - g.limbDigits,
      (systolicProduced g U.1 j).eval (ProgramCell.read V height row) =
        slotValue g sc O.1.1 V row (j + g.limbDigits) := by
    intro j hj
    obtain ⟨cell, hget, hval⟩ := (hslots (j + g.limbDigits) (by omega)).2 (by omega)
    have hget' : U.1.getD (j + g.limbDigits) none = some cell := hget
    simp only [systolicProduced, hget']
    rw [Lin.eval_cell, hval, hslotv]
  have hgb : (Consts.new g).gBeta < 2 ^ 256 := lt_trans pow2_lt (by norm_num)
  refine ⟨fun j hj => ?_, fun p hp => ?_, fun u hu => spell_lt _ fun s hs => hcbits u hu s hs,
    ?_, ?_, fun col hcol => ?_, fun sh hsh p hp => ?_, fun j hj => ?_, fun p hp => ?_, ?_, ?_,
    ?_, fun t ht => ?_, hregs, ⟨hyw, hyb⟩, hqb, fun t ht => (hbob t ht).1,
    Flag.reads (hbin.mono hsrc hphys) hV, ?_⟩
  · have hs := (hslots j (by omega)).1 hj
    rw [(hown j hj).2, hslotv j] at hs
    simp only [here_eval] at hs
    rw [hs]
    congr 2
    split_ifs with h0
    · rw [eval_scaled_cell _ _ hκlt, hκ, here_eval]
    · rw [eval_scaled_coords _ hm.toFacts _ hκlt, (hown (j - 1) (by omega)).1, hκ]
  · have h := heqs.closeTail p hp
    rw [(htail p hp).2] at h
    rw [h]
    simp only [here_eval]
    congr 1
    split_ifs with h0
    · rw [eval_scaled_cell _ _ hκlt, hκ, here_eval]
    · rw [eval_scaled_coords _ hm.toFacts _ hκlt, (htail (p - 1) (by omega)).1, hκ]
  · have h := heqs.top
    rw [Form.eval_product, Lin.eval_zero] at h
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    rw [Lin.eval_plus _ (by simp [Lin.const]) (by simp [Lin.cell]), Lin.eval_const, ofNat_one,
      Lin.eval_cell, Lin.eval_cell, here_eval, here_eval] at h
    exact h.symm
  · have h := heqs.closeTop
    rw [Form.eval_product, Lin.eval_zero] at h
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    rw [Lin.eval_plus _ (by simp [Lin.coords]) hgb, Lin.eval_const, Lin.eval_cell,
      (htail (g.limbDigits - 1) (by omega)).1, ofNat_gBeta (by omega), here_eval] at h
    exact h.symm
  · have h := heqs.hold col hcol
    rw [Form.eval_product, Lin.eval_zero] at h
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    rw [Lin.eval_plus _ (by simp [Lin.const]) (by simp [Lin.cell]),
      Lin.eval_plus _ (by simp [Lin.cell]) (by simp [Lin.cell]), Lin.eval_const, ofNat_one,
      Lin.eval_cell, Lin.eval_cell, Lin.eval_cell, here_eval, here_eval, next_eval] at h
    exact h.symm
  · have h := heqs.shift sh hsh p hp
    rw [Form.eval_product, Lin.eval_zero] at h
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    rw [Lin.eval_plus _ (by simp [Lin.const]) (by simp [Lin.cell]), Lin.eval_const, ofNat_one,
      Lin.eval_cell, here_eval] at h
    cases hsrc : sh.cols[p.2 + g.limbWords]? with
    | none =>
      simp only [hsrc] at h ⊢
      rw [Lin.eval_plus _ (by simp [Lin.cell]) (by simp [Lin.zero]), Lin.eval_cell,
        Lin.eval_zero, next_eval] at h
      exact h.symm
    | some src =>
      simp only [hsrc] at h ⊢
      rw [Lin.eval_plus _ (by simp [Lin.cell]) (by simp [Lin.cell]), Lin.eval_cell,
        Lin.eval_cell, next_eval, here_eval] at h
      exact h.symm
  · have h := heqs.uNext j hj
    rw [hprod j hj, Lin.eval_const, ofNat_one, here_eval, next_eval] at h
    exact h
  · have h := heqs.tNext p hp
    rw [hprod p hp] at h
    have hoff : (if p + g.limbDigits < g.slots - g.limbDigits then
        Lin.cell (here (O.1.2.1 + p + g.limbDigits)) else Lin.const 1).eval
          (ProgramCell.read V height row) =
        if p + g.limbDigits < g.slots - g.limbDigits then
          V (O.1.2.1 + p + g.limbDigits) row else 1 := by
      split_ifs <;> simp [Lin.eval_cell, Lin.eval_const, ofNat_one, here_eval]
    rw [hoff, here_eval, next_eval] at h
    exact h
  · have h := heqs.ownNext
    rw [Lin.eval_const, ofNat_gBeta (by omega), (hown (g.limbDigits - 1) (by omega)).1,
      here_eval, next_eval] at h
    exact h
  · have h := heqs.tailNext
    rw [(hown (g.limbDigits - 1) (by omega)).1, (htail (g.limbDigits - 1) (by omega)).1,
      here_eval, next_eval] at h
    exact h
  · have h := heqs.bNext
    rw [Lin.eval_zero, zero_add, Lin.eval_cell, here_eval, here_eval, next_eval] at h
    exact h
  · have h := heqs.borrow t ht
    generalize hci : (if t = 0 then Lin.cell (here sc.bIn.col)
      else Lin.cell (here (sc.borrow.bit (t - 1)))) = ci at h
    have hci0 : ci.constant < 2 ^ 256 := by
      rw [← hci]
      split_ifs <;> simp [Lin.cell]
    have hcie : ci.eval (ProgramCell.read V height row) =
        if t = 0 then V sc.bIn.col row else V (sc.borrow.bit (t - 1)) row := by
      rw [← hci]
      split_ifs <;> simp [Lin.eval_cell, here_eval]
    rw [Lin.eval_plus _ (by simp [Lin.cell]) hci0,
      Lin.eval_plus _ (by simp [Lin.cell, Lin.plus, Lin.const]) hci0,
      Lin.eval_plus _ (by simp [Lin.const]) (by simp [Lin.cell]),
      Lin.eval_plus _ (by simp [Lin.cell]) hci0, Lin.eval_const, ofNat_one, Lin.eval_cell,
      Lin.eval_cell, Lin.eval_cell, hcie] at h
    simp only [here_eval] at h
    exact h
  · intro hidle
    obtain ⟨s₀, hv₀⟩ := heqs.idle
    have hqw := (hRw sc.q (by simp)).1
    have hm1 : ∀ col, ((Lin.cell (here col)).plus (Lin.const 1)).eval
        (ProgramCell.read V height row) = V col row + 1 := fun col => by
      rw [Lin.eval_plus _ (by simp [Lin.cell]) (by simp [Lin.const]), Lin.eval_cell,
        Lin.eval_const, here_eval, ofNat_one]
    have hb : ∀ w ∈ idleWords sc, (w.constant < 2 ^ 128 ∧ ∀ t ∈ w.terms, t.2 < 2 ^ 128) ∧
        toNat (w.eval (ProgramCell.read V height row)) < 2 ^ 32 := by
      intro w hw
      simp only [idleWords, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨⟨col, i⟩, hp, rfl⟩ | ⟨col, hcol, rfl⟩
      · obtain ⟨-, -, hc⟩ := List.mem_zipIdx hp
        have hm := (hregs sc.m (by simp)).1 col (by rw [hc]; exact List.getElem_mem _)
        dsimp only
        split_ifs
        · refine ⟨⟨by simp [Lin.plus, Lin.cell, Lin.const],
            by simp [Lin.plus, Lin.cell, Lin.const]⟩, ?_⟩
          rw [hm1, toNat_add, ColumnType.toNat_one]
          exact Nat.xor_lt_two_pow hm (by norm_num)
        · exact ⟨⟨by simp [Lin.cell], by simp [Lin.cell]⟩, by rw [Lin.eval_cell]; exact hm⟩
      · refine ⟨⟨by simp [Lin.cell], by simp [Lin.cell]⟩, ?_⟩
        rw [Lin.eval_cell, here_eval]
        rcases hcol with ((hc | hc) | hc) | hc
        · exact (hregs sc.x (by simp)).1 col hc
        · exact hyw col hc
        · exact (hregs sc.r (by simp)).1 col hc
        · exact hqw col hc
    have hz := pin_zero (ProgramCell.read V height row) hv₀
      (by rw [Lin.eval_cell, here_eval]; exact hidle) (fun w hw => (hb w hw).1)
      (fun w hw => (hb w hw).2)
    refine ⟨fun ⟨col, i⟩ hp => ?_, fun col hcol => ?_⟩
    · have := hz _ (List.mem_append_left _ (List.mem_map_of_mem hp))
      dsimp only at this ⊢
      split_ifs at this ⊢
      · rw [hm1] at this
        exact eq_of_add_eq_zero this
      · rwa [Lin.eval_cell, here_eval] at this
    · have := hz _ (List.mem_append_right _ (List.mem_map_of_mem hcol))
      rwa [Lin.eval_cell, here_eval] at this

/-! ## From row to row -/

/-- Off the last row, the next row keeps y and q, shifts the registers and continues the chains. -/
theorem SystolicRow.held {g : Geometry} {sc : SystolicCols} {ins : ℕ × ℕ × ℕ × ℕ}
    {V : ℕ → ℕ → GF256} {r nxt : ℕ} (h : SystolicRow g sc ins V r nxt)
    (hl : V sc.last.col r = 0) :
    (∀ col ∈ sc.y.cols ++ sc.q.cols, V col nxt = V col r) ∧
      (∀ sh ∈ [sc.x, sc.r, sc.m], ∀ p ∈ sh.cols.zipIdx,
        V p.1 nxt = match sh.cols[p.2 + g.limbWords]? with
          | some src => V src r
          | none => 0) ∧
      (∀ j < g.slots - g.limbDigits,
        V (ins.1 + j) nxt = slotValue g sc ins.1 V r (j + g.limbDigits)) ∧
      (∀ p < g.slots - g.limbDigits, V (ins.2.1 + p) nxt =
        if p + g.limbDigits < g.slots - g.limbDigits then V (ins.2.1 + p + g.limbDigits) r
        else 1) ∧
      V ins.2.2.1 nxt = generator256 ^ carryAt g sc V r (g.limbDigits - 1) ∧
      V ins.2.2.2 nxt = generator256 ^ carryAt g sc V r (g.limbDigits + (g.limbDigits - 1)) ∧
      V sc.bIn.col nxt = V (sc.borrow.bit (g.limb - 1)) r := by
  refine ⟨fun col hcol => ?_, fun sh hsh p hp => ?_, fun j hj => ?_, fun p hp => ?_, ?_, ?_, ?_⟩
  · have := h.hold col hcol
    rw [hl, add_zero, one_mul] at this
    exact eq_of_add_eq_zero this
  · have := h.shift sh hsh p hp
    rw [hl, add_zero, one_mul] at this
    exact eq_of_add_eq_zero this
  · rw [h.uNext j hj, hl, zero_mul, zero_add]
  · rw [h.tNext p hp, hl, zero_mul, zero_add]
  · rw [h.ownNext, hl, zero_mul, zero_add]
  · rw [h.tailNext, hl, zero_mul, zero_add]
  · rw [h.bNext, hl, zero_mul, zero_add]

theorem select_one (a b : GF256) : 1 * (a + b) + b = a := by
  rw [one_mul, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- On the last row, the borrow ends in one, the tail closes and the next call starts fresh. -/
theorem SystolicRow.closed {g : Geometry} {sc : SystolicCols} {ins : ℕ × ℕ × ℕ × ℕ}
    {V : ℕ → ℕ → GF256} {r nxt : ℕ} (h : SystolicRow g sc ins V r nxt)
    (hl : V sc.last.col r = 1) :
    V (sc.borrow.bit (g.limb - 1)) r = 1 ∧
      generator256 ^ carryAt g sc V r (g.limbDigits + (g.limbDigits - 1)) =
        generator256 ^ 2 ^ (g.carryBits - 1) ∧
      (∀ j < g.slots - g.limbDigits, V (ins.1 + j) nxt = 1) ∧
      (∀ p < g.slots - g.limbDigits,
        V (ins.2.1 + p) nxt = slotValue g sc ins.1 V r (p + g.limbDigits)) ∧
      V ins.2.2.1 nxt = generator256 ^ 2 ^ (g.carryBits - 1) ∧
      V ins.2.2.2 nxt = generator256 ^ carryAt g sc V r (g.limbDigits - 1) ∧
      V sc.bIn.col nxt = 0 := by
  refine ⟨?_, ?_, fun j hj => ?_, fun p hp => ?_, ?_, ?_, ?_⟩
  · have := h.top
    rw [hl, one_mul] at this
    exact (eq_of_add_eq_zero this).symm
  · have := h.close
    rw [hl, one_mul] at this
    exact eq_of_add_eq_zero this
  · rw [h.uNext j hj, hl, select_one]
  · rw [h.tNext p hp, hl, select_one]
  · rw [h.ownNext, hl, select_one]
  · rw [h.tailNext, hl, select_one]
  · rw [h.bNext, hl, one_mul, CharTwo.add_self_eq_zero]

theorem carry_of_pow {g : Geometry} (hg : g.ManyRows) {c : ℕ} (hc : c < 2 ^ g.carryBits)
    (h : generator256 ^ c = generator256 ^ 2 ^ (g.carryBits - 1)) :
    c = 2 ^ (g.carryBits - 1) := by
  obtain ⟨hcb, hcbd, -⟩ := boundCarries_spec hg.bound
  have hord : 2 ^ g.carryBits ≤ groupOrder := by
    unfold groupOrder
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (show g.carryBits ≤ 127 by omega))
      (by norm_num)
  exact exp_eq (lt_of_lt_of_le hc hord)
    (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega)) hord) h

theorem SystolicRow.close_carry {g : Geometry} (hg : g.ManyRows) {sc : SystolicCols}
    {ins : ℕ × ℕ × ℕ × ℕ} {V : ℕ → ℕ → GF256} {r nxt : ℕ} (h : SystolicRow g sc ins V r nxt)
    (hl : V sc.last.col r = 1) :
    carryAt g sc V r (g.limbDigits + (g.limbDigits - 1)) = 2 ^ (g.carryBits - 1) :=
  carry_of_pow hg (h.carryLt _ (by have := hg.limb.2.1; omega)) (h.closed hl).2.1

/-- Over rows with `last` zero, y and q stay and each register shifts down one limb per row. -/
theorem held_regs {g : Geometry} (hg : g.ManyRows) {sc : SystolicCols} {ins : ℕ × ℕ × ℕ × ℕ}
    {V : ℕ → ℕ → GF256} {σ : ℕ → ℕ} {K : ℕ}
    (hrow : ∀ t < K, SystolicRow g sc ins V (σ t) (σ (t + 1)))
    (hlast : ∀ t < K, V sc.last.col (σ t) = 0) :
    ∀ k ≤ K, (∀ col ∈ sc.y.cols ++ sc.q.cols, V col (σ k) = V col (σ 0)) ∧
      ∀ sh ∈ [sc.x, sc.r, sc.m],
        colsValue V (σ k) sh.cols = colsValue V (σ 0) sh.cols / 2 ^ (g.limb * k)
  | 0, _ => ⟨fun _ _ => rfl, fun _ _ => by simp⟩
  | k + 1, hk => by
    obtain ⟨ih1, ih2⟩ := held_regs hg hrow hlast k (by omega)
    obtain ⟨hhold, hshift, -⟩ := (hrow k (by omega)).held (hlast k (by omega))
    have hlw : 32 * g.limbWords = g.limb := by
      rw [hg.limbWords]
      have := hg.limb.2.2.2
      omega
    refine ⟨fun col hcol => by rw [hhold col hcol, ih1 col hcol], fun sh hsh => ?_⟩
    rw [colsValue_shift ((hrow k (by omega)).regs sh hsh).1 (hshift sh hsh), hlw,
      ih2 sh hsh, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ]

theorem kappa_cancel {g : Geometry} {a : GF256}
    (h : generator256 ^ (2 ^ g.digit * 2 ^ (g.carryBits - 1)) = a * kappaG g) :
    a = generator256 ^ 2 ^ (g.carryBits - 1) := by
  have hexp : generator256 ^ (2 ^ g.digit * 2 ^ (g.carryBits - 1)) =
      generator256 ^ 2 ^ (g.carryBits - 1 + g.digit) := by
    rw [← pow_add, add_comm]
  rw [hexp, kappaG] at h
  have hb : generator256 ^ 2 ^ (g.carryBits - 1 + g.digit) ≠ 0 :=
    pow_ne_zero _ generator256_ne_zero
  have hc : generator256 ^ 2 ^ (g.carryBits - 1) ≠ 0 := pow_ne_zero _ generator256_ne_zero
  exact cancel_inv hb hc h

/-- On rows whose tail inputs are all one, tail carry out 2^β forces tail carry in 2^β. -/
theorem SystolicRow.tail_back {g : Geometry} (hg : g.ManyRows) {sc : SystolicCols}
    {ins : ℕ × ℕ × ℕ × ℕ} {V : ℕ → ℕ → GF256} {r nxt : ℕ} (h : SystolicRow g sc ins V r nxt)
    (htin : ∀ p < g.limbDigits, V (ins.2.1 + p) r = 1)
    (hout : carryAt g sc V r (g.limbDigits + (g.limbDigits - 1)) = 2 ^ (g.carryBits - 1)) :
    V ins.2.2.2 r = generator256 ^ 2 ^ (g.carryBits - 1) := by
  have hm0 : 0 < g.limbDigits := hg.limb.2.1
  have hdown : ∀ j < g.limbDigits,
      carryAt g sc V r (g.limbDigits + (g.limbDigits - 1 - j)) = 2 ^ (g.carryBits - 1) := by
    intro j hj
    induction j with
    | zero => simpa using hout
    | succ j ih =>
      have hp := h.tail (g.limbDigits - 1 - j) (by omega)
      rw [htin _ (by omega), one_mul, ih (by omega), ite_eq_right (by omega)] at hp
      have hpow := kappa_cancel hp
      rw [show g.limbDigits - 1 - j - 1 = g.limbDigits - 1 - (j + 1) by omega] at hpow
      exact carry_of_pow hg (h.carryLt _ (by omega)) hpow
  have hp := h.tail 0 hm0
  have h0 := hdown (g.limbDigits - 1) (by omega)
  rw [Nat.sub_self] at h0
  rw [htin 0 hm0, one_mul, h0, ite_eq_left rfl] at hp
  exact kappa_cancel hp

/-- Empty tail columns up to the next last row force the call's top carry to 2^β. -/
theorem tail_drain {g : Geometry} (hg : g.ManyRows) {sc : SystolicCols} {ins : ℕ × ℕ × ℕ × ℕ}
    {V : ℕ → ℕ → GF256} {σ : ℕ → ℕ} {K : ℕ}
    (hrow : ∀ t ≤ K, SystolicRow g sc ins V (σ t) (σ (t + 1)))
    (hlast : ∀ t < K, V sc.last.col (σ t) = 0) (hK : V sc.last.col (σ K) = 1)
    (htin : ∀ p, p + g.limbDigits < g.slots - g.limbDigits →
      V (ins.2.1 + p + g.limbDigits) (σ 0) = 1) :
    carryAt g sc V (σ 0) (g.limbDigits + (g.limbDigits - 1)) = 2 ^ (g.carryBits - 1) := by
  have hm0 : 0 < g.limbDigits := hg.limb.2.1
  have htl := hg.tail
  have hones : ∀ t, 1 ≤ t → t ≤ K → ∀ p < g.slots - g.limbDigits, V (ins.2.1 + p) (σ t) = 1 := by
    intro t ht1 htK
    induction t with
    | zero => omega
    | succ t ih =>
      intro p hp
      rw [((hrow t (by omega)).held (hlast t (by omega))).2.2.2.1 p hp]
      split_ifs with h
      · rcases Nat.eq_zero_or_pos t with rfl | ht
        · exact htin p h
        · rw [add_assoc]
          exact ih ht (by omega) _ h
      · rfl
  have hback : ∀ j ≤ K, carryAt g sc V (σ (K - j)) (g.limbDigits + (g.limbDigits - 1)) =
      2 ^ (g.carryBits - 1) := by
    intro j hj
    induction j with
    | zero => simpa using (hrow K le_rfl).close_carry hg hK
    | succ j ih =>
      have htail := (hrow (K - j) (by omega)).tail_back hg
        (fun p hp => hones (K - j) (by omega) (by omega) p (by omega)) (ih (by omega))
      have hprev := ((hrow (K - (j + 1)) (by omega)).held (hlast _ (by omega))).2.2.2.2.2.1
      rw [show K - (j + 1) + 1 = K - j by omega, htail] at hprev
      exact carry_of_pow hg ((hrow _ (by omega)).carryLt _ (by omega)) hprev.symm
  simpa using hback K le_rfl

/-! ## The product over one call -/

/-- The rows of one call and its tail with the row before them, and their `last` cells. -/
structure SystolicCall (g : Geometry) (sc : SystolicCols) (ins : ℕ × ℕ × ℕ × ℕ)
    (V : ℕ → ℕ → GF256) (ρ : ℕ → ℕ) : Prop where
  rows : ∀ i ≤ 2 * g.limbs, SystolicRow g sc ins V (ρ i) (ρ (i + 1))
  last : ∀ i < 2 * g.limbs, V sc.last.col (ρ i) = if i % g.limbs = 0 then 1 else 0

/-- On row k + 1 of the call, each register holds the call's operand shifted down k limbs. -/
theorem SystolicCall.regs {g : Geometry} (hg : g.ManyRows) {sc : SystolicCols}
    {ins : ℕ × ℕ × ℕ × ℕ} {V : ℕ → ℕ → GF256} {ρ : ℕ → ℕ} (hc : SystolicCall g sc ins V ρ) :
    ∀ k < g.limbs, (∀ col ∈ sc.y.cols ++ sc.q.cols, V col (ρ (k + 1)) = V col (ρ 1)) ∧
      ∀ sh ∈ [sc.x, sc.r, sc.m],
        colsValue V (ρ (k + 1)) sh.cols = colsValue V (ρ 1) sh.cols / 2 ^ (g.limb * k) :=
  fun k hk => held_regs hg (σ := fun t => ρ (t + 1)) (K := g.limbs - 1)
    (fun t _ => hc.rows (t + 1) (by omega))
    (fun t ht => by
      rw [hc.last (t + 1) (by omega), ite_eq_right (by rw [Nat.mod_eq_of_lt (by omega)]; omega)])
    k (by omega)

/-- Every row of the call reads the digits of y and q that its first row reads. -/
theorem SystolicCall.digits {g : Geometry} (hg : g.ManyRows) {sc : SystolicCols}
    {ins : ℕ × ℕ × ℕ × ℕ} {V : ℕ → ℕ → GF256} {ρ : ℕ → ℕ} (hc : SystolicCall g sc ins V ρ)
    {k : ℕ} (hk : k < g.limbs) (j : ℕ) :
    yDigitAt g sc V (ρ (k + 1)) j = yDigitAt g sc V (ρ 1) j ∧
      qDigitAt g sc V (ρ (k + 1)) j = qDigitAt g sc V (ρ 1) j := by
  have hd : 0 < g.digit := by have := hg.digit; omega
  have hcols : ∀ w ∈ [sc.y, sc.q], colsValue V (ρ (k + 1)) w.cols = colsValue V (ρ 1) w.cols := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    unfold colsValue
    congr 1
    refine List.map_congr_left fun c hc' => ?_
    rw [((hc.regs hg) k hk).1 c (by rcases hw with rfl | rfl <;> simp [hc'])]
  have hrow := hc.rows (k + 1) (by omega)
  have hrow1 := hc.rows 1 (by omega)
  refine ⟨?_, ?_⟩
  · unfold yDigitAt
    split_ifs with hj
    · rw [hg.yDigits] at hj
      have hb : g.digit * j + g.yDigitBits j ≤ 32 * g.words := present_le hd hj
      rw [spell_eq (fun t ht => (hrow.y.2 t ht).2) _ _ hb,
        spell_eq (fun t ht => (hrow1.y.2 t ht).2) _ _ hb, hcols sc.y (by simp)]
    · rfl
  · unfold qDigitAt
    split_ifs with hj
    · rw [hg.qDigits] at hj
      have hb : g.digit * j + g.qDigitBits j ≤ 32 * g.qWords := by
        have h1 : g.digit * j + g.qDigitBits j ≤ g.qBits := present_le hd hj
        have := hg.qWords
        omega
      rw [spell_eq (fun t ht => (hrow.q t ht).2) _ _ hb,
        spell_eq (fun t ht => (hrow1.q t ht).2) _ _ hb, hcols sc.q (by simp)]
    · rfl

/-- G raised to column `col` of X·Y minus that of M·Q, over the first `n` limbs of X and M. -/
noncomputable def callPartial (g : Geometry) (sc : SystolicCols) (V : ℕ → ℕ → GF256)
    (ρ : ℕ → ℕ) (n col : ℕ) : GF256 :=
  generator256 ^ colSum g.limbDigits col n g.yDigits (fun k => headAt g sc.x V (ρ (k + 1)))
      (yDigitAt g sc V (ρ 1)) *
    generator256⁻¹ ^ colSum g.limbDigits col n g.qDigits (fun k => headAt g sc.m V (ρ (k + 1)))
      (qDigitAt g sc V (ρ 1))

theorem callPartial_zero {g : Geometry} {sc : SystolicCols} {V : ℕ → ℕ → GF256} {ρ : ℕ → ℕ}
    {n col : ℕ} (h : ∀ i < n, g.limbDigits * i ≤ col → g.slots ≤ col - g.limbDigits * i)
    (hy : g.yDigits ≤ g.slots) (hq : g.qDigits ≤ g.slots) : callPartial g sc V ρ n col = 1 := by
  unfold callPartial
  rw [colSum_eq_zero fun i hi h' => le_trans hy (h i hi h'),
    colSum_eq_zero fun i hi h' => le_trans hq (h i hi h'), pow_zero, pow_zero, one_mul]

/-- Every slot value and tail input of the call is `callPartial` at the column it holds. -/
theorem SystolicCall.partials {g : Geometry} (hg : g.ManyRows) {sc : SystolicCols}
    {ins : ℕ × ℕ × ℕ × ℕ} {V : ℕ → ℕ → GF256} {ρ : ℕ → ℕ} (hc : SystolicCall g sc ins V ρ) :
    (∀ k < g.limbs, ∀ j, slotValue g sc ins.1 V (ρ (k + 1)) j =
      callPartial g sc V ρ (k + 1) (g.limbDigits * k + j)) ∧
    ∀ k < g.limbs, ∀ p < g.slots - g.limbDigits, V (ins.2.1 + p) (ρ (g.limbs + 1 + k)) =
      callPartial g sc V ρ g.limbs (g.limbDigits * (g.limbs + k) + p) := by
  have htl := hg.tail
  have hy : g.yDigits ≤ g.slots := by rw [hg.slots]; exact le_max_left _ _
  have hq : g.qDigits ≤ g.slots := by rw [hg.slots]; exact le_max_right _ _
  have hlast0 : ∀ i < 2 * g.limbs, i % g.limbs ≠ 0 → V sc.last.col (ρ i) = 0 :=
    fun i hi h0 => by rw [hc.last i hi, ite_eq_right h0]
  have hlast1 : ∀ i < 2 * g.limbs, i % g.limbs = 0 → V sc.last.col (ρ i) = 1 :=
    fun i hi h0 => by rw [hc.last i hi, ite_eq_left h0]
  have hstep : ∀ k j, (if j < g.slots - g.limbDigits then
        callPartial g sc V ρ k (g.limbDigits * k + j) else 1) *
      (generator256 ^ (headAt g sc.x V (ρ (k + 1)) * yDigitAt g sc V (ρ 1) j) *
        generator256⁻¹ ^ (headAt g sc.m V (ρ (k + 1)) * qDigitAt g sc V (ρ 1) j)) =
      callPartial g sc V ρ (k + 1) (g.limbDigits * k + j) := by
    intro k j
    have hterm : ∀ (D a : ℕ) (v : ℕ → ℕ), (∀ i, D ≤ i → v i = 0) →
        (if g.limbDigits * k ≤ g.limbDigits * k + j then
          (if g.limbDigits * k + j - g.limbDigits * k < D then
            a * v (g.limbDigits * k + j - g.limbDigits * k) else 0) else 0) = a * v j := by
      intro D a v hv
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
      split_ifs with h
      · rfl
      · rw [hv j (by omega), mul_zero]
    unfold callPartial
    simp only [colSum_succ]
    rw [hterm g.yDigits _ (yDigitAt g sc V (ρ 1)) fun i hi => by
        unfold yDigitAt
        rw [ite_eq_right (by omega)],
      hterm g.qDigits _ (qDigitAt g sc V (ρ 1)) fun i hi => by
        unfold qDigitAt
        rw [ite_eq_right (by omega)], pow_add, pow_add]
    split_ifs with hj
    · rw [mul_mul_mul_comm]
    · have h0 : ∀ (D : ℕ) (u v : ℕ → ℕ), D ≤ g.slots →
          colSum g.limbDigits (g.limbDigits * k + j) k D u v = 0 := fun D u v hD =>
        colSum_eq_zero fun i hi _ => by
          have := Nat.mul_le_mul_left g.limbDigits (show i + 1 ≤ k by omega)
          rw [Nat.mul_succ] at this
          omega
      rw [h0 _ _ _ hy, h0 _ _ _ hq, pow_zero, pow_zero, one_mul, one_mul, one_mul]
  have huIn : ∀ k < g.limbs, ∀ j < g.slots - g.limbDigits,
      V (ins.1 + j) (ρ (k + 1)) = callPartial g sc V ρ k (g.limbDigits * k + j) := by
    intro k hk
    induction k with
    | zero =>
      intro j hj
      rw [((hc.rows 0 (by omega)).closed (hlast1 0 (by omega) (Nat.zero_mod _))).2.2.1 j hj]
      unfold callPartial colSum
      simp
    | succ k ih =>
      intro j hj
      have hl := hlast0 (k + 1) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [((hc.rows (k + 1) (by omega)).held hl).2.2.1 j hj]
      unfold slotValue
      rw [show g.limbDigits * (k + 1) + j = g.limbDigits * k + (j + g.limbDigits) by ring,
        ← hstep k (j + g.limbDigits), ← (hc.digits hg (k := k) (by omega) _).1,
        ← (hc.digits hg (k := k) (by omega) _).2]
      split_ifs with h
      · rw [ih (by omega) _ h]
      · rfl
  have hslot : ∀ k < g.limbs, ∀ j, slotValue g sc ins.1 V (ρ (k + 1)) j =
      callPartial g sc V ρ (k + 1) (g.limbDigits * k + j) := by
    intro k hk j
    unfold slotValue
    rw [← hstep k j, ← (hc.digits hg hk j).1, ← (hc.digits hg hk j).2]
    split_ifs with h
    · rw [huIn k hk j h]
    · rfl
  refine ⟨hslot, fun k hk => ?_⟩
  induction k with
  | zero =>
    intro p hp
    have hl := hlast1 g.limbs (by omega) (Nat.mod_self _)
    have hL : g.limbs - 1 + 1 = g.limbs := by have := hg.many; omega
    have hs := hslot (g.limbs - 1) (by omega) (p + g.limbDigits)
    rw [hL] at hs
    have hm : g.limbDigits * (g.limbs - 1) + g.limbDigits = g.limbDigits * g.limbs := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, hL]
    show V (ins.2.1 + p) (ρ (g.limbs + 1)) = _
    rw [((hc.rows g.limbs (by omega)).closed hl).2.2.2.1 p hp, hs,
      show g.limbDigits * (g.limbs - 1) + (p + g.limbDigits) =
        g.limbDigits * (g.limbs + 0) + p by rw [Nat.add_zero]; omega]
  | succ k ih =>
    intro p hp
    have hl := hlast0 (g.limbs + 1 + k) (by omega) (by
      rw [show g.limbs + 1 + k = (k + 1) + g.limbs * 1 by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
      omega)
    have := ((hc.rows (g.limbs + 1 + k) (by omega)).held hl).2.2.2.1 p hp
    rw [show g.limbs + 1 + (k + 1) = g.limbs + 1 + k + 1 by ring, this]
    split_ifs with h
    · rw [Nat.add_assoc, ih (by omega) (p + g.limbDigits) h]
      congr 1
      ring
    · refine (callPartial_zero (fun i hi _ => ?_) hy hq).symm
      have := Nat.mul_le_mul_left g.limbDigits (show i + 1 ≤ g.limbs by omega)
      rw [Nat.mul_succ] at this
      have h2 : g.limbDigits * (g.limbs + (k + 1)) = g.limbDigits * g.limbs +
        g.limbDigits * (k + 1) := by ring
      have h3 : g.limbDigits ≤ g.limbDigits * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega

theorem SystolicCall.spell_reg {g : Geometry} (hg : g.ManyRows) {sc : SystolicCols}
    {ins : ℕ × ℕ × ℕ × ℕ} {V : ℕ → ℕ → GF256} {ρ : ℕ → ℕ} (hc : SystolicCall g sc ins V ρ)
    {sh : Shift} (hsh : sh ∈ [sc.x, sc.r, sc.m]) {k : ℕ} (hk : k < g.limbs) {s n : ℕ}
    (hsn : s + n ≤ g.limb) :
    spell (fun t => V (sh.bit t) (ρ (k + 1))) s n =
      colsValue V (ρ 1) sh.cols / 2 ^ (g.limb * k + s) % 2 ^ n := by
  rw [spell_eq (fun t ht => (((hc.rows (k + 1) (by omega)).regs sh hsh).2 t ht).2) s n hsn,
    ((hc.regs hg) k hk).2 sh hsh, Nat.div_div_eq_div_mul, ← pow_add]

/-- The carry into column `col` of the call, 2^β at the start and the carry out of col − 1 after. -/
def callCarry (g : Geometry) (sc : SystolicCols) (V : ℕ → ℕ → GF256) (ρ : ℕ → ℕ)
    (col : ℕ) : ℕ :=
  if col = 0 then 2 ^ (g.carryBits - 1)
  else carryAt g sc V (ρ ((col - 1) / g.limbDigits + 1))
    ((if (col - 1) / g.limbDigits < g.limbs then 0 else g.limbDigits) + (col - 1) % g.limbDigits)

theorem callCarry_succ {g : Geometry} {sc : SystolicCols} {V : ℕ → ℕ → GF256} {ρ : ℕ → ℕ}
    {k j : ℕ} (hj : j < g.limbDigits) :
    callCarry g sc V ρ (g.limbDigits * k + j + 1) =
      carryAt g sc V (ρ (k + 1)) ((if k < g.limbs then 0 else g.limbDigits) + j) := by
  have hdiv : (g.limbDigits * k + j) / g.limbDigits = k := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
  have hmod : (g.limbDigits * k + j) % g.limbDigits = j := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  unfold callCarry
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, hdiv, hmod]

theorem callCarry_pred {g : Geometry} {sc : SystolicCols} {V : ℕ → ℕ → GF256} {ρ : ℕ → ℕ}
    {k : ℕ} (hm : 0 < g.limbDigits) (hk : 0 < k) :
    callCarry g sc V ρ (g.limbDigits * k) =
      carryAt g sc V (ρ k)
        ((if k - 1 < g.limbs then 0 else g.limbDigits) + (g.limbDigits - 1)) := by
  have h : g.limbDigits * k = g.limbDigits * (k - 1) + (g.limbDigits - 1) + 1 := by
    have := Nat.mul_succ g.limbDigits (k - 1)
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hk] at this
    omega
  rw [h, callCarry_succ (by omega), Nat.sub_add_cancel hk]

/-- The roots of each row check its columns of the call in the exponent of G. -/
theorem SystolicCall.column_pow {g : Geometry} (hg : g.ManyRows) {sc : SystolicCols}
    {ins : ℕ × ℕ × ℕ × ℕ} {V : ℕ → ℕ → GF256} {ρ : ℕ → ℕ} (hc : SystolicCall g sc ins V ρ)
    {k j : ℕ} (hk : k < 2 * g.limbs) (hj : j < g.limbDigits) :
    generator256 ^ (2 ^ g.digit * callCarry g sc V ρ (g.limbDigits * k + j + 1)) =
      generator256 ^ callCarry g sc V ρ (g.limbDigits * k + j) * kappaG g *
        (callPartial g sc V ρ g.limbs (g.limbDigits * k + j) *
          generator256⁻¹ ^ (if k < g.limbs then
            spell (fun t => V (sc.r.bit t) (ρ (k + 1))) (g.digit * j) g.digit else 0)) := by
  have hm0 : 0 < g.limbDigits := hg.limb.2.1
  have hmany := hg.many
  have hlast0 : ∀ i < 2 * g.limbs, i % g.limbs ≠ 0 → V sc.last.col (ρ i) = 0 :=
    fun i hi h0 => by rw [hc.last i hi, ite_eq_right h0]
  have hlast1 : ∀ i < 2 * g.limbs, i % g.limbs = 0 → V sc.last.col (ρ i) = 1 :=
    fun i hi h0 => by rw [hc.last i hi, ite_eq_left h0]
  rw [callCarry_succ hj]
  by_cases hkL : k < g.limbs
  · rw [ite_eq_left hkL, zero_add, ite_eq_left hkL]
    have hown := (hc.rows (k + 1) (by omega)).own j hj
    have hstable : callPartial g sc V ρ (k + 1) (g.limbDigits * k + j) =
        callPartial g sc V ρ g.limbs (g.limbDigits * k + j) := by
      unfold callPartial
      obtain ⟨n, hn⟩ : ∃ n, g.limbs = k + 1 + n := ⟨g.limbs - (k + 1), by omega⟩
      have hlt : ∀ i, k + 1 ≤ i → i < k + 1 + n →
          g.limbDigits * k + j < g.limbDigits * i := fun i h1 _ => by
        have := Nat.mul_le_mul_left g.limbDigits h1
        rw [Nat.mul_succ] at this
        omega
      rw [hn, colSum_stable n hlt, colSum_stable n hlt]
    have hcin : (if j = 0 then V ins.2.2.1 (ρ (k + 1))
        else generator256 ^ carryAt g sc V (ρ (k + 1)) (j - 1)) =
        generator256 ^ callCarry g sc V ρ (g.limbDigits * k + j) := by
      split_ifs with h0
      · subst h0
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [((hc.rows 0 (by omega)).closed (hlast1 0 (by omega) (Nat.zero_mod _))).2.2.2.2.1]
          simp [callCarry]
        · have hl := hlast0 k (by omega) (by rw [Nat.mod_eq_of_lt hkL]; omega)
          rw [show k = k - 1 + 1 from (Nat.sub_add_cancel hk0).symm] at hl
          rw [show k + 1 = k - 1 + 1 + 1 by omega,
            ((hc.rows (k - 1 + 1) (by omega)).held hl).2.2.2.2.1, add_zero,
            callCarry_pred hm0 hk0, ite_eq_left (by omega), zero_add, Nat.sub_add_cancel hk0]
      · rw [show g.limbDigits * k + j = g.limbDigits * k + (j - 1) + 1 by omega,
          callCarry_succ (by omega), ite_eq_left hkL, zero_add]
    rw [(hc.partials hg).1 k hkL j, hstable, hcin] at hown
    rw [hown, mul_comm (callPartial g sc V ρ g.limbs (g.limbDigits * k + j)), mul_assoc]
  · rw [ite_eq_right hkL, ite_eq_right hkL, pow_zero, mul_one]
    obtain ⟨k', rfl⟩ : ∃ k', k = g.limbs + k' := ⟨k - g.limbs, by omega⟩
    have htail := (hc.rows (g.limbs + 1 + k') (by omega)).tail j hj
    have htin : (if j = 0 then V ins.2.2.2 (ρ (g.limbs + 1 + k'))
        else generator256 ^ carryAt g sc V (ρ (g.limbs + 1 + k')) (g.limbDigits + (j - 1))) =
        generator256 ^ callCarry g sc V ρ (g.limbDigits * (g.limbs + k') + j) := by
      split_ifs with h0
      · subst h0
        rcases Nat.eq_zero_or_pos k' with rfl | hk0
        · have hl := hlast1 g.limbs (by omega) (Nat.mod_self _)
          rw [show g.limbs + 1 + 0 = g.limbs + 1 by rfl,
            ((hc.rows g.limbs (by omega)).closed hl).2.2.2.2.2.1, add_zero, add_zero,
            callCarry_pred hm0 (by omega), ite_eq_left (by omega), zero_add]
        · have hl := hlast0 (g.limbs + k') (by omega) (by
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            omega)
          rw [show g.limbs + 1 + k' = g.limbs + k' + 1 by ring,
            ((hc.rows (g.limbs + k') (by omega)).held hl).2.2.2.2.2.1, add_zero,
            callCarry_pred hm0 (by omega), ite_eq_right (by omega)]
      · rw [show g.limbDigits * (g.limbs + k') + j =
          g.limbDigits * (g.limbs + k') + (j - 1) + 1 by omega, callCarry_succ (by omega),
          ite_eq_right (by omega), show g.limbs + k' + 1 = g.limbs + 1 + k' by ring]
    rw [(hc.partials hg).2 k' (by omega) j (by have := hg.tail; omega), htin] at htail
    rw [show g.limbs + k' + 1 = g.limbs + 1 + k' by ring, htail,
      mul_comm (callPartial g sc V ρ g.limbs (g.limbDigits * (g.limbs + k') + j))]

theorem SystolicCall.carry_lt {g : Geometry} (hg : g.ManyRows) {sc : SystolicCols}
    {ins : ℕ × ℕ × ℕ × ℕ} {V : ℕ → ℕ → GF256} {ρ : ℕ → ℕ} (hc : SystolicCall g sc ins V ρ)
    {col : ℕ} (hcol : col ≤ 2 * g.limbDigits * g.limbs) :
    callCarry g sc V ρ col < 2 ^ g.carryBits := by
  have hm0 : 0 < g.limbDigits := hg.limb.2.1
  obtain ⟨hcb, -, -⟩ := boundCarries_spec hg.bound
  unfold callCarry
  by_cases h0 : col = 0
  · rw [ite_eq_left h0]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · rw [ite_eq_right h0]
    have hk : (col - 1) / g.limbDigits < 2 * g.limbs := by
      rw [Nat.div_lt_iff_lt_mul hm0]
      have : 2 * g.limbDigits * g.limbs = 2 * g.limbs * g.limbDigits := by ring
      omega
    refine (hc.rows _ (by omega)).carryLt _ ?_
    have := Nat.mod_lt (col - 1) hm0
    split_ifs <;> omega

/-- Over ℕ, each column of the call balances its carry out against its carry in and terms. -/
theorem SystolicCall.column {g : Geometry} (hg : g.ManyRows) {sc : SystolicCols}
    {ins : ℕ × ℕ × ℕ × ℕ} {V : ℕ → ℕ → GF256} {ρ : ℕ → ℕ} (hc : SystolicCall g sc ins V ρ)
    (hlen : ∀ sh ∈ [sc.x, sc.r, sc.m], sh.cols.length = g.words)
    {k j : ℕ} (hk : k < 2 * g.limbs) (hj : j < g.limbDigits) :
    2 ^ g.digit * callCarry g sc V ρ (g.limbDigits * k + j + 1) + 2 ^ (g.carryBits - 1) +
        (colSum g.limbDigits (g.limbDigits * k + j) g.limbs g.qDigits
            (fun i => headAt g sc.m V (ρ (i + 1))) (qDigitAt g sc V (ρ 1)) +
          if g.limbDigits * k + j < g.limbDigits * g.limbs then
            colsValue V (ρ 1) sc.r.cols / 2 ^ (g.digit * (g.limbDigits * k + j)) % 2 ^ g.digit
          else 0) =
      callCarry g sc V ρ (g.limbDigits * k + j) + 2 ^ g.digit * 2 ^ (g.carryBits - 1) +
        colSum g.limbDigits (g.limbDigits * k + j) g.limbs g.yDigits
          (fun i => headAt g sc.x V (ρ (i + 1))) (yDigitAt g sc V (ρ 1)) := by
  obtain ⟨hd8, hd32, -⟩ := hg.digit
  obtain ⟨hlimb, hm0, hlimb96, -⟩ := hg.limb
  obtain ⟨hcb, hcbd, -⟩ := boundCarries_spec hg.bound
  have hd : 0 < g.digit := by omega
  have hmany := hg.many
  have htl := hg.tail
  have hrow1 := hc.rows 1 (by omega)
  have hval : ∀ sh ∈ [sc.x, sc.r, sc.m], colsValue V (ρ 1) sh.cols < 2 ^ g.width :=
    fun sh hsh => by
      have := limbsValue_lt (limbs := sh.cols.map fun c => toNat (V c (ρ 1)))
        (by simpa using (hrow1.regs sh hsh).1)
      simpa [colsValue, hlen sh hsh, Geometry.width] using this
  have hcolL : g.limbDigits * k + j < g.limbDigits * g.limbs ↔ k < g.limbs := by
    constructor
    · intro h
      by_contra hn
      have := Nat.mul_le_mul_left g.limbDigits (not_lt.mp hn)
      omega
    · intro h
      have := Nat.mul_le_mul_left g.limbDigits (show k + 1 ≤ g.limbs by omega)
      rw [Nat.mul_succ] at this
      omega
  have hpow := hc.column_pow hg hk hj
  have hrd : (if k < g.limbs then
      spell (fun t => V (sc.r.bit t) (ρ (k + 1))) (g.digit * j) g.digit else 0) =
      if g.limbDigits * k + j < g.limbDigits * g.limbs then
        colsValue V (ρ 1) sc.r.cols / 2 ^ (g.digit * (g.limbDigits * k + j)) % 2 ^ g.digit
      else 0 := by
    by_cases hkL : k < g.limbs
    · have hpos : g.digit * j + g.digit ≤ g.limb := by
        have := Nat.mul_le_mul_left g.digit (show j + 1 ≤ g.limbDigits by omega)
        rw [Nat.mul_succ, Nat.mul_comm g.digit g.limbDigits, ← hlimb] at this
        exact this
      rw [ite_eq_left hkL, ite_eq_left (hcolL.mpr hkL), hc.spell_reg hg (by simp) hkL hpos,
        show g.limb * k + g.digit * j = g.digit * (g.limbDigits * k + j) by rw [hlimb]; ring]
    · rw [ite_eq_right hkL, ite_eq_right (mt hcolL.mp hkL)]
  rw [hrd] at hpow
  unfold callPartial at hpow
  rw [mul_assoc (generator256 ^ colSum g.limbDigits (g.limbDigits * k + j) g.limbs g.yDigits
    (fun i => headAt g sc.x V (ρ (i + 1))) (yDigitAt g sc V (ρ 1))), ← pow_add] at hpow
  unfold kappaG at hpow
  have hcin := hc.carry_lt hg (col := g.limbDigits * k + j) (by
    have := Nat.mul_le_mul_left g.limbDigits (show k + 1 ≤ 2 * g.limbs by omega)
    rw [Nat.mul_succ] at this
    nlinarith)
  have hcout := hc.carry_lt hg (col := g.limbDigits * k + j + 1) (by
    have := Nat.mul_le_mul_left g.limbDigits (show k + 1 ≤ 2 * g.limbs by omega)
    rw [Nat.mul_succ] at this
    nlinarith)
  by_cases hcol : g.limbDigits * k + j < g.columns
  · have hlb : ∀ i, g.limbBits i ≤ 128 := fun i => le_trans (Nat.min_le_right _ _) (by omega)
    have hhead : ∀ sh ∈ [sc.x, sc.r, sc.m], ∀ i < g.limbs,
        headAt g sh V (ρ (i + 1)) < 2 ^ g.limbBits i := fun sh hsh i hi => by
      rw [headAt, hc.spell_reg hg hsh hi (by omega), add_zero]
      exact digit_lt (hval sh hsh)
    refine sides_nat hd32 hlimb96 hg.bound hcol (hhead sc.x (by simp)) (fun j' hj' => ?_)
      (fun i hi => ?_) (fun j' hj' => ?_) ?_ hcin hcout hpow
    · unfold yDigitAt
      rw [ite_eq_left hj']
      exact spell_lt _ fun s hs => (hrow1.y.2 _ (by
        rw [hg.yDigits] at hj'
        have h1 : g.digit * j' + g.yDigitBits j' ≤ 32 * g.words := present_le hd hj'
        omega)).1
    · unfold Geometry.modulusLimbMax
      rw [hg.modulusLimbs, hg.modulus]
      simp only [List.getElem?_nil, hg.reduces, and_self, ↓reduceIte]
      exact le_mask (hlb i) (hhead sc.m (by simp) i hi)
    · unfold qDigitAt
      rw [ite_eq_left hj']
      exact spell_lt _ fun s hs => (hrow1.q _ (by
        rw [hg.qDigits] at hj'
        have h1 : g.digit * j' + g.qDigitBits j' ≤ g.qBits := present_le hd hj'
        have := hg.qWords
        omega)).1
    · split_ifs
      · exact digit_lt (by rw [hg.rWords]; exact hval sc.r (by simp))
      · positivity
  · have hcy : g.limbDigits * (g.limbs - 1) + g.yDigits - 1 < g.columns := by
      rw [hg.columns]
      exact Nat.lt_succ_of_le (le_trans (le_max_left _ _) (le_max_left _ _))
    have hcq : g.limbDigits * (g.limbs - 1) + g.qDigits - 1 < g.columns := by
      rw [hg.columns]
      exact Nat.lt_succ_of_le (le_trans (le_max_right _ _) (le_max_left _ _))
    have hyq : g.yDigits ≤ g.qDigits := by
      rw [hg.yDigits, hg.qDigits, hg.qBits]
      exact Nat.div_le_div_right (by omega)
    have hsq : g.slots = g.qDigits := by rw [hg.slots]; exact max_eq_right hyq
    have hyD1 : 1 ≤ g.yDigits := by
      rw [hg.yDigits]
      exact (Nat.le_div_iff_mul_le hd).mpr (by have := hg.words; unfold Geometry.width; omega)
    have hfar : ∀ i < g.limbs, g.limbDigits * i ≤ g.limbDigits * (g.limbs - 1) :=
      fun i hi => Nat.mul_le_mul_left _ (by omega)
    have hmL : g.limbDigits * (g.limbs - 1) + g.limbDigits = g.limbDigits * g.limbs := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have hzy : colSum g.limbDigits (g.limbDigits * k + j) g.limbs g.yDigits
        (fun i => headAt g sc.x V (ρ (i + 1))) (yDigitAt g sc V (ρ 1)) = 0 :=
      colSum_eq_zero fun i hi _ => by
        have := hfar i hi
        omega
    have hzq : colSum g.limbDigits (g.limbDigits * k + j) g.limbs g.qDigits
        (fun i => headAt g sc.m V (ρ (i + 1))) (qDigitAt g sc V (ρ 1)) = 0 :=
      colSum_eq_zero fun i hi _ => by
        have := hfar i hi
        omega
    rw [hzy, hzq, ite_eq_right (by omega)] at hpow ⊢
    have hreach : 2 ^ (g.carryBits - 1) * (2 ^ g.digit + 1) < 2 ^ 127 := by
      have h0 := Nat.one_lt_two_pow (n := g.digit) (by omega)
      have h1 : 2 ^ g.digit + 1 < 2 ^ (g.digit + 1) := by rw [pow_succ]; omega
      calc 2 ^ (g.carryBits - 1) * (2 ^ g.digit + 1)
          < 2 ^ (g.carryBits - 1) * 2 ^ (g.digit + 1) :=
            Nat.mul_lt_mul_of_pos_left h1 (by positivity)
        _ = 2 ^ (g.carryBits + g.digit) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ 127 := Nat.pow_le_pow_right (by norm_num) hcbd
    have hbal := exp_balance hpow
    have hnat := column_nat hcb hcbd hcin hcout (A := 0) (B := 0 + 0) (a := 0) (b := 0)
      le_rfl le_rfl (by rw [max_self, zero_add]; exact hreach) hbal
    rwa [pow_add 2 (g.carryBits - 1) g.digit, mul_comm (2 ^ (g.carryBits - 1))] at hnat

/-- When the call's tail closes at 2^β, its first row holds R = X·Y mod M with R below M. -/
theorem systolic_call {g : Geometry} (hg : g.ManyRows) {sc : SystolicCols}
    {ins : ℕ × ℕ × ℕ × ℕ} {V : ℕ → ℕ → GF256} {ρ : ℕ → ℕ} (hc : SystolicCall g sc ins V ρ)
    (hclose : carryAt g sc V (ρ (2 * g.limbs)) (g.limbDigits + (g.limbDigits - 1)) =
      2 ^ (g.carryBits - 1))
    (hlen : ∀ sh ∈ [sc.x, sc.r, sc.m], sh.cols.length = g.words)
    (hylen : sc.y.cols.length = g.words) :
    colsValue V (ρ 1) sc.r.cols < colsValue V (ρ 1) sc.m.cols ∧
      colsValue V (ρ 1) sc.x.cols * colsValue V (ρ 1) sc.y.cols %
        colsValue V (ρ 1) sc.m.cols = colsValue V (ρ 1) sc.r.cols := by
  obtain ⟨hd8, hd32, -⟩ := hg.digit
  obtain ⟨hlimb, hm0, hlimb96, -⟩ := hg.limb
  obtain ⟨hcb, hcbd, -⟩ := boundCarries_spec hg.bound
  have hd : 0 < g.digit := by omega
  have hmany := hg.many
  have htl := hg.tail
  have hlimbPos : 0 < g.limb := by rw [hlimb]; exact Nat.mul_pos hm0 hd
  have hrow1 := hc.rows 1 (by omega)
  have hval : ∀ sh ∈ [sc.x, sc.r, sc.m], colsValue V (ρ 1) sh.cols < 2 ^ g.width :=
    fun sh hsh => by
      have := limbsValue_lt (limbs := sh.cols.map fun c => toNat (V c (ρ 1)))
        (by simpa using (hrow1.regs sh hsh).1)
      simpa [colsValue, hlen sh hsh, Geometry.width] using this
  have hYlt : colsValue V (ρ 1) sc.y.cols < 2 ^ (32 * g.words) := by
    have := limbsValue_lt (limbs := sc.y.cols.map fun c => toNat (V c (ρ 1)))
      (by simpa using hrow1.y.1)
    simpa [colsValue, hylen] using this
  have hcover : g.width ≤ g.limb * g.limbs := by rw [hg.limbs]; exact le_cover hlimbPos
  have hfit : ∀ sh ∈ [sc.x, sc.r, sc.m],
      colsValue V (ρ 1) sh.cols % 2 ^ (g.limb * g.limbs) = colsValue V (ρ 1) sh.cols :=
    fun sh hsh => Nat.mod_eq_of_lt (lt_of_lt_of_le (hval sh hsh)
      (Nat.pow_le_pow_right (by norm_num) hcover))
  have hmL : g.limbDigits * (g.limbs - 1) + g.limbDigits = g.limbDigits * g.limbs := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hy : g.yDigits ≤ g.slots := by rw [hg.slots]; exact le_max_left _ _
  have hq : g.qDigits ≤ g.slots := by rw [hg.slots]; exact le_max_right _ _
  have hC : callCarry g sc V ρ (2 * g.limbDigits * g.limbs) = 2 ^ (g.carryBits - 1) := by
    rw [show 2 * g.limbDigits * g.limbs = g.limbDigits * (2 * g.limbs) by ring,
      callCarry_pred hm0 (by omega), ite_eq_right (by omega)]
    exact hclose
  have hprod := sum_relations (d := g.digit) (L := g.limbDigits)
    (C := 2 * g.limbDigits * g.limbs) (P := 2 ^ (g.carryBits - 1)) (nx := g.limbs)
    (ny := g.yDigits) (nm := g.limbs) (nq := g.qDigits) (nr := g.limbDigits * g.limbs)
    (cin := callCarry g sc V ρ) (x := fun i => headAt g sc.x V (ρ (i + 1)))
    (y := yDigitAt g sc V (ρ 1)) (m := fun i => headAt g sc.m V (ρ (i + 1)))
    (q := qDigitAt g sc V (ρ 1))
    (r := fun col => colsValue V (ρ 1) sc.r.cols / 2 ^ (g.digit * col) % 2 ^ g.digit)
    (by simp [callCarry]) hC
    (fun i hi _ => by
      have := Nat.mul_le_mul_left g.limbDigits (show i ≤ g.limbs - 1 by omega)
      have h2 : 2 * g.limbDigits * g.limbs = g.limbDigits * g.limbs + g.limbDigits * g.limbs :=
        by ring
      omega)
    (fun i hi _ => by
      have := Nat.mul_le_mul_left g.limbDigits (show i ≤ g.limbs - 1 by omega)
      have h2 : 2 * g.limbDigits * g.limbs = g.limbDigits * g.limbs + g.limbDigits * g.limbs :=
        by ring
      omega)
    (by have : 2 * g.limbDigits * g.limbs = g.limbDigits * g.limbs + g.limbDigits * g.limbs :=
          by ring
        omega)
    (fun col hcol => by
      have hk : col / g.limbDigits < 2 * g.limbs := by
        rw [Nat.div_lt_iff_lt_mul hm0]
        have : 2 * g.limbDigits * g.limbs = 2 * g.limbs * g.limbDigits := by ring
        omega
      have h := hc.column hg hlen hk (Nat.mod_lt col hm0)
      rw [Nat.div_add_mod] at h
      exact h)
  beta_reduce at hprod
  have hheads : ∀ sh ∈ [sc.x, sc.r, sc.m], ∑ i ∈ Finset.range g.limbs,
      2 ^ (g.digit * g.limbDigits * i) * headAt g sh V (ρ (i + 1)) =
        colsValue V (ρ 1) sh.cols := by
    intro sh hsh
    have h := sum_digits (colsValue V (ρ 1) sh.cols) g.limb g.limbs
    rw [hfit sh hsh] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [headAt, hc.spell_reg hg hsh (Finset.mem_range.mp hi) (by omega), add_zero,
      show g.digit * g.limbDigits * i = g.limb * i by rw [hlimb]; ring]
  have hYs : ∑ j ∈ Finset.range g.yDigits, 2 ^ (g.digit * j) * yDigitAt g sc V (ρ 1) j =
      colsValue V (ρ 1) sc.y.cols := by
    have h := sum_spell (b := fun t => V (sc.y.bit t) (ρ 1)) (fun t ht => (hrow1.y.2 t ht).2)
      (T := 32 * g.words) (p := g.digit) (n := g.yDigits) le_rfl
      (by rw [hg.yDigits]; exact le_cover hd)
    rw [Nat.mod_eq_of_lt hYlt] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold yDigitAt
    rw [ite_eq_left (Finset.mem_range.mp hj)]
    rfl
  have hQs : ∑ j ∈ Finset.range g.qDigits, 2 ^ (g.digit * j) * qDigitAt g sc V (ρ 1) j =
      colsValue V (ρ 1) sc.q.cols % 2 ^ g.qBits := by
    rw [← sum_spell (b := fun t => V (sc.q.bit t) (ρ 1)) (fun t ht => (hrow1.q t ht).2)
      (p := g.digit) (n := g.qDigits) (by have := hg.qWords; omega)
      (by rw [hg.qDigits]; exact le_cover hd)]
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold qDigitAt
    rw [ite_eq_left (Finset.mem_range.mp hj)]
    rfl
  have hRs : ∑ j ∈ Finset.range (g.limbDigits * g.limbs), 2 ^ (g.digit * j) *
      (colsValue V (ρ 1) sc.r.cols / 2 ^ (g.digit * j) % 2 ^ g.digit) =
        colsValue V (ρ 1) sc.r.cols := by
    rw [sum_digits, show g.digit * (g.limbDigits * g.limbs) = g.limb * g.limbs by
      rw [hlimb]; ring, hfit sc.r (by simp)]
  rw [hheads sc.x (by simp), hheads sc.m (by simp), hYs, hQs, hRs] at hprod
  have hdm : ∀ {a b : ℕ}, b < g.limb → (g.limb * a + b) / g.limb = a ∧
      (g.limb * a + b) % g.limb = b := fun hb =>
    ⟨by rw [Nat.mul_add_div hlimbPos, Nat.div_eq_of_lt hb, add_zero],
      by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩
  have hbitsOf : ∀ sh ∈ [sc.x, sc.r, sc.m], ∀ T < g.limb * g.limbs,
      toNat (V (sh.bit (T % g.limb)) (ρ (T / g.limb + 1))) =
        ((colsValue V (ρ 1) sh.cols).testBit T).toNat := by
    intro sh hsh T hT
    have hk : T / g.limb < g.limbs :=
      (Nat.div_lt_iff_lt_mul hlimbPos).mpr (by rw [mul_comm]; exact hT)
    rw [(((hc.rows (T / g.limb + 1) (by omega)).regs sh hsh).2 _ (Nat.mod_lt T hlimbPos)).2,
      ((hc.regs hg) _ hk).2 sh hsh, Nat.testBit_div_two_pow,
      show T % g.limb + g.limb * (T / g.limb) = T by rw [add_comm]; exact Nat.div_add_mod T _]
  have hsteps : ∀ T < g.limb * g.limbs,
      toNat (V (sc.r.bit (T % g.limb)) (ρ (T / g.limb + 1))) +
          2 * toNat (V (sc.borrow.bit (T % g.limb)) (ρ (T / g.limb + 1))) ≤
        toNat (V (sc.m.bit (T % g.limb)) (ρ (T / g.limb + 1))) +
          (if T = 0 then 0 else
            toNat (V (sc.borrow.bit ((T - 1) % g.limb)) (ρ ((T - 1) / g.limb + 1)))) + 1 := by
    intro T hT
    have hk : T / g.limb < g.limbs :=
      (Nat.div_lt_iff_lt_mul hlimbPos).mpr (by rw [mul_comm]; exact hT)
    have ht : T % g.limb < g.limb := Nat.mod_lt T hlimbPos
    have hT' : g.limb * (T / g.limb) + T % g.limb = T := Nat.div_add_mod T _
    have hrow := hc.rows (T / g.limb + 1) (by omega)
    have hcinBit : IsBit (if T % g.limb = 0 then V sc.bIn.col (ρ (T / g.limb + 1))
        else V (sc.borrow.bit (T % g.limb - 1)) (ρ (T / g.limb + 1))) := by
      split_ifs
      · exact hrow.bIn
      · exact hrow.borrowBits _ (by omega)
    have hstep := borrow_le (hrow.borrowBits _ ht) hcinBit
      ((hrow.regs sc.r (by simp)).2 _ ht).1 ((hrow.regs sc.m (by simp)).2 _ ht).1
      (hrow.borrow _ ht)
    have hcin : toNat (if T % g.limb = 0 then V sc.bIn.col (ρ (T / g.limb + 1))
        else V (sc.borrow.bit (T % g.limb - 1)) (ρ (T / g.limb + 1))) =
        if T = 0 then 0 else
          toNat (V (sc.borrow.bit ((T - 1) % g.limb)) (ρ ((T - 1) / g.limb + 1))) := by
      by_cases ht0 : T % g.limb = 0
      · rw [ite_eq_left ht0]
        rcases Nat.eq_zero_or_pos (T / g.limb) with hk0 | hk0
        · have hT0 : T = 0 := by rw [← hT', hk0, ht0, mul_zero]
          have hl := hc.last 0 (by omega)
          rw [ite_eq_left (Nat.zero_mod _)] at hl
          rw [hk0, ((hc.rows 0 (by omega)).closed hl).2.2.2.2.2.2, toNat_zero,
            ite_eq_left hT0]
        · have hT0 : T ≠ 0 := fun h => by
            rw [h, Nat.zero_div] at hk0
            exact lt_irrefl 0 hk0
          have hl := hc.last (T / g.limb) (by omega)
          rw [ite_eq_right (by rw [Nat.mod_eq_of_lt hk]; omega)] at hl
          have hT1 : T - 1 = g.limb * (T / g.limb - 1) + (g.limb - 1) := by
            have := Nat.mul_succ g.limb (T / g.limb - 1)
            rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hk0] at this
            omega
          obtain ⟨hq1, hr1⟩ := hdm (a := T / g.limb - 1) (b := g.limb - 1) (by omega)
          rw [← hT1] at hq1 hr1
          have hρ : T / g.limb = T / g.limb - 1 + 1 := by omega
          rw [ite_eq_right hT0, hq1, hr1, ← hρ]
          conv_lhs => rw [hρ]
          have hheld := (hc.rows (T / g.limb - 1 + 1) (by omega)).held (by rw [← hρ]; exact hl)
          rw [hheld.2.2.2.2.2.2, ← hρ]
      · rw [ite_eq_right ht0, ite_eq_right (by omega)]
        obtain ⟨hq1, hr1⟩ := hdm (a := T / g.limb) (b := T % g.limb - 1) (by omega)
        rw [show g.limb * (T / g.limb) + (T % g.limb - 1) = T - 1 by omega] at hq1 hr1
        rw [hq1, hr1]
    rw [hcin] at hstep
    exact hstep
  have hchain := chain_lt _ _ _ 0 (g.limb * g.limbs) hsteps
  have hn0 : g.limb * g.limbs ≠ 0 := by positivity
  have htop : toNat (V (sc.borrow.bit ((g.limb * g.limbs - 1) % g.limb))
      (ρ ((g.limb * g.limbs - 1) / g.limb + 1))) = 1 := by
    have hT1 : g.limb * g.limbs - 1 = g.limb * (g.limbs - 1) + (g.limb - 1) := by
      have := Nat.mul_succ g.limb (g.limbs - 1)
      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)] at this
      omega
    obtain ⟨hq1, hr1⟩ := hdm (a := g.limbs - 1) (b := g.limb - 1) (by omega)
    rw [← hT1] at hq1 hr1
    have hl := hc.last g.limbs (by omega)
    rw [ite_eq_left (Nat.mod_self _)] at hl
    rw [hq1, hr1, Nat.sub_add_cancel (by omega),
      ((hc.rows g.limbs (by omega)).closed hl).1, ColumnType.toNat_one]
  have hbitSum : ∀ sh ∈ [sc.x, sc.r, sc.m], ∑ T ∈ Finset.range (g.limb * g.limbs),
      2 ^ T * toNat (V (sh.bit (T % g.limb)) (ρ (T / g.limb + 1))) =
        colsValue V (ρ 1) sh.cols := by
    intro sh hsh
    rw [Finset.sum_congr rfl fun T hT => by rw [hbitsOf sh hsh T (Finset.mem_range.mp hT)],
      sum_testBit, hfit sh hsh]
  rw [ite_eq_right hn0, htop, mul_one, add_zero, hbitSum sc.r (by simp),
    hbitSum sc.m (by simp)] at hchain
  have hRM : colsValue V (ρ 1) sc.r.cols < colsValue V (ρ 1) sc.m.cols := by omega
  refine ⟨hRM, ?_⟩
  rw [hprod, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hRM]

/-! ## The table of calls of several rows -/

/-- For calls of several rows, `Decl.declare` lays out the words and flags that `systolic` reads. -/
theorem declare_systolic {g : Geometry} (hs : g.shape = .systolic) :
    ∃ sc : SystolicCols, (Decl.declare g ⟨[], 0, none, []⟩).1 = .systolic sc ∧
      (Decl.declare g ⟨[], 0, none, []⟩).2.Sound ∧
      sc.y.count = g.words ∧ sc.q.count = g.qWords ∧
      sc.carry.count = (2 * g.limbDigits * g.carryBits + 31) / 32 ∧
      sc.borrow.count = g.limbWords ∧
      (∀ sh ∈ [sc.x, sc.r, sc.m], sh.head.count = g.limbWords ∧
        sh.tail.count = g.words - g.limbWords) ∧
      (∀ w ∈ [sc.y, sc.q, sc.carry, sc.borrow],
        w.At (Decl.declare g ⟨[], 0, none, []⟩).2.sources
          (Decl.declare g ⟨[], 0, none, []⟩).2.physical) ∧
      (∀ sh ∈ [sc.x, sc.r, sc.m],
        sh.At (Decl.declare g ⟨[], 0, none, []⟩).2.sources
          (Decl.declare g ⟨[], 0, none, []⟩).2.physical) ∧
      sc.bIn.At (Decl.declare g ⟨[], 0, none, []⟩).2.sources
        (Decl.declare g ⟨[], 0, none, []⟩).2.physical := by
  simp only [Decl.declare, hs]
  obtain ⟨h1, n1, -, -, a1⟩ := Decl.words_spec Circ.sound_empty g.words
  obtain ⟨h2, n2, s2, p2, a2⟩ := Decl.words_spec h1 g.qWords
  obtain ⟨h3, n3, t3, s3, p3, a3⟩ := Decl.shift_spec h2 g.words g.limbWords
  obtain ⟨h4, n4, t4, s4, p4, a4⟩ := Decl.shift_spec h3 g.words g.limbWords
  obtain ⟨h5, n5, t5, s5, p5, a5⟩ := Decl.shift_spec h4 g.words g.limbWords
  obtain ⟨h6, n6, s6, p6, a6⟩ :=
    Decl.words_spec h5 ((2 * g.limbDigits * g.carryBits + 31) / 32)
  obtain ⟨h7, n7, s7, p7, a7⟩ := Decl.words_spec h6 g.limbWords
  obtain ⟨h8, s8, p8, a8⟩ := Decl.flag_spec h7
  obtain ⟨h9, s9, p9, -⟩ := Decl.flag_spec h8
  obtain ⟨h10, s10, p10, -⟩ := Decl.flag_spec h9
  obtain ⟨h11, s11, p11, -⟩ := Decl.flag_spec h10
  have e10 := And.intro (s10.trans s11) (p10.trans p11)
  have e9 := And.intro (s9.trans e10.1) (p9.trans e10.2)
  have e8 := And.intro (s8.trans e9.1) (p8.trans e9.2)
  have e7 := And.intro (s7.trans e8.1) (p7.trans e8.2)
  have e6 := And.intro (s6.trans e7.1) (p6.trans e7.2)
  have e5 := And.intro (s5.trans e6.1) (p5.trans e6.2)
  have e4 := And.intro (s4.trans e5.1) (p4.trans e5.2)
  have e3 := And.intro (s3.trans e4.1) (p3.trans e4.2)
  have e2 := And.intro (s2.trans e3.1) (p2.trans e3.2)
  refine ⟨_, rfl, h11, n1, n2, n6, n7, ?_, ?_, ?_, a8.mono e9.1 e9.2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨n3, t3⟩, ⟨n4, t4⟩, ⟨n5, t5⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨a1.mono e2.1 e2.2, a2.mono e3.1 e3.2, a6.mono e7.1 e7.2, a7.mono e8.1 e8.2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨a3.mono e4.1 e4.2, a4.mono e5.1 e5.2, a5.mono e6.1 e6.2⟩

/-- The row count `tableRows` picks is a power of two that fits one call and serves every call. -/
theorem tableRows_spec {g : Geometry} {calls rows : ℕ} (h : tableRows g calls = some rows) :
    calls ≤ g.usableCalls rows ∧ g.rowsPerCall ≤ rows ∧ ∃ a, rows = 2 ^ a := by
  unfold tableRows at h
  split_ifs at h
  suffices hgrow : ∀ fuel r, g.rowsPerCall ≤ r → (∃ a, r = 2 ^ a) →
      tableRows.grow g calls fuel r = some rows →
      calls ≤ g.usableCalls rows ∧ g.rowsPerCall ≤ rows ∧ ∃ a, rows = 2 ^ a by
    obtain ⟨k, hk⟩ := two_pow_of_isPowerOfTwo (Nat.isPowerOfTwo_nextPowerOfTwo g.rowsPerCall)
    refine hgrow _ _ (le_trans (Nat.le_nextPowerOfTwo _) (le_max_left _ _)) ?_ h
    rcases le_total g.rowsPerCall.nextPowerOfTwo minRows with hle | hle
    · exact ⟨1, by rw [max_eq_right hle]; rfl⟩
    · exact ⟨k, by rw [max_eq_left hle, hk]⟩
  intro fuel
  induction fuel with
  | zero =>
    intro r _ _ h
    simp [tableRows.grow] at h
  | succ fuel ih =>
    intro r hr ha h
    simp only [tableRows.grow] at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      exact ⟨h1, hr, ha⟩
    · obtain ⟨a, rfl⟩ := ha
      exact ih _ (by omega) ⟨a + 1, by rw [pow_succ, mul_comm]⟩ h

theorem cadence_closing {r L count origin : ℕ} (hL : 0 < L) (h1 : origin ≤ r)
    (h2 : r < origin + L * count) :
    cadenceValueAt r L count origin (List.replicate (L - 1) 0 ++ [1]) =
      if (r - origin + 1) % L = 0 then 1 else 0 := by
  have hlen : (List.replicate (L - 1) (0 : GF256) ++ [1]).length = L := by simp; omega
  unfold cadenceValueAt
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ← Nat.mod_add_mod]
  have hm := Nat.mod_lt (r - origin) hL
  rcases Nat.lt_or_ge ((r - origin) % L) (L - 1) with hq | hq
  · rw [Nat.mod_eq_of_lt (a := (r - origin) % L + 1) (by omega), ite_eq_right (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hq]
  · rw [show (r - origin) % L = L - 1 by omega, Nat.sub_add_cancel hL, Nat.mod_self,
      ite_eq_left rfl]
    simp [List.getD_eq_getElem?_getD]

theorem cadence_first {r L count : ℕ}
    (h : cadenceValueAt r L count 0 (1 :: List.replicate (L - 1) 0) ≠ 0) :
    r % L = 0 ∧ r < L * count := by
  unfold cadenceValueAt at h
  rw [Nat.sub_zero] at h
  split_ifs at h with h1 h2
  · exact absurd rfl h
  · exact absurd rfl h
  · refine ⟨?_, by omega⟩
    by_contra hne
    obtain ⟨j, hj⟩ : ∃ j, r % L = j + 1 := ⟨r % L - 1, by omega⟩
    rw [hj] at h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate] at h
    split_ifs at h <;> simp at h

theorem cadence_past {r stride count origin : ℕ} {values : List GF256}
    (h : origin + stride * count ≤ r) : cadenceValueAt r stride count origin values = 0 := by
  unfold cadenceValueAt
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact absurd (Or.inr h) h2

/-- Pinned selectors close each call's span and the last table row, and emit only on first rows. -/
theorem systolic_selectors {g : Geometry} {sc : SystolicCols} {calls rows n : ℕ}
    {V : ℕ → ℕ → GF256} (hL : 0 < g.rowsPerCall) (hfit : rows ≤ 2 ^ n)
    (h : List.Forall (fun f => f.Holds V n) (fixSelectors g (.systolic sc) calls rows)) :
    (∀ r < rows / g.rowsPerCall * g.rowsPerCall,
        V sc.last.col r = if (r + 1) % g.rowsPerCall = 0 then 1 else 0) ∧
      (0 < rows → V sc.last.col (rows - 1) = 1) ∧
      (∀ r, rows ≤ r → r < 2 ^ n → V sc.last.col r = 0) ∧
      ∀ r < 2 ^ n, V sc.emit.col r ≠ 0 → r % g.rowsPerCall = 0 ∧ r < g.rowsPerCall * calls := by
  simp only [fixSelectors] at h
  obtain ⟨hlast, hemit, -⟩ := h
  have hdm : rows / g.rowsPerCall * g.rowsPerCall + rows % g.rowsPerCall = rows := by
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  have hseg0 : ∀ r < rows / g.rowsPerCall * g.rowsPerCall,
      cadenceValueAt r g.rowsPerCall (rows / g.rowsPerCall) 0
        (List.replicate (g.rowsPerCall - 1) 0 ++ [1]) =
        if (r + 1) % g.rowsPerCall = 0 then 1 else 0 := fun r hr => by
    rw [cadence_closing hL (Nat.zero_le r) (by rw [zero_add, mul_comm]; exact hr), Nat.sub_zero]
  have hemits : ∀ r < 2 ^ n, V sc.emit.col r ≠ 0 →
      r % g.rowsPerCall = 0 ∧ r < g.rowsPerCall * calls := fun r hr hne => by
    rw [hemit r hr] at hne
    exact cadence_first hne
  by_cases hrest : rows % g.rowsPerCall = 0
  · simp only [hrest, ↓reduceIte] at hlast
    refine ⟨fun r hr => ?_, fun hpos => ?_, fun r hr1 hr2 => ?_, hemits⟩
    · rw [hlast r (by omega)]
      exact hseg0 r hr
    · rw [hlast _ (by omega)]
      show cadenceValueAt _ _ _ _ _ = 1
      rw [hseg0 _ (by omega), Nat.sub_add_cancel hpos, hrest, ite_eq_left rfl]
    · rw [hlast r hr2]
      exact cadence_past (by rw [zero_add, mul_comm]; omega)
  · simp only [hrest, ↓reduceIte] at hlast
    refine ⟨fun r hr => ?_, fun hpos => ?_, fun r hr1 hr2 => ?_, hemits⟩
    · rw [hlast r (by omega)]
      simp [FixedShape.valueAtRow, List.takeWhile, Nat.not_le.mpr hr]
      exact hseg0 r hr
    · rw [hlast _ (by omega)]
      simp [FixedShape.valueAtRow, List.takeWhile, show rows / g.rowsPerCall * g.rowsPerCall ≤
        rows - 1 by omega]
      rw [cadence_closing (by omega) (by omega) (by omega),
        show rows - 1 - rows / g.rowsPerCall * g.rowsPerCall + 1 = rows % g.rowsPerCall by
          omega, Nat.mod_self, ite_eq_left rfl]
    · rw [hlast r hr2]
      simp [FixedShape.valueAtRow, List.takeWhile, show rows / g.rowsPerCall * g.rowsPerCall ≤
        r by omega]
      exact cadence_past (by omega)

theorem cadence_opening {r L count origin : ℕ} (hL : 0 < L) (h1 : origin ≤ r)
    (h2 : r < origin + L * count) (h3 : (r - origin) % L = 0) :
    cadenceValueAt r L count origin (1 :: List.replicate (L - 1) 0) = 1 := by
  have hlen : (1 :: List.replicate (L - 1) (0 : GF256)).length = L := by simp; omega
  unfold cadenceValueAt
  rw [ite_eq_right (by rw [hlen]; omega), ite_eq_right (by omega), h3]
  rfl

/-- Pinned selectors set `idle` on the first row of each block past the calls, the partial block
included, and clear `last` on each row before the table's last that closes no block. -/
theorem systolic_idle_selectors {g : Geometry} {sc : SystolicCols} {calls rows n : ℕ}
    {V : ℕ → ℕ → GF256} (hL : 0 < g.rowsPerCall) (hfit : rows ≤ 2 ^ n)
    (h : List.Forall (fun f => f.Holds V n) (fixSelectors g (.systolic sc) calls rows)) :
    (∀ r, r % g.rowsPerCall = 0 → g.rowsPerCall * calls ≤ r → r < rows →
        V sc.idle.col r = 1) ∧
      ∀ r, r + 1 < rows → (r + 1) % g.rowsPerCall ≠ 0 → V sc.last.col r = 0 := by
  obtain ⟨hlastA, -, -, -⟩ := systolic_selectors hL hfit h
  simp only [fixSelectors] at h
  obtain ⟨hlast, -, hidle⟩ := h
  have hdm : rows / g.rowsPerCall * g.rowsPerCall + rows % g.rowsPerCall = rows := by
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  have hrest := Nat.mod_lt rows hL
  refine ⟨fun r hr hcall hrr => ?_, fun r hr hne => ?_⟩
  · have hcW : calls ≤ rows / g.rowsPerCall := by
      rw [Nat.le_div_iff_mul_le hL, mul_comm]
      omega
    have hcs : calls * g.rowsPerCall + g.rowsPerCall * (rows / g.rowsPerCall - calls) =
        rows / g.rowsPerCall * g.rowsPerCall := by
      rw [mul_comm calls, ← Nat.mul_add, Nat.add_sub_cancel' hcW, mul_comm]
    have hrL : (r - calls * g.rowsPerCall) % g.rowsPerCall = 0 :=
      Nat.sub_mod_eq_zero_of_mod_eq (by rw [hr, Nat.mul_mod_left])
    have h1 : calls * g.rowsPerCall ≤ r := by rw [mul_comm]; exact hcall
    rw [hidle r (by omega)]
    by_cases hz : rows % g.rowsPerCall = 0
    · simp only [hz, ↓reduceIte]
      exact cadence_opening hL h1 (by rw [hcs]; omega) hrL
    · simp only [hz, ↓reduceIte]
      by_cases hw : r < rows / g.rowsPerCall * g.rowsPerCall
      · simp [FixedShape.valueAtRow, List.takeWhile, h1, Nat.not_le.mpr hw]
        exact cadence_opening hL h1 (by rw [hcs]; exact hw) hrL
      · have hd : r - rows / g.rowsPerCall * g.rowsPerCall = 0 := by
          have hm := Nat.sub_mod_eq_zero_of_mod_eq (m := r)
            (n := rows / g.rowsPerCall * g.rowsPerCall) (k := g.rowsPerCall)
            (by rw [hr, Nat.mul_mod_left])
          rwa [Nat.mod_eq_of_lt (by omega)] at hm
        simp [FixedShape.valueAtRow, List.takeWhile, h1, Nat.not_lt.mp hw]
        exact cadence_opening (by omega) (Nat.not_lt.mp hw) (by omega)
          (by rw [hd, Nat.zero_mod])
  · by_cases hw : r < rows / g.rowsPerCall * g.rowsPerCall
    · rw [hlastA r hw, ite_eq_right hne]
    · have hz : rows % g.rowsPerCall ≠ 0 := by omega
      rw [hlast r (by omega)]
      simp only [hz, ↓reduceIte]
      simp [FixedShape.valueAtRow, List.takeWhile, Nat.not_lt.mp hw]
      rw [cadence_closing (by omega) (Nat.not_lt.mp hw) (by omega),
        Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]

/-- Every height the verifier admits holds at least the rows `tableRows` sized the table for. -/
theorem systolic_fits {g : Geometry} {sc : SystolicCols} {calls rows n : ℕ}
    {layout : List ColumnType}
    (h : List.Forall (fun f => f.Fits layout n) (fixSelectors g (.systolic sc) calls rows)) :
    rows ≤ 2 ^ n := by
  simp only [fixSelectors] at h
  obtain ⟨hlast, -⟩ := h
  have hdm : rows / g.rowsPerCall * g.rowsPerCall + rows % g.rowsPerCall = rows := by
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  unfold FixedColumn.Fits at hlast
  split at hlast
  · split_ifs at hlast with hrest
    · obtain ⟨-, -, hle, -⟩ := hlast
      rw [mul_comm] at hle
      omega
    · obtain ⟨-, -, hseg⟩ := hlast
      simp only [FixedShape.SegmentsFit] at hseg
      omega
  · exact hlast.elim

theorem next_row {a i N : ℕ} (hN : 0 < N) :
    (if (a + i) % N + 1 = N then 0 else (a + i) % N + 1) = (a + (i + 1)) % N := by
  rw [← add_assoc, ← Nat.mod_add_mod (a + i) N 1]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (a := (a + i) % N + 1) (by have := Nat.mod_lt (a + i) hN; omega)]

/-- At any admitted height, each call of several rows with nonzero M answers R = X·Y mod M. -/
theorem systolic_answers {p : Params} {calls : ℕ} {t : Table} (ht : table p calls = some t)
    {g : Geometry} (hgeo : Geometry.new p = some g) (hs : g.shape = .systolic)
    {P : ℕ → ℕ → GF256} {n : ℕ} {pub : List GF256}
    (hfix : FixedColumn.ValidAll t.fixed t.virtualLayout n) (hh : t.Holds P n pub)
    {e : Endpoint} (he : (e.busId, e.spec) ∈ t.buses) (hV : e.V = t.virtualTrace P)
    {x : ℕ} (hx : x < 2 ^ n) (hmult : e.mult x ≠ 0) (hM : keyModulus p (e.key x) ≠ 0) :
    Answers p (e.key x) := by
  obtain ⟨hwords, -, hsys⟩ := Geometry.new_spec hgeo
  obtain ⟨hmod, hg⟩ := hsys hs
  obtain ⟨sc, hdecl, hc', hyc, hqc, hcar, hbc, hsh, hatw, hats, hbin⟩ := declare_systolic hs
  set c' := (Decl.declare g ⟨[], 0, none, []⟩).2
  have hdecl' : Decl.declare g ⟨[], 0, none, []⟩ = (.systolic sc, c') := Prod.ext hdecl rfl
  have hbuild : build g (Consts.new g) = (.systolic sc,
      (systolic g (Consts.new g) sc ⟨c', []⟩).circ.flush,
      (systolic g (Consts.new g) sc ⟨c', []⟩).roots) := by
    rw [build, hdecl']
    rfl
  unfold table at ht
  rw [hgeo] at ht
  dsimp only [bind, Option.bind] at ht
  obtain ⟨rows, hrowsEq⟩ : ∃ rows, tableRows g calls = some rows := by
    cases h : tableRows g calls with
    | none =>
      rw [h] at ht
      cases ht
    | some rows => exact ⟨rows, rfl⟩
  rw [hrowsEq] at ht
  dsimp only at ht
  rw [hbuild] at ht
  obtain rfl := Option.some.inj ht
  obtain ⟨husable, hLrows, a, hpow⟩ := tableRows_spec hrowsEq
  have hmany := hg.many
  have hper := hg.rows
  obtain ⟨hlimb, -, -, hlimb32⟩ := hg.limb
  have hlimbPos : 0 < g.limb := by
    rw [hlimb]
    exact Nat.mul_pos hg.limb.2.1 (by have := hg.digit; omega)
  have hfit : rows ≤ 2 ^ n := systolic_fits hfix.1
  obtain ⟨hlastA, hlastB, hlastC, hemits⟩ := systolic_selectors (g := g) (V := e.V) (sc := sc)
    (calls := calls) (rows := rows) (n := n) (by omega) hfit (by rw [hV]; exact hh.2.2.2)
  rw [hper] at hlastA hemits hLrows
  unfold Geometry.usableCalls at husable
  rw [hper] at husable
  have hlastB' := hlastB (by omega)
  simp only [List.mem_singleton, Prod.mk.injEq] at he
  have hmx : e.V sc.emit.col x ≠ 0 := by
    simpa [Endpoint.mult, he.2, spec, Cols.emit] using hmult
  obtain ⟨hxL, hxcalls⟩ := hemits x hx hmx
  obtain ⟨c, rfl⟩ : ∃ c, x = g.limbs * c :=
    ⟨x / g.limbs, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hxL)).symm⟩
  have hcalls : c < calls := by
    by_contra hc
    have := Nat.mul_le_mul_left g.limbs (not_lt.mp hc)
    omega
  have hlw : g.limbWords < g.words := by
    have h2 : 2 * g.limb ≤ g.width + g.limb - 1 :=
      (Nat.le_div_iff_mul_le hlimbPos).mp (by rw [← hg.limbs]; exact hmany)
    unfold Geometry.width at h2
    rw [hg.limbWords]
    omega
  have hlen : ∀ sh ∈ [sc.x, sc.r, sc.m], sh.cols.length = g.words := fun sh hmem => by
    simp only [Shift.cols, Words.cols, List.length_append, List.length_map, List.length_range,
      (hsh sh hmem).1, (hsh sh hmem).2]
    omega
  have hylen : sc.y.cols.length = g.words := by simp [Words.cols, hyc]
  have hkey : e.key (g.limbs * c) = (sc.x.cols ++ sc.y.cols ++ sc.r.cols ++ sc.m.cols).map
      (e.V · (g.limbs * c)) ++ [e.clock (g.limbs * c)] := by
    simp only [Endpoint.key, he.2, spec_slots, Cols.busValues, List.map_append, List.map_map]
    rfl
  have hX : keyValue (e.key (g.limbs * c)) 0 p.words = colsValue e.V (g.limbs * c) sc.x.cols :=
    keyValue_cols [] sc.x.cols _ (by rw [hkey]; simp; rfl) rfl
      (by rw [hlen sc.x (by simp), hwords])
  have hY : keyValue (e.key (g.limbs * c)) p.words p.words =
      colsValue e.V (g.limbs * c) sc.y.cols :=
    keyValue_cols sc.x.cols sc.y.cols _ (by rw [hkey]; simp; rfl)
      (by rw [hlen sc.x (by simp), hwords]) (by rw [hylen, hwords])
  have hR : keyValue (e.key (g.limbs * c)) (2 * p.words) p.words =
      colsValue e.V (g.limbs * c) sc.r.cols :=
    keyValue_cols (sc.x.cols ++ sc.y.cols) sc.r.cols _ (by rw [hkey]; simp; rfl)
      (by rw [List.length_append, hlen sc.x (by simp), hylen, hwords]; ring)
      (by rw [hlen sc.r (by simp), hwords])
  have hMk : keyValue (e.key (g.limbs * c)) (3 * p.words) p.words =
      colsValue e.V (g.limbs * c) sc.m.cols :=
    keyValue_cols (sc.x.cols ++ sc.y.cols ++ sc.r.cols) sc.m.cols _ (by rw [hkey]; simp; rfl)
      (by rw [List.length_append, List.length_append, hlen sc.x (by simp), hylen,
        hlen sc.r (by simp), hwords]; ring)
      (by rw [hlen sc.m (by simp), hwords])
  simp only [Answers, keyModulus, hmod] at hM ⊢
  rw [hMk] at hM
  rw [hX, hY, hR, hMk]
  have hNpos : 0 < 2 ^ n := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℕ, ∀ i, ρ i = (g.limbs * c + 2 ^ n - 1 + i) % 2 ^ n :=
    ⟨_, fun _ => rfl⟩
  have hV' : ∀ r v, e.V v r = match (systolic g (Consts.new g) sc ⟨c', []⟩).circ.sources[v]? with
      | some y => y.read P r | none => 0 := fun r v => by rw [hV]; rfl
  have hrow : ∀ r < 2 ^ n, SystolicRow g sc (systolicOpen g ⟨c', []⟩).1 e.V r
      (if r + 1 = 2 ^ n then 0 else r + 1) := fun r hr =>
    systolic_row hg hc' hcar hbc hsh hyc hqc hatw hats hbin (hV' r)
      (fun col hcol => hh.1 col hcol r hr) (by rw [hV]; exact (holds_emit _ _ _).mp hh.2.1 r hr)
  have hrowAll : ∀ i, SystolicRow g sc (systolicOpen g ⟨c', []⟩).1 e.V (ρ i) (ρ (i + 1)) := by
    intro i
    rw [hρ i, hρ (i + 1), ← next_row hNpos]
    exact hrow _ (Nat.mod_lt _ hNpos)
  have hval : ∀ i, ∀ sh ∈ [sc.x, sc.r, sc.m], colsValue e.V (ρ i) sh.cols < 2 ^ g.width :=
    fun i sh hsh => by
      have := limbsValue_lt (limbs := sh.cols.map fun col => toNat (e.V col (ρ i)))
        (by simpa using ((hrowAll i).regs sh hsh).1)
      simpa [colsValue, hlen sh hsh, Geometry.width] using this
  have hρ1 : ρ 1 = g.limbs * c := by
    rw [hρ, show g.limbs * c + 2 ^ n - 1 + 1 = g.limbs * c + 2 ^ n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hx]
  have hρval : ∀ i, 1 ≤ g.limbs * c + i → ρ i = (g.limbs * c + i - 1) % 2 ^ n := fun i hi => by
    rw [hρ, show g.limbs * c + 2 ^ n - 1 + i = g.limbs * c + i - 1 + 2 ^ n by omega,
      Nat.add_mod_right]
  have hdouble : rows < 2 ^ n → 2 * rows ≤ 2 ^ n := fun hlt => by
    have han : a < n := by
      by_contra hna
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.mp hna)
      omega
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) han
    rw [pow_succ] at this
    omega
  have hWrows : rows / g.limbs * g.limbs ≤ rows := Nat.div_mul_le_self _ _
  have hcW : g.limbs * c + g.limbs ≤ rows / g.limbs * g.limbs := by
    have h1 : c + 1 ≤ rows / g.limbs := by split_ifs at husable <;> omega
    have := Nat.mul_le_mul_left g.limbs h1
    rw [Nat.mul_add, mul_one, mul_comm g.limbs (rows / g.limbs)] at this
    exact this
  have htwo : g.limbs * c + 2 * g.limbs ≤ rows / g.limbs * g.limbs ∨
      (rows / g.limbs * g.limbs = rows ∧ g.limbs * c + g.limbs = rows) := by
    by_cases h2 : c + 2 ≤ rows / g.limbs
    · left
      have := Nat.mul_le_mul_left g.limbs h2
      rw [Nat.mul_add, mul_comm g.limbs (rows / g.limbs)] at this
      omega
    · right
      have hrest : rows % g.limbs = 0 := by
        by_contra hr
        rw [ite_eq_right hr] at husable
        omega
      rw [ite_eq_left hrest] at husable
      have hfull : rows / g.limbs * g.limbs = rows := Nat.div_mul_cancel
        (Nat.dvd_of_mod_eq_zero hrest)
      have hc1 : c + 1 = rows / g.limbs := by omega
      refine ⟨hfull, ?_⟩
      rw [← hfull, ← hc1, Nat.add_mul, one_mul, mul_comm]
  by_cases hdeg : c = 0 ∧ rows < 2 ^ n
  · obtain ⟨rfl, hlt⟩ := hdeg
    exfalso
    apply hM
    have h2 := hdouble hlt
    have hregs := held_regs hg (σ := fun t => ρ (rows + 1 + t)) (K := 2 ^ n - rows)
      (fun t _ => hrowAll _)
      (fun t ht => by
        rw [hρ, show g.limbs * 0 + 2 ^ n - 1 + (rows + 1 + t) = rows + t + 2 ^ n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact hlastC _ (by omega) (by omega))
      (2 ^ n - rows) le_rfl
    have hm : colsValue e.V (ρ (rows + 1 + (2 ^ n - rows))) sc.m.cols =
        colsValue e.V (ρ (rows + 1 + 0)) sc.m.cols / 2 ^ (g.limb * (2 ^ n - rows)) :=
      hregs.2 sc.m (by simp)
    have hK : ρ (rows + 1 + (2 ^ n - rows)) = g.limbs * 0 := by
      rw [hρ, show g.limbs * 0 + 2 ^ n - 1 + (rows + 1 + (2 ^ n - rows)) = 2 ^ n + 2 ^ n by
        omega, Nat.add_mod_right, Nat.mod_self, mul_zero]
    have hwk : g.width ≤ g.limb * (2 ^ n - rows) := by
      have h1 : g.width ≤ g.limb * g.limbs := by
        rw [hg.limbs]
        exact le_cover hlimbPos
      exact le_trans h1 (Nat.mul_le_mul_left _ (by omega))
    rw [hK] at hm
    rw [hm]
    exact Nat.div_eq_of_lt (lt_of_lt_of_le (hval _ sc.m (by simp))
      (Nat.pow_le_pow_right (by norm_num) hwk))
  have hc0 : c = 0 → rows = 2 ^ n := fun h0 => by
    by_contra hne
    exact hdeg ⟨h0, lt_of_le_of_ne hfit hne⟩
  have hlastρ : ∀ i < 2 * g.limbs,
      e.V sc.last.col (ρ i) = if i % g.limbs = 0 then 1 else 0 := by
    intro i hi
    by_cases h0 : g.limbs * c + i = 0
    · have hi0 : i = 0 := by omega
      have hcz : c = 0 := by
        rcases Nat.eq_zero_or_pos c with h | h
        · exact h
        · have := Nat.mul_pos (show 0 < g.limbs by omega) h
          omega
      have hrN := hc0 hcz
      rw [hρ, show g.limbs * c + 2 ^ n - 1 + i = rows - 1 by omega,
        Nat.mod_eq_of_lt (by omega), hlastB', hi0, Nat.zero_mod, ite_eq_left rfl]
    · rw [hρval i (by omega)]
      by_cases hα : g.limbs * c + i - 1 < rows / g.limbs * g.limbs
      · rw [Nat.mod_eq_of_lt (by omega), hlastA _ hα,
          show g.limbs * c + i - 1 + 1 = g.limbs * c + i by omega, Nat.mul_add_mod]
      · have hiL : i % g.limbs = i - g.limbs := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rcases htwo with h2 | ⟨hWr, hcL⟩
        · omega
        · by_cases hrN : rows = 2 ^ n
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              hlastA _ (by omega), ite_eq_right (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
              ite_eq_right (by omega)]
          · have h2r := hdouble (lt_of_le_of_ne hfit hrN)
            rw [Nat.mod_eq_of_lt (by omega), hlastC _ (by omega) (by omega),
              ite_eq_right (by omega)]
  have hcall : SystolicCall g sc (systolicOpen g ⟨c', []⟩).1 e.V ρ :=
    ⟨fun i _ => hrowAll i, hlastρ⟩
  have hclose : carryAt g sc e.V (ρ (2 * g.limbs)) (g.limbDigits + (g.limbDigits - 1)) =
      2 ^ (g.carryBits - 1) := by
    have hρ2 := hρval (2 * g.limbs) (by omega)
    by_cases hα : g.limbs * c + 2 * g.limbs - 1 < rows / g.limbs * g.limbs
    · rw [hρ2, Nat.mod_eq_of_lt (by omega)]
      refine (hrow _ (by omega)).close_carry hg ?_
      rw [hlastA _ hα, show g.limbs * c + 2 * g.limbs - 1 + 1 = g.limbs * (c + 2) by
        rw [Nat.mul_add]; omega, Nat.mul_mod_right, ite_eq_left rfl]
    · rcases htwo with h2 | ⟨hWr, hcL⟩
      · omega
      · by_cases hrN : rows = 2 ^ n
        · rw [hρ2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          refine (hrow _ (by omega)).close_carry hg ?_
          rw [hlastA _ (by omega), show g.limbs * c + 2 * g.limbs - 1 - 2 ^ n + 1 = g.limbs by
            omega, Nat.mod_self, ite_eq_left rfl]
        · have h2r := hdouble (lt_of_le_of_ne hfit hrN)
          have htl := hg.tail
          have hm0 : 0 < g.limbDigits := hg.limb.2.1
          have hdrain := tail_drain hg (σ := fun t => ρ (2 * g.limbs + t)) (K := 2 ^ n - rows)
            (fun t _ => hrowAll _)
            (fun t ht => by
              rw [hρval _ (by omega)]
              by_cases hwrap : g.limbs * c + (2 * g.limbs + t) - 1 < 2 ^ n
              · rw [Nat.mod_eq_of_lt hwrap]
                exact hlastC _ (by omega) hwrap
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                  hlastA _ (by omega), ite_eq_right (by rw [Nat.mod_eq_of_lt (by omega)]; omega)])
            (by
              rw [hρval _ (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                hlastA _ (by omega), show g.limbs * c + (2 * g.limbs + (2 ^ n - rows)) - 1 -
                  2 ^ n + 1 = g.limbs by omega, Nat.mod_self, ite_eq_left rfl])
            (fun q hq => by
              have hpart := (hcall.partials hg).2 (g.limbs - 1) (by omega) (q + g.limbDigits) hq
              rw [show g.limbs + 1 + (g.limbs - 1) = 2 * g.limbs + 0 by omega, ← add_assoc]
                at hpart
              rw [hpart]
              refine callPartial_zero (fun i hi _ => ?_)
                (by rw [hg.slots]; exact le_max_left _ _)
                (by rw [hg.slots]; exact le_max_right _ _)
              have := Nat.mul_le_mul_left g.limbDigits (show i ≤ g.limbs - 1 by omega)
              have h3 : g.limbDigits * (g.limbs + (g.limbs - 1)) = g.limbDigits * g.limbs +
                g.limbDigits * (g.limbs - 1) := by rw [Nat.mul_add]
              have h4 : g.limbDigits * (g.limbs - 1) + g.limbDigits = g.limbDigits * g.limbs := by
                rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
              omega)
          simpa using hdrain
  obtain ⟨hRM, hmodR⟩ := systolic_call hg hcall hclose hlen hylen
  rw [hρ1] at hRM hmodR
  exact ⟨hRM, hmodR⟩

/-- In each block past the calls of a table of calls of several rows, below its built height,
a table with the same roots spells X = Y = R = 0, and M = 1 on the first row and 0 below. -/
theorem systolic_idle {p : Params} {calls : ℕ} {t u : Table} (ht : table p calls = some t)
    (hu : t.SameRoots u) {g : Geometry} (hgeo : Geometry.new p = some g)
    (hs : g.shape = .systolic) {P : ℕ → ℕ → GF256} {n : ℕ} {pub : List GF256}
    (hadm : u.Admits n) (hh : u.Holds P n pub)
    {e : Endpoint} (he : (e.busId, e.spec) ∈ u.buses) (hV : e.V = u.virtualTrace P)
    {rows : ℕ} (hrows : tableRows g calls = some rows) {r : ℕ}
    (hcall : g.rowsPerCall * calls ≤ r) (hr : r < rows) :
    keyValue (e.key r) 0 p.words = 0 ∧ keyValue (e.key r) p.words p.words = 0 ∧
      keyValue (e.key r) (2 * p.words) (resultWords p) = 0 ∧
      keyModulus p (e.key r) = if r % g.rowsPerCall = 0 then 1 else 0 := by
  have hht := (hu.holds_iff P n pub).mpr hh
  obtain ⟨ast, rfl, -⟩ := hu
  have hfix := hadm.2.2.2.1
  obtain ⟨hwords, -, hsys⟩ := Geometry.new_spec hgeo
  obtain ⟨hmod, hg⟩ := hsys hs
  obtain ⟨sc, hdecl, hc', hyc, hqc, hcar, hbc, hsh, hatw, hats, hbin⟩ := declare_systolic hs
  set c' := (Decl.declare g ⟨[], 0, none, []⟩).2
  have hdecl' : Decl.declare g ⟨[], 0, none, []⟩ = (.systolic sc, c') := Prod.ext hdecl rfl
  have hbuild : build g (Consts.new g) = (.systolic sc,
      (systolic g (Consts.new g) sc ⟨c', []⟩).circ.flush,
      (systolic g (Consts.new g) sc ⟨c', []⟩).roots) := by
    rw [build, hdecl']
    rfl
  unfold table at ht
  rw [hgeo] at ht
  dsimp only [bind, Option.bind] at ht
  rw [hrows] at ht
  dsimp only at ht
  rw [hbuild] at ht
  obtain rfl := Option.some.inj ht
  have hmany := hg.many
  have hper := hg.rows
  obtain ⟨hlimb, -, -, -⟩ := hg.limb
  have hlimbPos : 0 < g.limb := by
    rw [hlimb]
    exact Nat.mul_pos hg.limb.2.1 (by have := hg.digit; omega)
  have hL : 0 < g.rowsPerCall := by omega
  have hfit : rows ≤ 2 ^ n := systolic_fits hfix.1
  obtain ⟨hidle, hlast0⟩ := systolic_idle_selectors (g := g) (V := e.V) (sc := sc)
    (calls := calls) (rows := rows) (n := n) hL hfit (by rw [hV]; exact hht.2.2.2)
  simp only [List.mem_singleton, Prod.mk.injEq] at he
  have hV' : ∀ r v, e.V v r = match (systolic g (Consts.new g) sc ⟨c', []⟩).circ.sources[v]? with
      | some y => y.read P r | none => 0 := fun r v => by rw [hV]; rfl
  have hrow : ∀ r < 2 ^ n, SystolicRow g sc (systolicOpen g ⟨c', []⟩).1 e.V r
      (if r + 1 = 2 ^ n then 0 else r + 1) := fun r hr =>
    systolic_row hg hc' hcar hbc hsh hyc hqc hatw hats hbin (hV' r)
      (fun col hcol => hht.1 col hcol r hr) (by rw [hV]; exact (holds_emit _ _ _).mp hht.2.1 r hr)
  have hlw : g.limbWords < g.words := by
    have h2 : 2 * g.limb ≤ g.width + g.limb - 1 :=
      (Nat.le_div_iff_mul_le hlimbPos).mp (by rw [← hg.limbs]; exact hmany)
    unfold Geometry.width at h2
    rw [hg.limbWords]
    omega
  have hlen : ∀ sh ∈ [sc.x, sc.r, sc.m], sh.cols.length = g.words := fun sh hmem => by
    simp only [Shift.cols, Words.cols, List.length_append, List.length_map, List.length_range,
      (hsh sh hmem).1, (hsh sh hmem).2]
    omega
  have hylen : sc.y.cols.length = g.words := by simp [Words.cols, hyc]
  have hkey : e.key r = (sc.x.cols ++ sc.y.cols ++ sc.r.cols ++ sc.m.cols).map (e.V · r) ++
      [e.clock r] := by
    simp only [Endpoint.key, he.2, spec_slots, Cols.busValues, List.map_append, List.map_map]
    rfl
  set L := g.rowsPerCall with hLdef
  set K := r % L with hK
  set f := L * (r / L) with hf
  have hfK : f + K = r := Nat.div_add_mod r L
  have hKL : K < L := Nat.mod_lt r hL
  have hfmod : f % L = 0 := Nat.mul_mod_right L (r / L)
  have hfcall : L * calls ≤ f :=
    Nat.mul_le_mul_left L ((Nat.le_div_iff_mul_le hL).mpr (by rw [mul_comm]; exact hcall))
  obtain ⟨hmf, hzf⟩ := (hrow f (by omega)).idle (by
    rw [hidle f hfmod hfcall (by omega)]
    exact one_ne_zero)
  obtain ⟨hhold, hshift⟩ := held_regs hg (σ := fun t => f + t) (K := K)
    (fun t ht => by
      have := hrow (f + t) (by omega)
      rwa [ite_eq_right (by omega)] at this)
    (fun t ht => hlast0 (f + t) (by omega) (by
      rw [hf, show L * (r / L) + t + 1 = t + 1 + L * (r / L) by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
      omega))
    K le_rfl
  simp only [add_zero, hfK] at hhold hshift
  have hm1 : colsValue e.V f sc.m.cols = 1 :=
    colsValue_idle (List.ne_nil_of_length_pos (by rw [hlen sc.m (by simp)]; exact hg.words)) hmf
  have hx0 : colsValue e.V r sc.x.cols = 0 := by
    rw [hshift sc.x (by simp), colsValue_zero fun col hc => hzf col (by simp [hc]),
      Nat.zero_div]
  have hr0 : colsValue e.V r sc.r.cols = 0 := by
    rw [hshift sc.r (by simp), colsValue_zero fun col hc => hzf col (by simp [hc]),
      Nat.zero_div]
  have hy0 : colsValue e.V r sc.y.cols = 0 := colsValue_zero fun col hc => by
    rw [hhold col (List.mem_append_left _ hc)]
    exact hzf col (by simp [hc])
  have hm : colsValue e.V r sc.m.cols = if K = 0 then 1 else 0 := by
    rw [hshift sc.m (by simp), hm1]
    split_ifs with h0
    · rw [h0, mul_zero, pow_zero, Nat.div_one]
    · exact Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.mul_ne_zero (by omega) h0))
  have hX : keyValue (e.key r) 0 p.words = colsValue e.V r sc.x.cols :=
    keyValue_cols [] sc.x.cols _ (by rw [hkey]; simp; rfl) rfl
      (by rw [hlen sc.x (by simp), hwords])
  have hY : keyValue (e.key r) p.words p.words = colsValue e.V r sc.y.cols :=
    keyValue_cols sc.x.cols sc.y.cols _ (by rw [hkey]; simp; rfl)
      (by rw [hlen sc.x (by simp), hwords]) (by rw [hylen, hwords])
  have hR : keyValue (e.key r) (2 * p.words) p.words = colsValue e.V r sc.r.cols :=
    keyValue_cols (sc.x.cols ++ sc.y.cols) sc.r.cols _ (by rw [hkey]; simp; rfl)
      (by rw [List.length_append, hlen sc.x (by simp), hylen, hwords]; ring)
      (by rw [hlen sc.r (by simp), hwords])
  have hMk : keyValue (e.key r) (3 * p.words) p.words = colsValue e.V r sc.m.cols :=
    keyValue_cols (sc.x.cols ++ sc.y.cols ++ sc.r.cols) sc.m.cols _ (by rw [hkey]; simp; rfl)
      (by rw [List.length_append, List.length_append, hlen sc.x (by simp), hylen,
        hlen sc.r (by simp), hwords]; ring)
      (by rw [hlen sc.m (by simp), hwords])
  simp only [keyModulus, resultWords, hmod]
  rw [hX, hY, hR, hMk]
  exact ⟨hx0, hy0, hr0, hm⟩

/-! ## Either shape -/

/-- Every table sharing the modmul table's fields and root values gives R = X·Y on each key it emits
when it does not reduce, and R = X·Y mod M when it does and M is nonzero, in either shape. -/
theorem table_multiplies {p : Params} {calls : ℕ} {t u : Table} (ht : table p calls = some t)
    (hu : t.SameRoots u) (hws : ∀ ws, p.modulus = .fixed ws → ∀ w ∈ ws, w < 2 ^ 32)
    {P : ℕ → ℕ → GF256} {n : ℕ} {pub : List GF256} (hadm : u.Admits n) (hh : u.Holds P n pub)
    {e : Endpoint} (he : (e.busId, e.spec) ∈ u.buses) (hV : e.V = u.virtualTrace P)
    {x : ℕ} (hx : x < 2 ^ n) (hmult : e.mult x ≠ 0)
    (hM : p.modulus = .unreduced ∨ keyModulus p (e.key x) ≠ 0) :
    Answers p (e.key x) := by
  have hht := (hu.holds_iff P n pub).mpr hh
  obtain ⟨ast, rfl, -⟩ := hu
  obtain ⟨g, hgeo⟩ : ∃ g, Geometry.new p = some g := by
    unfold table at ht
    cases h : Geometry.new p with
    | none =>
      rw [h] at ht
      cases ht
    | some g => exact ⟨g, rfl⟩
  cases hs : g.shape with
  | single => exact single_answers ht hgeo hs hws hht he hV hx
  | systolic =>
    have hmod := ((Geometry.new_spec hgeo).2.2 hs).1
    exact systolic_answers ht hgeo hs hadm.2.2.2.1 hht he hV hx hmult
      (hM.resolve_left (by simp [hmod]))

end HekateGadgets.Modmul
