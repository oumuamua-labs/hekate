-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Air.Sat
public import Hekate.Transcript.Encoding

/-!
# The bytes a program id hashes

A verifier pins a program by its id, and the id is the hash of one stream of bytes, the stream
`absorb_program` in `hekate_program::digest` writes and `program_preimage` returns. A statement
about the program a verifier pins is a statement about those bytes, and it needs a reading of them
that leaves nothing to interpretation: one decoder, total and bounded, that reads back every
stream the writer produces and accepts only the encodings of what it decodes.

The reading is built from formats. A format pairs an encoder with a decoder and carries two laws:
a value the encoder writes decodes to itself in front of any continuation, and every input the
decoder accepts is the encoding of what it decodes, followed by the rest. The first law says the
decoder reads what the writer means; the second makes the encoding canonical, since no two inputs
decode to one value. Numbers of a fixed width, exact tags, pairs, counted lists, options and
isomorphisms each prove both laws once, and every format composed from them inherits both.

The stream carries more than `Sat` reads: table names, bus labels, clock waivers and the inline
chiplets, whose constraints already sit in the main table, enter the id, and a chiplet's name its
transcript header besides. `Stream` holds everything written, which the laws need, and
`Stream.program` reads off the `Program` that `Sat` judges: each expander placed as
`VirtualExpander` places it, each virtual layout the one its expander makes. With the laws and a
collision-resistant hash, a statement about `Stream.program` of the decoded bytes is a statement
about the program the id pins, and about no other.
-/

@[expose] public section

namespace Hekate.Preimage

open Transcript

/-- A decoder: the value read from the front of the input and the rest, or a refusal. -/
abbrev Parser (α : Type) := List (Fin 256) → Option (α × List (Fin 256))

/-- An encoder and a decoder of the values `ok` holds of, with both laws. -/
structure Format (α : Type) where
  ok : α → Prop
  encode : α → List (Fin 256)
  decode : Parser α
  decode_encode : ∀ a rest, ok a → decode (encode a ++ rest) = some (a, rest)
  encode_decode : ∀ bs a rest, decode bs = some (a, rest) → ok a ∧ bs = encode a ++ rest

theorem fromLE_lt : ∀ bs : List (Fin 256), fromLE bs < 256 ^ bs.length
  | [] => by simp [fromLE]
  | b :: bs => by
    have ih := fromLE_lt bs
    have hb := b.isLt
    simp only [fromLE, List.length_cons, pow_succ']
    generalize 256 ^ bs.length = p at ih ⊢
    omega

theorem leBytes_fromLE : ∀ bs : List (Fin 256), leBytes bs.length (fromLE bs) = bs
  | [] => rfl
  | b :: bs => by
    have hb := b.isLt
    simp only [List.length_cons, leBytes, fromLE]
    congr 1
    · ext
      simp only
      omega
    · have h : (b.val + 256 * fromLE bs) / 256 = fromLE bs := by omega
      rw [h, leBytes_fromLE bs]

namespace Format

variable {α β : Type}

/-- A number in `k` little-endian bytes. -/
def nat (k : ℕ) : Format ℕ where
  ok n := n < 256 ^ k
  encode := leBytes k
  decode bs := if (bs.take k).length = k then some (fromLE (bs.take k), bs.drop k) else none
  decode_encode n rest hn := by
    have hl := length_leBytes k n
    simp [hl, List.take_left' hl, List.drop_left' hl, fromLE_leBytes, Nat.mod_eq_of_lt hn]
  encode_decode bs n rest h := by
    by_cases ht : (bs.take k).length = k
    · simp only [ht, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, ?_⟩
      · have := fromLE_lt (bs.take k)
        rwa [ht] at this
      · conv_lhs => rw [← List.take_append_drop k bs, ← leBytes_fromLE (bs.take k), ht]
    · split at h
      · contradiction
      · cases h

/-- Exactly the bytes `tag`. -/
def exact (tag : List (Fin 256)) : Format Unit where
  ok _ := True
  encode _ := tag
  decode bs := if bs.take tag.length = tag then some ((), bs.drop tag.length) else none
  decode_encode _ rest _ := by
    simp
  encode_decode bs _ rest h := by
    by_cases ht : bs.take tag.length = tag
    · simp only [ht, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      refine ⟨trivial, ?_⟩
      calc bs = bs.take tag.length ++ bs.drop tag.length := (List.take_append_drop _ _).symm
        _ = tag ++ rest := by rw [ht, h.2]
    · simp [ht] at h

/-- A truth value in one byte, 0 or 1. -/
def bool : Format Bool where
  ok _ := True
  encode b := [if b then 1 else 0]
  decode
    | b :: bs => if b = 0 then some (false, bs) else if b = 1 then some (true, bs) else none
    | [] => none
  decode_encode b rest _ := by
    cases b <;> simp
  encode_decode bs b rest h := by
    match bs with
    | [] => simp at h
    | c :: cs =>
      by_cases h0 : c = 0
      · subst h0
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        simp
      · by_cases h1 : c = 1
        · subst h1
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          simp
        · simp [h0, h1] at h

/-- `f`'s value, then `g`'s. -/
def seq (f : Format α) (g : Format β) : Format (α × β) where
  ok p := f.ok p.1 ∧ g.ok p.2
  encode p := f.encode p.1 ++ g.encode p.2
  decode bs := do
    let (a, r) ← f.decode bs
    let (b, r') ← g.decode r
    pure ((a, b), r')
  decode_encode p rest hp := by
    simp [List.append_assoc, f.decode_encode _ _ hp.1, g.decode_encode _ _ hp.2]
  encode_decode bs p rest h := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨⟨a, r⟩, ha, ⟨b, r'⟩, hb, he⟩ := h
    obtain ⟨hoa, rfl⟩ := f.encode_decode _ _ _ ha
    obtain ⟨hob, rfl⟩ := g.encode_decode _ _ _ hb
    cases he
    exact ⟨⟨hoa, hob⟩, by simp [List.append_assoc]⟩

/-- `n` values of `f`, one after another. -/
def items (f : Format α) : ℕ → Parser (List α)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
    let (a, r) ← f.decode bs
    let (as, r') ← items f n r
    pure (a :: as, r')

theorem items_encode (f : Format α) :
    ∀ (as : List α) (rest : List (Fin 256)), (∀ a ∈ as, f.ok a) →
      items f as.length (as.flatMap f.encode ++ rest) = some (as, rest)
  | [], rest, _ => rfl
  | a :: as, rest, h => by
    simp only [List.length_cons, items, List.flatMap_cons, List.append_assoc]
    rw [f.decode_encode _ _ (h a List.mem_cons_self)]
    simp [items_encode f as rest fun x hx => h x (List.mem_cons_of_mem a hx)]

theorem items_decode (f : Format α) :
    ∀ (n : ℕ) (bs : List (Fin 256)) (as : List α) (rest : List (Fin 256)),
      items f n bs = some (as, rest) →
        as.length = n ∧ (∀ a ∈ as, f.ok a) ∧ bs = as.flatMap f.encode ++ rest
  | 0, bs, as, rest, h => by
    simp only [items, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | n + 1, bs, as, rest, h => by
    simp only [items, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨⟨a, r⟩, ha, ⟨as', r'⟩, hs, he⟩ := h
    cases he
    obtain ⟨hoa, rfl⟩ := f.encode_decode _ _ _ ha
    obtain ⟨hl, hos, rfl⟩ := items_decode f n _ _ _ hs
    refine ⟨by simp [hl], ?_, by simp [List.append_assoc]⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hoa
    · exact hos x hx

/-- A list: its length in eight bytes, then its items. -/
def list (f : Format α) : Format (List α) where
  ok as := as.length < 256 ^ 8 ∧ ∀ a ∈ as, f.ok a
  encode as := leBytes 8 as.length ++ as.flatMap f.encode
  decode bs := do
    let (n, r) ← (nat 8).decode bs
    items f n r
  decode_encode as rest h := by
    simp only [List.append_assoc, Option.bind_eq_bind]
    rw [show leBytes 8 as.length = (nat 8).encode as.length from rfl,
      (nat 8).decode_encode _ _ h.1]
    simp [items_encode f as rest h.2]
  encode_decode bs as rest h := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨n, r⟩, hn, hs⟩ := h
    obtain ⟨hon, rfl⟩ := (nat 8).encode_decode _ _ _ hn
    obtain ⟨hl, hos, rfl⟩ := items_decode f n _ _ _ hs
    subst hl
    exact ⟨⟨hon, hos⟩, by simp [nat, List.append_assoc]⟩

/-- An option: the byte 0 for none, the byte 1 and `f`'s value for some. -/
def option (f : Format α) : Format (Option α) where
  ok
    | none => True
    | some a => f.ok a
  encode
    | none => [0]
    | some a => 1 :: f.encode a
  decode
    | b :: bs =>
      if b = 0 then some (none, bs)
      else if b = 1 then (f.decode bs).map fun (a, r) => (some a, r)
      else none
    | [] => none
  decode_encode o rest h := by
    cases o with
    | none => simp
    | some a => simp [f.decode_encode _ _ h]
  encode_decode bs o rest h := by
    match bs with
    | [] => simp at h
    | c :: cs =>
      by_cases h0 : c = 0
      · subst h0
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        simp
      · by_cases h1 : c = 1
        · subst h1
          simp only [show (1 : Fin 256) ≠ 0 by decide, ↓reduceIte, Option.map_eq_some_iff,
            Prod.exists, Prod.mk.injEq] at h
          obtain ⟨a, r, ha, rfl, rfl⟩ := h
          obtain ⟨hoa, rfl⟩ := f.encode_decode _ _ _ ha
          exact ⟨hoa, by simp⟩
        · simp [h0, h1] at h

/-- `f` carried across an isomorphism of its well-formed values: `into` takes a value to `f`'s
side and `out` back. -/
def map (f : Format α) (out : α → β) (into : β → α) (h : ∀ a, f.ok a → into (out a) = a) :
    Format β where
  ok b := f.ok (into b) ∧ out (into b) = b
  encode b := f.encode (into b)
  decode bs := (f.decode bs).map fun (a, r) => (out a, r)
  decode_encode b rest hb := by
    simp [f.decode_encode _ _ hb.1, hb.2]
  encode_decode bs b rest hd := by
    simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hd
    obtain ⟨a, r, ha, rfl, rfl⟩ := hd
    obtain ⟨hoa, rfl⟩ := f.encode_decode _ _ _ ha
    exact ⟨⟨by rw [h a hoa]; exact hoa, by rw [h a hoa]⟩, by rw [h a hoa]⟩

/-- One tag byte below `n`, then a value of the format the tag names. -/
def tagged (n : ℕ) (hn : n ≤ 256) (β : ℕ → Type) (fs : (k : ℕ) → Format (β k)) :
    Format (Σ k : Fin n, β k.val) where
  ok p := (fs p.1.val).ok p.2
  encode p := ⟨p.1.val, lt_of_lt_of_le p.1.isLt hn⟩ :: (fs p.1.val).encode p.2
  decode
    | c :: cs =>
      if h : c.val < n then ((fs c.val).decode cs).map fun (b, r) => (⟨⟨c.val, h⟩, b⟩, r)
      else none
    | [] => none
  decode_encode p rest hp := by
    obtain ⟨⟨k, hk⟩, b⟩ := p
    simp [hk, (fs k).decode_encode _ _ hp]
  encode_decode bs p rest h := by
    match bs with
    | [] => simp at h
    | c :: cs =>
      by_cases hc : c.val < n
      · simp only [hc, ↓reduceDIte, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
        obtain ⟨b, r, hb, rfl, rfl⟩ := h
        obtain ⟨hob, rfl⟩ := (fs c.val).encode_decode _ _ _ hb
        exact ⟨hob, by simp⟩
      · simp [hc] at h

/-- Nothing: a case that carries no payload. -/
def unit : Format Unit := exact []

/-- A byte. -/
def byte : Format (Fin 256) :=
  map (nat 1) (fun n => ⟨n % 256, Nat.mod_lt _ (by norm_num)⟩) Fin.val fun n hn =>
    Nat.mod_eq_of_lt (by simpa [nat] using hn)

/-- Bytes with their count in eight bytes, as `absorb_program` writes a name or a label. -/
def bytes : Format (List (Fin 256)) := list byte

/-- A field element in `w` little-endian bytes of its tower coordinates, low half first, the number
that `Block128::serialize` writes in sixteen bytes and `Block256::serialize` in thirty-two. -/
def field (w : ℕ) (hw : w ≤ 32) : Format GF256 :=
  map (nat w) Coords.ofNat Coords.toNat fun n hn => Coords.toNat_ofNat n <| by
    calc n < 256 ^ w := hn
      _ ≤ 256 ^ 32 := Nat.pow_le_pow_right (by norm_num) hw
      _ = 2 ^ Coords.width GF256 := by rfl

end Format

/-- `PermutationCheckSpec` as `absorb_perm_spec` writes it. The relation reads the kind, the key
sources and both selectors; each source's label and the clock waiver enter the id alone. -/
structure Spec where
  kind : BusKind
  sources : List (BusSource × List (Fin 256))
  selector : Option ℕ
  recvSelector : Option ℕ
  clockWaiver : Option (List (Fin 256))
deriving DecidableEq

/-- `ExpansionEntry` as `absorb_expander` writes it, before `VirtualExpander` places a fresh entry
at the next physical column. -/
inductive Entry where
  | expandBits (count : ℕ) (storage : ColumnType)
  | passThrough (count : ℕ) (storage : ColumnType)
  | controlBits (count : ℕ)
  | reusePassThrough (start count : ℕ) (storage : ColumnType)
  | reuseExpandBits (start count : ℕ) (storage : ColumnType)
deriving DecidableEq

/-- A table as `absorb_chiplet_def` writes it. -/
structure Def where
  name : List (Fin 256)
  layout : List ColumnType
  ast : ConstraintAst GF256
  boundaries : List BoundaryConstraint
  buses : List (List (Fin 256) × Spec)
  fixed : List FixedColumn
  expander : Option (List Entry)
deriving DecidableEq

/-- The stream `absorb_program` writes: the main table and its chiplets, the main table's column
count and the program's public input count, and the inline chiplets with their kernel hints. -/
structure Stream where
  main : Def
  chiplets : List Def
  numColumns : ℕ
  numPublicInputs : ℕ
  inlineChiplets : List Def
  inlineKernels : List (ℕ × ℕ × ℕ)
deriving DecidableEq

/-- `hekate-program-id-v2`, the version tag `absorb_program` writes first. -/
def versionTag : List (Fin 256) :=
  [104, 101, 107, 97, 116, 101, 45, 112, 114, 111, 103, 114, 97, 109, 45, 105, 100, 45, 118, 50]

namespace Format

/-- `column_type_tag`. -/
def columnType : Format ColumnType :=
  map (tagged 6 (by norm_num) (fun _ => Unit) fun _ => unit)
    (fun p => match p.1.val with
      | 0 => .bit
      | 1 => .b8
      | 2 => .b16
      | 3 => .b32
      | 4 => .b64
      | _ => .b128)
    (fun
      | .bit => ⟨⟨0, by decide⟩, ()⟩
      | .b8 => ⟨⟨1, by decide⟩, ()⟩
      | .b16 => ⟨⟨2, by decide⟩, ()⟩
      | .b32 => ⟨⟨3, by decide⟩, ()⟩
      | .b64 => ⟨⟨4, by decide⟩, ()⟩
      | .b128 => ⟨⟨5, by decide⟩, ()⟩)
    fun p _ => by
      obtain ⟨⟨k, hk⟩, _⟩ := p
      interval_cases k <;> rfl

/-- `BusKind` as `absorb_perm_spec` tags it. -/
def busKind : Format BusKind :=
  map (tagged 2 (by norm_num) (fun _ => Unit) fun _ => unit)
    (fun p => match p.1.val with
      | 0 => .permutation
      | _ => .lookup)
    (fun
      | .permutation => ⟨⟨0, by decide⟩, ()⟩
      | .lookup => ⟨⟨1, by decide⟩, ()⟩)
    fun p _ => by
      obtain ⟨⟨k, hk⟩, _⟩ := p
      interval_cases k <;> rfl

/-- `Side` as `absorb_source` tags an `EmitRank`. -/
def side : Format Side :=
  map (tagged 2 (by norm_num) (fun _ => Unit) fun _ => unit)
    (fun p => match p.1.val with
      | 0 => .request
      | _ => .response)
    (fun
      | .request => ⟨⟨0, by decide⟩, ()⟩
      | .response => ⟨⟨1, by decide⟩, ()⟩)
    fun p _ => by
      obtain ⟨⟨k, hk⟩, _⟩ := p
      interval_cases k <;> rfl

/-- The payload of `Source`'s case `k` in `absorb_source`. -/
def SourceCase : ℕ → Type
  | 0 => ℕ
  | 1 => List ℕ
  | 2 => ℕ
  | 3 => ℕ
  | 4 => ℕ
  | 5 => ℕ
  | _ + 6 => Side

/-- The format of each payload: indices and counts as `u64`, `Const` as `u128`. -/
def sourceCase : (k : ℕ) → Format (SourceCase k)
  | 0 => nat 8
  | 1 => list (nat 8)
  | 2 => nat 8
  | 3 => nat 16
  | 4 => nat 8
  | 5 => nat 8
  | _ + 6 => side

/-- `absorb_source`. -/
def busSource : Format BusSource :=
  map (tagged 7 (by norm_num) SourceCase sourceCase)
    (fun
      | ⟨⟨0, _⟩, c⟩ => .column c
      | ⟨⟨1, _⟩, cs⟩ => .columns cs
      | ⟨⟨2, _⟩, n⟩ => .rowIndexLeBytes n
      | ⟨⟨3, _⟩, v⟩ => .const v
      | ⟨⟨4, _⟩, k⟩ => .rowIndexByte k
      | ⟨⟨5, _⟩, c⟩ => .phaseColumn c
      | ⟨⟨_ + 6, _⟩, s⟩ => .emitRank s)
    (fun
      | .column c => ⟨⟨0, by decide⟩, c⟩
      | .columns cs => ⟨⟨1, by decide⟩, cs⟩
      | .rowIndexLeBytes n => ⟨⟨2, by decide⟩, n⟩
      | .const v => ⟨⟨3, by decide⟩, v⟩
      | .rowIndexByte k => ⟨⟨4, by decide⟩, k⟩
      | .phaseColumn c => ⟨⟨5, by decide⟩, c⟩
      | .emitRank s => ⟨⟨6, by decide⟩, s⟩)
    fun p _ => by
      obtain ⟨⟨k, hk⟩, _⟩ := p
      interval_cases k <;> rfl

/-- `absorb_perm_spec`. -/
def spec : Format Spec :=
  map (seq busKind (seq (list (seq busSource bytes))
      (seq (option (nat 8)) (seq (option (nat 8)) (option bytes)))))
    (fun (k, s, sel, recv, waiver) => ⟨k, s, sel, recv, waiver⟩)
    (fun s => (s.kind, s.sources, s.selector, s.recvSelector, s.clockWaiver))
    fun _ _ => rfl

/-- A `ProgramCell` as `absorb_expr` writes it, the column in four bytes and then the row flag. The column
stays below 2³², where the verifier refuses any wider (`hekate_verifier::prepared::check_cell_columns`). -/
def cell : Format ProgramCell :=
  map (seq (nat 4) bool) (fun (c, n) => ⟨c, n⟩) (fun c => (c.col, c.nextRow)) fun _ _ => rfl

/-- The payload of `ConstraintExpr`'s case `k` in `absorb_expr`. -/
def ExprCase : ℕ → Type
  | 0 => ProgramCell
  | 1 => GF256
  | 2 => ℕ × ℕ
  | 3 => ℕ × ℕ
  | 4 => GF256 × ℕ
  | _ + 5 => List ℕ

/-- The format of each payload, a child as its four-byte index into the arena. -/
def exprCase (w : ℕ) (hw : w ≤ 32) : (k : ℕ) → Format (ExprCase k)
  | 0 => cell
  | 1 => field w hw
  | 2 => seq (nat 4) (nat 4)
  | 3 => seq (nat 4) (nat 4)
  | 4 => seq (field w hw) (nat 4)
  | _ + 5 => list (nat 4)

/-- `absorb_expr`. -/
def expr (w : ℕ) (hw : w ≤ 32) : Format (ConstraintExpr GF256) :=
  map (tagged 6 (by norm_num) ExprCase (exprCase w hw))
    (fun
      | ⟨⟨0, _⟩, c⟩ => .cell c
      | ⟨⟨1, _⟩, v⟩ => .const v
      | ⟨⟨2, _⟩, (l, r)⟩ => .add l r
      | ⟨⟨3, _⟩, (l, r)⟩ => .mul l r
      | ⟨⟨4, _⟩, (s, c)⟩ => .scale s c
      | ⟨⟨_ + 5, _⟩, cs⟩ => .sum cs)
    (fun
      | .cell c => ⟨⟨0, by decide⟩, c⟩
      | .const v => ⟨⟨1, by decide⟩, v⟩
      | .add l r => ⟨⟨2, by decide⟩, (l, r)⟩
      | .mul l r => ⟨⟨3, by decide⟩, (l, r)⟩
      | .scale s c => ⟨⟨4, by decide⟩, (s, c)⟩
      | .sum cs => ⟨⟨5, by decide⟩, cs⟩)
    fun p _ => by
      obtain ⟨⟨k, hk⟩, _⟩ := p
      interval_cases k <;> rfl

/-- `absorb_ast`: the arena in allocation order, then the roots, each a four-byte index. -/
def ast (w : ℕ) (hw : w ≤ 32) : Format (ConstraintAst GF256) :=
  map (seq (list (expr w hw)) (list (nat 4))) (fun (a, r) => ⟨a.toArray, r⟩)
    (fun t => (t.arena.toList, t.roots)) fun _ _ => by simp

/-- The payload of `BoundaryTarget`'s case `k` in `absorb_boundaries`. -/
def TargetCase : ℕ → Type
  | 0 => ℕ
  | _ + 1 => GF256

/-- The format of each payload. -/
def targetCase (w : ℕ) (hw : w ≤ 32) : (k : ℕ) → Format (TargetCase k)
  | 0 => nat 8
  | _ + 1 => field w hw

/-- `absorb_boundaries`, one boundary: its column, its row, then its target. -/
def boundary (w : ℕ) (hw : w ≤ 32) : Format BoundaryConstraint :=
  map (seq (nat 8) (seq (nat 8) (tagged 2 (by norm_num) TargetCase (targetCase w hw))))
    (fun
      | (c, r, ⟨⟨0, _⟩, i⟩) => ⟨c, r, .publicInput i⟩
      | (c, r, ⟨⟨_ + 1, _⟩, v⟩) => ⟨c, r, .constant v⟩)
    (fun
      | ⟨c, r, .publicInput i⟩ => (c, r, ⟨⟨0, by decide⟩, i⟩)
      | ⟨c, r, .constant v⟩ => (c, r, ⟨⟨1, by decide⟩, v⟩))
    fun p _ => by
      obtain ⟨c, r, ⟨⟨k, hk⟩, _⟩⟩ := p
      interval_cases k <;> rfl

/-- A `CadenceSegment` as `absorb_fixed_columns` writes it. -/
def segment (w : ℕ) (hw : w ≤ 32) : Format CadenceSegment :=
  map (seq (nat 8) (seq (nat 8) (seq (nat 8) (list (field w hw)))))
    (fun (s, c, o, v) => ⟨s, c, o, v⟩) (fun s => (s.stride, s.count, s.origin, s.values))
    fun _ _ => rfl

/-- The payload of `FixedShape`'s case `k` in `absorb_fixed_columns`. -/
def ShapeCase : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | 2 => List Bool
  | 3 => ℕ × List GF256
  | 4 => List (ℕ × GF256)
  | 5 => List GF256
  | 6 => ℕ × ℕ × ℕ × List GF256
  | _ + 7 => List CadenceSegment

/-- The format of each payload, a row, period, stride, count or origin as `u64`. -/
def shapeCase (w : ℕ) (hw : w ≤ 32) : (k : ℕ) → Format (ShapeCase k)
  | 0 => unit
  | 1 => unit
  | 2 => list bool
  | 3 => seq (nat 8) (list (field w hw))
  | 4 => list (seq (nat 8) (field w hw))
  | 5 => list (field w hw)
  | 6 => seq (nat 8) (seq (nat 8) (seq (nat 8) (list (field w hw))))
  | _ + 7 => list (segment w hw)

/-- `absorb_fixed_columns`, one shape. -/
def shape (w : ℕ) (hw : w ≤ 32) : Format FixedShape :=
  map (tagged 8 (by norm_num) ShapeCase (shapeCase w hw))
    (fun
      | ⟨⟨0, _⟩, ()⟩ => .lastRow
      | ⟨⟨1, _⟩, ()⟩ => .firstRow
      | ⟨⟨2, _⟩, bits⟩ => .custom bits
      | ⟨⟨3, _⟩, (p, v)⟩ => .periodic p v
      | ⟨⟨4, _⟩, e⟩ => .sparse e
      | ⟨⟨5, _⟩, v⟩ => .dense v
      | ⟨⟨6, _⟩, (s, c, o, v)⟩ => .cadence s c o v
      | ⟨⟨_ + 7, _⟩, segs⟩ => .segments segs)
    (fun
      | .lastRow => ⟨⟨0, by decide⟩, ()⟩
      | .firstRow => ⟨⟨1, by decide⟩, ()⟩
      | .custom bits => ⟨⟨2, by decide⟩, bits⟩
      | .periodic p v => ⟨⟨3, by decide⟩, (p, v)⟩
      | .sparse e => ⟨⟨4, by decide⟩, e⟩
      | .dense v => ⟨⟨5, by decide⟩, v⟩
      | .cadence s c o v => ⟨⟨6, by decide⟩, (s, c, o, v)⟩
      | .segments segs => ⟨⟨7, by decide⟩, segs⟩)
    fun p _ => by
      obtain ⟨⟨k, hk⟩, _⟩ := p
      interval_cases k <;> rfl

/-- `absorb_fixed_columns`, one column: its index, then its shape. -/
def fixedColumn (w : ℕ) (hw : w ≤ 32) : Format FixedColumn :=
  map (seq (nat 8) (shape w hw)) (fun (c, s) => ⟨c, s⟩) (fun f => (f.col, f.shape))
    fun _ _ => rfl

/-- The payload of `ExpansionEntry`'s case `k` in `absorb_expander`. -/
def EntryCase : ℕ → Type
  | 0 => ℕ × ColumnType
  | 1 => ℕ × ColumnType
  | 2 => ℕ
  | 3 => ℕ × ℕ × ColumnType
  | _ + 4 => ℕ × ℕ × ColumnType

/-- The format of each payload, a start or a count as `u64`. -/
def entryCase : (k : ℕ) → Format (EntryCase k)
  | 0 => seq (nat 8) columnType
  | 1 => seq (nat 8) columnType
  | 2 => nat 8
  | 3 => seq (nat 8) (seq (nat 8) columnType)
  | _ + 4 => seq (nat 8) (seq (nat 8) columnType)

/-- `absorb_expander`, one entry. -/
def entry : Format Entry :=
  map (tagged 5 (by norm_num) EntryCase entryCase)
    (fun
      | ⟨⟨0, _⟩, (c, s)⟩ => .expandBits c s
      | ⟨⟨1, _⟩, (c, s)⟩ => .passThrough c s
      | ⟨⟨2, _⟩, c⟩ => .controlBits c
      | ⟨⟨3, _⟩, (p, c, s)⟩ => .reusePassThrough p c s
      | ⟨⟨_ + 4, _⟩, (p, c, s)⟩ => .reuseExpandBits p c s)
    (fun
      | .expandBits c s => ⟨⟨0, by decide⟩, (c, s)⟩
      | .passThrough c s => ⟨⟨1, by decide⟩, (c, s)⟩
      | .controlBits c => ⟨⟨2, by decide⟩, c⟩
      | .reusePassThrough p c s => ⟨⟨3, by decide⟩, (p, c, s)⟩
      | .reuseExpandBits p c s => ⟨⟨4, by decide⟩, (p, c, s)⟩)
    fun p _ => by
      obtain ⟨⟨k, hk⟩, _⟩ := p
      interval_cases k <;> rfl

/-- `absorb_chiplet_def`: the name, the layout, the constraints, the boundaries, the buses, the
fixed columns, then the expander. -/
def table (w : ℕ) (hw : w ≤ 32) : Format Def :=
  map (seq bytes (seq (list columnType) (seq (ast w hw) (seq (list (boundary w hw))
      (seq (list (seq bytes spec)) (seq (list (fixedColumn w hw)) (option (list entry))))))))
    (fun (n, l, a, b, s, f, e) => ⟨n, l, a, b, s, f, e⟩)
    (fun d => (d.name, d.layout, d.ast, d.boundaries, d.buses, d.fixed, d.expander))
    fun _ _ => rfl

/-- `absorb_program`'s main table before the chiplets: its name, layout, constraints, boundaries
and buses. -/
def mainHead (w : ℕ) (hw : w ≤ 32) :=
  seq bytes (seq (list columnType) (seq (ast w hw) (seq (list (boundary w hw))
    (list (seq bytes spec)))))

/-- `absorb_program`'s main table after the chiplets: its expander and
fixed columns, its column count, then the program's public input count. -/
def mainTail (w : ℕ) (hw : w ≤ 32) :=
  seq (option (list entry)) (seq (list (fixedColumn w hw)) (seq (nat 8) (nat 8)))

/-- `absorb_inline_chiplets`: the inline chiplets, then each kernel hint's chiplet, root offset
and column offset. -/
def inline (w : ℕ) (hw : w ≤ 32) :=
  seq (list (table w hw)) (list (seq (nat 8) (seq (nat 8) (nat 8))))

/-- `absorb_program`: the version tag, the main table's head, the chiplets, the main table's tail,
then the inline chiplets. -/
def stream (w : ℕ) (hw : w ≤ 32) : Format Stream :=
  map (seq (exact versionTag) (seq (mainHead w hw) (seq (list (table w hw))
      (seq (mainTail w hw) (inline w hw)))))
    (fun ((), (n, l, a, b, s), cs, (e, f, nc, np), (ic, ik)) =>
      ⟨⟨n, l, a, b, s, f, e⟩, cs, nc, np, ic, ik⟩)
    (fun s => ((), (s.main.name, s.main.layout, s.main.ast, s.main.boundaries, s.main.buses),
      s.chiplets, (s.main.expander, s.main.fixed, s.numColumns, s.numPublicInputs),
      (s.inlineChiplets, s.inlineKernels)))
    fun _ _ => rfl

end Format

/-- The stream a program id hashes, read to its last byte. Anything left over is a refusal, as is
width zero, where each field would read no byte and a list of them would cost no input. -/
def decode (w : ℕ) (hw : w ≤ 32) (bs : List (Fin 256)) : Option Stream :=
  if w = 0 then none else
  match (Format.stream w hw).decode bs with
  | some (s, []) => some s
  | _ => none

/-- Every stream the writer can produce decodes to itself. -/
theorem decode_encode (w : ℕ) (hw₀ : 0 < w) (hw : w ≤ 32) (s : Stream)
    (h : (Format.stream w hw).ok s) : decode w hw ((Format.stream w hw).encode s) = some s := by
  have := (Format.stream w hw).decode_encode s [] h
  rw [List.append_nil] at this
  simp [decode, this, hw₀.ne']

/-- Every input the decoder accepts is the encoding of what it decodes: the encoding is
canonical, and the decoder reads nothing the writer did not write. -/
theorem encode_decode (w : ℕ) (hw : w ≤ 32) (bs : List (Fin 256)) (s : Stream)
    (h : decode w hw bs = some s) :
    (Format.stream w hw).ok s ∧ bs = (Format.stream w hw).encode s := by
  unfold decode at h
  by_cases hw₀ : w = 0
  · simp [hw₀] at h
  simp only [hw₀, ↓reduceIte] at h
  split at h
  · rename_i s' hs
    cases h
    obtain ⟨hok, hbs⟩ := (Format.stream w hw).encode_decode _ _ _ hs
    exact ⟨hok, by simpa using hbs⟩
  · simp at h

/-- `VirtualExpander`'s builders, in order: a fresh entry starts at the next physical column and
claims `count` of them (`VirtualExpander::expand_bits`, `VirtualExpander::pass_through`,
`VirtualExpander::control_bits`), a reuse entry starts at the column it names and claims none
(`VirtualExpander::reuse_pass_through`, `VirtualExpander::reuse_expand_bits`). -/
def compile : ℕ → List Entry → List ExpansionEntry
  | _, [] => []
  | p, .expandBits c s :: es => ⟨p, .expandBits c s, false⟩ :: compile (p + c) es
  | p, .passThrough c s :: es => ⟨p, .passThrough c s, false⟩ :: compile (p + c) es
  | p, .controlBits c :: es => ⟨p, .controlBits c, false⟩ :: compile (p + c) es
  | p, .reusePassThrough q c s :: es => ⟨q, .passThrough c s, true⟩ :: compile p es
  | p, .reuseExpandBits q c s :: es => ⟨q, .expandBits c s, true⟩ :: compile p es

/-- The virtual columns an entry makes: a `Bit` per bit of each expanded column, a column of its
storage per passed column, a `Bit` per control bit. -/
def virtualColumns : EntryKind → List ColumnType
  | .expandBits c s => List.replicate (c * s.width) .bit
  | .passThrough c s => List.replicate c s
  | .controlBits c => List.replicate c .bit

/-- A bus id's text, which Rust holds as UTF-8. -/
def utf8 (bs : List (Fin 256)) : Option String :=
  String.fromUTF8? ⟨(bs.map fun b => b.val.toUInt8).toArray⟩

/-- The table the verifier reads from a written one: its expander placed, its virtual layout the
expander's or else its physical layout, its bus ids as text, and the name, the labels and the
clock waiver left to the id. -/
def Def.table (d : Def) : Option Table := do
  let buses ← d.buses.mapM fun (id, s) =>
    (utf8 id).map fun t => (t, (⟨s.kind, s.sources.map Prod.fst, s.selector, s.recvSelector⟩ :
      BusSpec))
  let entries := d.expander.map (compile 0)
  pure {
    layout := d.layout
    virtualLayout := match entries with
      | some es => es.flatMap fun e => virtualColumns e.kind
      | none => d.layout
    expander := entries.map fun es => ⟨es⟩
    ast := d.ast
    boundaries := d.boundaries
    fixed := d.fixed
    buses := buses }

/-- The program the verifier reads: the main table, the chiplets in order and the public input
count, refused where the main table's written column count is not its virtual layout's length.
The inline chiplets and their kernel hints enter the id alone. -/
def Stream.program (s : Stream) : Option Program := do
  let main ← s.main.table
  let chiplets ← s.chiplets.mapM Def.table
  if s.numColumns = main.virtualLayout.length then pure ⟨main, chiplets, s.numPublicInputs⟩
  else none

end Hekate.Preimage
