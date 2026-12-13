-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Air.Columns

/-!
# The expander

A table's constraints read virtual columns, while the commitment binds physical ones, and hekate's
`VirtualExpander` relates the two. The verifier's ring switch reads each virtual claim as a tower
bit or as the whole of a physical cell (`expander::unit_ops`, `expander::ring_target`,
`expander::claim_weights`), as preflight reads a row (`VirtualExpander::parse_row`). The relation
defines the virtual trace from the physical one in the same way (`Expander.virtualTrace`).

Each entry starts at a physical column. `ExpandBits` reads each of its cells as the tower
bits of its storage type, bit 0 first (`hekate_program::expander::parse_tower_bit`), and only
B8 to B64 expand (`hekate_program::expander::expand_bit_width`). `PassThrough` reads each
cell whole, and `ControlBits` reads the low bit of each `Bit` cell. A reuse entry reads
columns that a fresh entry declared, inside that entry (`VirtualExpander::find_phy_source`),
and `VirtualExpander::append` places a mount's entries after a table's. A physical column
outside every fresh entry enters no fold of the commitment, and nothing would bind its cells.
The verifier therefore refuses an expander that leaves one, and an entry whose storage
differs from the physical layout over its columns (`hekate_program::expander::unit_ops`,
which `RingSwitchPlan::new` runs through `RingSwitchPlan::build` on every table the verifier
prepares). `Expander.WellFormed` states these refusals.

Under them every column the expander reads lies in the physical layout
(`source_lt`), and a bit it reads is 0 or 1 (`read_bit`). Which bits of a cell the
type leaves free is the columns rule's business: a byte column read as a five-bit
word leaves its top three bits to the constraints, the control in `HekateTests.Air`.
-/

@[expose] public section

namespace Hekate

/-- The kinds of hekate's `hekate_program::expander::ExpansionEntry`, as `CompiledEntry` holds them
(`hekate_program::expander::EntryKind`). -/
inductive EntryKind where
  | expandBits (count : ℕ) (storage : ColumnType)
  | passThrough (count : ℕ) (storage : ColumnType)
  | controlBits (count : ℕ)
deriving DecidableEq, Repr

namespace EntryKind

/-- The physical columns the entry reads. -/
def count : EntryKind → ℕ
  | expandBits c _ | passThrough c _ | controlBits c => c

/-- The type of every physical column the entry reads. -/
def storage : EntryKind → ColumnType
  | expandBits _ s | passThrough _ s => s
  | controlBits _ => ColumnType.bit

/-- `expand_bit_width`: only B8, B16, B32 and B64 expand into bits. -/
def Expandable : EntryKind → Prop
  | expandBits _ s => s ∈ [ColumnType.b8, .b16, .b32, .b64]
  | passThrough _ _ | controlBits _ => True

instance instDecidableExpandable : (k : EntryKind) → Decidable k.Expandable
  | expandBits _ s => inferInstanceAs (Decidable (s ∈ [ColumnType.b8, .b16, .b32, .b64]))
  | passThrough _ _ => isTrue trivial
  | controlBits _ => isTrue trivial

end EntryKind

/-- hekate's `hekate_program::expander::CompiledEntry`: the physical column the entry starts at, its
kind, and whether it reuses columns a fresh entry declared. -/
structure ExpansionEntry where
  phyStart : ℕ
  kind : EntryKind
  reuse : Bool
deriving DecidableEq, Repr

/-- What a virtual column reads: a physical column whole, or one tower bit of it. -/
inductive Source where
  | whole (col : ℕ)
  | bit (col : ℕ) (k : ℕ)
deriving DecidableEq, Repr

namespace Source

/-- The physical column the source reads. -/
def col : Source → ℕ
  | whole c | bit c _ => c

/-- `parse_row`'s reading of one virtual cell on row `r` of the physical trace `P col row`. -/
def read (P : ℕ → ℕ → GF256) (r : ℕ) : Source → GF256
  | whole c => P c r
  | bit c k => if (Coords.toNat (P c r)).testBit k then 1 else 0

theorem read_bit (P : ℕ → ℕ → GF256) (r c k : ℕ) :
    (bit c k).read P r = 0 ∨ (bit c k).read P r = 1 := by
  by_cases h : (Coords.toNat (P c r)).testBit k
  · exact Or.inr (by simp [read, h])
  · exact Or.inl (by simp [read, h])

end Source

namespace ExpansionEntry

/-- The virtual columns the entry makes, in `parse_row`'s order. -/
def sources (e : ExpansionEntry) : List Source :=
  match e.kind with
  | .expandBits count storage =>
    (List.range count).flatMap fun i =>
      (List.range storage.width).map fun k => .bit (e.phyStart + i) k
  | .passThrough count _ => (List.range count).map fun i => .whole (e.phyStart + i)
  | .controlBits count => (List.range count).map fun i => .bit (e.phyStart + i) 0

theorem col_lt_of_mem_sources {e : ExpansionEntry} {s : Source} (h : s ∈ e.sources) :
    s.col < e.phyStart + e.kind.count := by
  obtain ⟨start, kind, reuse⟩ := e
  cases kind with
  | expandBits count storage =>
    simp only [sources, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨i, hi, k, -, rfl⟩ := h
    simp only [Source.col, EntryKind.count]
    omega
  | passThrough count storage =>
    simp only [sources, List.mem_map, List.mem_range] at h
    obtain ⟨i, hi, rfl⟩ := h
    simp only [Source.col, EntryKind.count]
    omega
  | controlBits count =>
    simp only [sources, List.mem_map, List.mem_range] at h
    obtain ⟨i, hi, rfl⟩ := h
    simp only [Source.col, EntryKind.count]
    omega

end ExpansionEntry

/-- hekate's `hekate_program::expander::VirtualExpander`: its entries, in order. -/
structure Expander where
  entries : List ExpansionEntry
deriving DecidableEq, Repr

namespace Expander

/-- Every virtual column, in order. -/
def sources (x : Expander) : List Source := x.entries.flatMap ExpansionEntry.sources

/-- The virtual trace: virtual column `v` on row `r` reads its source in the physical trace. -/
def virtualTrace (x : Expander) (P : ℕ → ℕ → GF256) (v r : ℕ) : GF256 :=
  match x.sources[v]? with
  | some s => s.read P r
  | none => 0

/-- The fresh entries tile the columns from `start` on, each starting where the one before ends,
and end at `stop`. -/
def Tiles : List ExpansionEntry → ℕ → ℕ → Prop
  | [], start, stop => start = stop
  | e :: rest, start, stop =>
    if e.reuse then Tiles rest start stop
    else e.phyStart = start ∧ Tiles rest (start + e.kind.count) stop

instance decTiles : (es : List ExpansionEntry) → (start stop : ℕ) → Decidable (Tiles es start stop)
  | [], start, stop => inferInstanceAs (Decidable (start = stop))
  | e :: rest, start, stop =>
    if h : e.reuse = true then
      have := decTiles rest start stop
      decidable_of_iff (Tiles rest start stop) (by simp [Tiles, h])
    else
      have := decTiles rest (start + e.kind.count) stop
      decidable_of_iff (e.phyStart = start ∧ Tiles rest (start + e.kind.count) stop)
        (by simp [Tiles, h])

/-- The verifier's refusals for an expander over the physical `layout`: only B8 to B64 expand,
every entry reads columns of its storage type inside the layout, and the fresh entries tile it. -/
def WellFormed (x : Expander) (layout : List ColumnType) : Prop :=
  (∀ e ∈ x.entries, e.kind.Expandable) ∧
    (∀ e ∈ x.entries, e.phyStart + e.kind.count ≤ layout.length ∧
      ∀ i, i < e.kind.count → layout[e.phyStart + i]? = some e.kind.storage) ∧
    Tiles x.entries 0 layout.length

instance (x : Expander) (layout : List ColumnType) : Decidable (x.WellFormed layout) :=
  inferInstanceAs (Decidable ((∀ e ∈ x.entries, e.kind.Expandable) ∧
    (∀ e ∈ x.entries, e.phyStart + e.kind.count ≤ layout.length ∧
      ∀ i, i < e.kind.count → layout[e.phyStart + i]? = some e.kind.storage) ∧
    Tiles x.entries 0 layout.length))

theorem source_lt {x : Expander} {layout : List ColumnType} (h : x.WellFormed layout)
    {s : Source} (hs : s ∈ x.sources) : s.col < layout.length := by
  unfold sources at hs
  rw [List.mem_flatMap] at hs
  obtain ⟨e, he, hse⟩ := hs
  exact lt_of_lt_of_le (ExpansionEntry.col_lt_of_mem_sources hse) (h.2.1 e he).1

end Expander

end Hekate
