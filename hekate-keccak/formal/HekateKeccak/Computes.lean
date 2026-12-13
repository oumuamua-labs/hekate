-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import HekateKeccak.Chiplet
public import HekateKeccak.Permutation

/-!
# The chiplet computes Keccak-f[1600]

A program that sends lanes to the chiplet relies on getting Keccak-f[1600] of them back, and the
chiplet's table must force it on every trace the verifier accepts. `table_permutes` proves it: on
every trace the table holds on, at a height that keeps its blocks, each block's lanes on its last
row are Keccak-f[1600] of its lanes on its first row. The lanes are the cells the bus key reads.

The argument runs one round at a time. On a block's round row the cadences set the round
selector and the round's bit, and every root vanishes there; the root of state bit `(x, y, z)`
then makes the next row's bit the sum of χ's output and ι's constant, every cell a bit of the
lanes the expander reads it from. Field sums and products of 0 and 1 are exclusive or and
conjunction, which turns that equation into `Permutation.round_bit`, and the 24 round rows of a
block compose the 24 rounds.

The arena's values come from `ConstraintAst.values`, which evaluates each node over the values of
the nodes before it; `ConstraintAst.values_getElem?` reads a node's value off its expression
wherever its children precede it, the order the verifier demands of every arena.
-/

@[expose] public section

namespace HekateKeccak

open Hekate

/-- The field's 0 or 1 for a Boolean. -/
def ofBool (b : Bool) : GF256 := if b then 1 else 0

theorem ofBool_add (a b : Bool) : ofBool a + ofBool b = ofBool (a ^^ b) := by
  cases a <;> cases b <;> simp [ofBool, CharTwo.add_self_eq_zero]

theorem ofBool_mul (a b : Bool) : ofBool a * ofBool b = ofBool (a && b) := by
  cases a <;> cases b <;> simp [ofBool]

theorem ofBool_eq_zero {a : Bool} : ofBool a = 0 ↔ a = false := by
  cases a <;> simp [ofBool]

theorem sum_indicator {l : List ℕ} (hl : l.Nodup) (j : ℕ) :
    (l.map fun j' => ofBool (j == j')).sum = ofBool (decide (j ∈ l)) := by
  induction l with
  | nil => simp [ofBool]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, ih hl.2, ofBool_add]
    by_cases h : j = a
    · subst h
      simp [hl.1]
    · rw [show (j == a) = false from beq_eq_false_iff_ne.mpr h, Bool.false_xor]
      simp [h]

section Arena

/-- Unfolds the arena's offsets and the column indices, then closes a goal of linear
arithmetic. -/
local macro "arena_omega" : tactic =>
  `(tactic| ((try simp only [Arena.selector, Arena.bits, Arena.nexts, Arena.rounds, Arena.parities,
    Arena.thetas, Arena.products, Arena.bodies, Arena.roots, Arena.size, Arena.chiIn, getBitCol,
    getRoundCol] at *); omega))

theorem node_precedes (i : ℕ) : (Arena.node i).Precedes i := by
  have hlen : iotaConstants.length = 24 := rfl
  unfold Arena.node
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  · trivial
  · trivial
  · trivial
  · trivial
  · simp only [ConstraintExpr.Precedes, List.mem_map, List.mem_range, forall_exists_index,
      and_imp]
    rintro _ y hy rfl
    arena_omega
  · simp only [ConstraintExpr.Precedes, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_⟩ <;> arena_omega
  · simp only [ConstraintExpr.Precedes]
    constructor <;> arena_omega
  · simp only [ConstraintExpr.Precedes, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro c ((hc | hc | hc | hc) | hc)
    · arena_omega
    · arena_omega
    · arena_omega
    · arena_omega
    · unfold Arena.flips at hc
      split_ifs at hc
      · simp only [List.mem_map, List.mem_filter, List.mem_range, hlen] at hc
        obtain ⟨j, ⟨hj, -⟩, rfl⟩ := hc
        arena_omega
      · simp at hc
  · simp only [ConstraintExpr.Precedes]
    constructor <;> arena_omega

theorem node_bits {c : ℕ} (hc : c < 1600) : Arena.node (Arena.bits + c) = .cell ⟨c, false⟩ := by
  have h₁ : ¬Arena.bits + c < Arena.bits := by omega
  have h₂ : Arena.bits + c < Arena.nexts := by arena_omega
  simp only [Arena.node, h₁, h₂, ↓reduceIte, Nat.add_sub_cancel_left]

theorem node_nexts {c : ℕ} (hc : c < 1600) : Arena.node (Arena.nexts + c) = .cell ⟨c, true⟩ := by
  have h₁ : ¬Arena.nexts + c < Arena.bits := by arena_omega
  have h₂ : ¬Arena.nexts + c < Arena.nexts := by omega
  have h₃ : Arena.nexts + c < Arena.rounds := by arena_omega
  simp only [Arena.node, h₁, h₂, h₃, ↓reduceIte, Nat.add_sub_cancel_left]

theorem node_rounds {j : ℕ} (hj : j < 24) :
    Arena.node (Arena.rounds + j) = .cell ⟨getRoundCol j, false⟩ := by
  have h₁ : ¬Arena.rounds + j < Arena.bits := by arena_omega
  have h₂ : ¬Arena.rounds + j < Arena.nexts := by arena_omega
  have h₃ : ¬Arena.rounds + j < Arena.rounds := by omega
  have h₄ : Arena.rounds + j < Arena.parities := by arena_omega
  simp only [Arena.node, h₁, h₂, h₃, h₄, ↓reduceIte, Nat.add_sub_cancel_left]

theorem node_parities {x z : ℕ} (hx : x < 5) (hz : z < 64) :
    Arena.node (Arena.parities + x * 64 + z) =
      .sum ((List.range 5).map fun y => Arena.bits + getBitCol x y z) := by
  have h₁ : ¬Arena.parities + x * 64 + z < Arena.bits := by arena_omega
  have h₂ : ¬Arena.parities + x * 64 + z < Arena.nexts := by arena_omega
  have h₃ : ¬Arena.parities + x * 64 + z < Arena.rounds := by arena_omega
  have h₄ : ¬Arena.parities + x * 64 + z < Arena.parities := by omega
  have h₅ : Arena.parities + x * 64 + z < Arena.thetas := by arena_omega
  have hd : (Arena.parities + x * 64 + z - Arena.parities) / 64 = x := by omega
  have hm : (Arena.parities + x * 64 + z - Arena.parities) % 64 = z := by omega
  simp only [Arena.node, h₁, h₂, h₃, h₄, h₅, ↓reduceIte, hd, hm]

theorem node_thetas {c : ℕ} (hc : c < 1600) :
    Arena.node (Arena.thetas + c) =
      .sum [Arena.bits + c, Arena.parities + (c / 64 % 5 + 4) % 5 * 64 + c % 64,
        Arena.parities + (c / 64 % 5 + 1) % 5 * 64 + (c % 64 + 63) % 64] := by
  have h₁ : ¬Arena.thetas + c < Arena.bits := by arena_omega
  have h₂ : ¬Arena.thetas + c < Arena.nexts := by arena_omega
  have h₃ : ¬Arena.thetas + c < Arena.rounds := by arena_omega
  have h₄ : ¬Arena.thetas + c < Arena.parities := by arena_omega
  have h₅ : ¬Arena.thetas + c < Arena.thetas := by omega
  have h₆ : Arena.thetas + c < Arena.products := by arena_omega
  simp only [Arena.node, h₁, h₂, h₃, h₄, h₅, h₆, ↓reduceIte, Nat.add_sub_cancel_left]

theorem node_products {c : ℕ} (hc : c < 1600) :
    Arena.node (Arena.products + c) =
      .mul (Arena.chiIn ((c / 64 % 5 + 1) % 5) (c / 64 / 5) (c % 64))
        (Arena.chiIn ((c / 64 % 5 + 2) % 5) (c / 64 / 5) (c % 64)) := by
  have h₁ : ¬Arena.products + c < Arena.bits := by arena_omega
  have h₂ : ¬Arena.products + c < Arena.nexts := by arena_omega
  have h₃ : ¬Arena.products + c < Arena.rounds := by arena_omega
  have h₄ : ¬Arena.products + c < Arena.parities := by arena_omega
  have h₅ : ¬Arena.products + c < Arena.thetas := by arena_omega
  have h₆ : ¬Arena.products + c < Arena.products := by omega
  have h₇ : Arena.products + c < Arena.bodies := by arena_omega
  simp only [Arena.node, h₁, h₂, h₃, h₄, h₅, h₆, h₇, ↓reduceIte, Nat.add_sub_cancel_left]

theorem node_bodies {c : ℕ} (hc : c < 1600) :
    Arena.node (Arena.bodies + c) =
      .sum ([Arena.nexts + c, Arena.chiIn (c / 64 % 5) (c / 64 / 5) (c % 64),
        Arena.chiIn ((c / 64 % 5 + 2) % 5) (c / 64 / 5) (c % 64), Arena.products + c] ++
        Arena.flips (c / 64 % 5) (c / 64 / 5) (c % 64)) := by
  have h₁ : ¬Arena.bodies + c < Arena.bits := by arena_omega
  have h₂ : ¬Arena.bodies + c < Arena.nexts := by arena_omega
  have h₃ : ¬Arena.bodies + c < Arena.rounds := by arena_omega
  have h₄ : ¬Arena.bodies + c < Arena.parities := by arena_omega
  have h₅ : ¬Arena.bodies + c < Arena.thetas := by arena_omega
  have h₆ : ¬Arena.bodies + c < Arena.products := by arena_omega
  have h₇ : ¬Arena.bodies + c < Arena.bodies := by omega
  have h₈ : Arena.bodies + c < Arena.roots := by arena_omega
  simp only [Arena.node, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, ↓reduceIte, Nat.add_sub_cancel_left]

theorem node_roots (c : ℕ) :
    Arena.node (Arena.roots + c) = .mul Arena.selector (Arena.bodies + c) := by
  have h₁ : ¬Arena.roots + c < Arena.bits := by arena_omega
  have h₂ : ¬Arena.roots + c < Arena.nexts := by arena_omega
  have h₃ : ¬Arena.roots + c < Arena.rounds := by arena_omega
  have h₄ : ¬Arena.roots + c < Arena.parities := by arena_omega
  have h₅ : ¬Arena.roots + c < Arena.thetas := by arena_omega
  have h₆ : ¬Arena.roots + c < Arena.products := by arena_omega
  have h₇ : ¬Arena.roots + c < Arena.bodies := by arena_omega
  have h₈ : ¬Arena.roots + c < Arena.roots := by omega
  simp only [Arena.node, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, ↓reduceIte, Nat.add_sub_cancel_left]

theorem constraintAst_roots :
    constraintAst.roots = (List.range 1600).map (Arena.roots + ·) := by
  simp only [constraintAst]

theorem table_ast (blocks : ℕ) : (table blocks).ast = constraintAst := rfl

-- The arena is closed: a definitional check that unfolds it evaluates all 9945 nodes.
attribute [local irreducible] constraintAst

/-- Node `i`'s value on the row `read` reads the cells of. -/
noncomputable def val (read : ProgramCell → GF256) (i : ℕ) : GF256 :=
  (constraintAst.values read)[i]?.getD 0

variable (read : ProgramCell → GF256)

theorem val_node {i : ℕ} (hi : i < Arena.size) :
    val read i = (Arena.node i).eval read (constraintAst.values read) := by
  have hl : i < ((List.range Arena.size).map Arena.node).length := by simpa using hi
  have h := ConstraintAst.values_getElem? read ((List.range Arena.size).map Arena.node)
    ((List.range 1600).map (Arena.roots + ·)) hl (by simpa using node_precedes i)
  simp only [List.getElem_map, List.getElem_range] at h
  simp only [val, constraintAst, h, Option.getD_some]

theorem eval_cell (c : ProgramCell) :
    (ConstraintExpr.cell c : ConstraintExpr GF256).eval read (constraintAst.values read) =
      read c := by
  simp only [ConstraintExpr.eval]

theorem eval_mul (a b : ℕ) :
    (ConstraintExpr.mul a b : ConstraintExpr GF256).eval read (constraintAst.values read) =
      val read a * val read b := by
  simp only [ConstraintExpr.eval, val]

theorem eval_sum (cs : List ℕ) :
    (ConstraintExpr.sum cs : ConstraintExpr GF256).eval read (constraintAst.values read) =
      (cs.map (val read)).sum := by
  simp only [ConstraintExpr.eval]
  exact congrArg List.sum (List.map_congr_left fun _ _ => rfl)

theorem val_bits {c : ℕ} (hc : c < 1600) : val read (Arena.bits + c) = read ⟨c, false⟩ := by
  rw [val_node read (by arena_omega), node_bits hc, eval_cell]

theorem val_nexts {c : ℕ} (hc : c < 1600) : val read (Arena.nexts + c) = read ⟨c, true⟩ := by
  rw [val_node read (by arena_omega), node_nexts hc, eval_cell]

theorem val_rounds {j : ℕ} (hj : j < 24) :
    val read (Arena.rounds + j) = read ⟨getRoundCol j, false⟩ := by
  rw [val_node read (by arena_omega), node_rounds hj, eval_cell]

theorem val_parities {x z : ℕ} (hx : x < 5) (hz : z < 64) :
    val read (Arena.parities + x * 64 + z) =
      ((List.range 5).map fun y => read ⟨getBitCol x y z, false⟩).sum := by
  have hb (y : ℕ) (hy : y < 5) : getBitCol x y z < 1600 := by unfold getBitCol; omega
  rw [val_node read (by arena_omega), node_parities hx hz, eval_sum,
    show List.range 5 = [0, 1, 2, 3, 4] from rfl]
  simp only [List.map_cons, List.map_nil, val_bits read (hb 0 (by omega)),
    val_bits read (hb 1 (by omega)), val_bits read (hb 2 (by omega)),
    val_bits read (hb 3 (by omega)), val_bits read (hb 4 (by omega))]

theorem val_thetas {c : ℕ} (hc : c < 1600) :
    val read (Arena.thetas + c) =
      read ⟨c, false⟩ + (val read (Arena.parities + (c / 64 % 5 + 4) % 5 * 64 + c % 64) +
        (val read (Arena.parities + (c / 64 % 5 + 1) % 5 * 64 + (c % 64 + 63) % 64) + 0)) := by
  rw [val_node read (by arena_omega), node_thetas hc, eval_sum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_bits read hc]

theorem val_products {c : ℕ} (hc : c < 1600) :
    val read (Arena.products + c) =
      val read (Arena.chiIn ((c / 64 % 5 + 1) % 5) (c / 64 / 5) (c % 64)) *
        val read (Arena.chiIn ((c / 64 % 5 + 2) % 5) (c / 64 / 5) (c % 64)) := by
  rw [val_node read (by arena_omega), node_products hc, eval_mul]

theorem val_bodies {c : ℕ} (hc : c < 1600) :
    val read (Arena.bodies + c) =
      (val read (Arena.nexts + c) + (val read (Arena.chiIn (c / 64 % 5) (c / 64 / 5) (c % 64)) +
        (val read (Arena.chiIn ((c / 64 % 5 + 2) % 5) (c / 64 / 5) (c % 64)) +
          (val read (Arena.products + c) + 0)))) +
        ((Arena.flips (c / 64 % 5) (c / 64 / 5) (c % 64)).map (val read)).sum := by
  rw [val_node read (by arena_omega), node_bodies hc, eval_sum, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

theorem val_roots {c : ℕ} (hc : c < 1600) :
    val read (Arena.roots + c) = val read Arena.selector * val read (Arena.bodies + c) := by
  rw [val_node read (by arena_omega), node_roots c, eval_mul]

theorem val_selector : val read Arena.selector = read ⟨sRound, false⟩ := by
  rw [val_node read (by arena_omega)]
  simp only [Arena.node, Arena.selector, Arena.bits, Nat.zero_lt_one, ↓reduceIte,
    ConstraintExpr.eval]

/-- The parity node of column `x` at depth `z`, on a row whose state bits are those of the lanes
`A`. -/
theorem val_parity (A : List (BitVec 64))
    (hbits : ∀ x < 5, ∀ y < 5, ∀ z < 64,
      read ⟨getBitCol x y z, false⟩ = ofBool (Permutation.bit A x y z))
    {x z : ℕ} (hx : x < 5) (hz : z < 64) :
    val read (Arena.parities + x * 64 + z) = ofBool (Permutation.parity A x z) := by
  rw [val_parities read hx hz, show List.range 5 = [0, 1, 2, 3, 4] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    hbits x hx _ (by omega : 0 < 5) z hz, hbits x hx _ (by omega : 1 < 5) z hz,
    hbits x hx _ (by omega : 2 < 5) z hz, hbits x hx _ (by omega : 3 < 5) z hz,
    hbits x hx _ (by omega : 4 < 5) z hz, add_zero, ofBool_add, Permutation.parity,
    Bool.xor_assoc]

/-- θ's node at state bit `(x, y, z)`. -/
theorem val_theta (A : List (BitVec 64))
    (hbits : ∀ x < 5, ∀ y < 5, ∀ z < 64,
      read ⟨getBitCol x y z, false⟩ = ofBool (Permutation.bit A x y z))
    {x y z : ℕ} (hx : x < 5) (hy : y < 5) (hz : z < 64) :
    val read (Arena.thetas + getBitCol x y z) = ofBool (Permutation.thetaBit A x y z) := by
  have hc : getBitCol x y z < 1600 := by unfold getBitCol; omega
  have hd : getBitCol x y z / 64 % 5 = x := by unfold getBitCol; omega
  have hm : getBitCol x y z % 64 = z := by unfold getBitCol; omega
  rw [val_thetas read hc, hd, hm, hbits x hx y hy z hz,
    val_parity read A hbits (Nat.mod_lt _ (by omega)) hz,
    val_parity read A hbits (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
    add_zero, ofBool_add, ofBool_add, Permutation.parity_congr A z (Nat.mod_mod _ _),
    Permutation.parity_congr A ((z + 63) % 64) (Nat.mod_mod (x + 1) 5)]
  simp only [Permutation.thetaBit, Bool.xor_assoc]

theorem rhoOffsets_eq :
    ∀ x < 5, ∀ y < 5, rhoOffsets x y = Permutation.offsets.getD (x + 5 * y) 0 := by
  decide +kernel

/-- χ's input node at `(x, y, z)`. -/
theorem val_chiIn (A : List (BitVec 64))
    (hbits : ∀ x < 5, ∀ y < 5, ∀ z < 64,
      read ⟨getBitCol x y z, false⟩ = ofBool (Permutation.bit A x y z))
    {x y z : ℕ} (hx : x < 5) :
    val read (Arena.chiIn x y z) = ofBool (Permutation.chiIn A x y z) := by
  unfold Arena.chiIn Permutation.chiIn
  rw [val_theta read A hbits (Nat.mod_lt _ (by omega)) hx (Nat.mod_lt _ (by omega)),
    rhoOffsets_eq _ (Nat.mod_lt _ (by omega)) _ hx, Nat.mod_eq_of_lt hx]

theorem rc_bit : ∀ j < 24, Permutation.roundConstants.getD j 0 =
    BitVec.ofNat 64 (iotaConstants[j]?.getD 0) := by
  decide +kernel

/-- The flips node's sum at round row `j`, where round bit `j'` holds whether `j'` is `j`. -/
theorem val_flips {j : ℕ} (hj : j < 24)
    (hround : ∀ j' < 24, read ⟨getRoundCol j', false⟩ = ofBool (j == j')) (x y : ℕ) {z : ℕ}
    (hz : z < 64) :
    ((Arena.flips x y z).map (val read)).sum =
      ofBool (decide (x = 0 ∧ y = 0) && (Permutation.roundConstants.getD j 0).getLsbD z) := by
  have hlen : iotaConstants.length = 24 := rfl
  unfold Arena.flips
  split_ifs with hxy
  · rw [List.map_map, Function.comp_def, hlen]
    have hm : ∀ j' ∈ (List.range 24).filter (fun r => (iotaConstants[r]?.getD 0).testBit z),
        val read (Arena.rounds + j') = ofBool (j == j') := by
      intro j' hj'
      simp only [List.mem_filter, List.mem_range] at hj'
      rw [val_rounds read hj'.1, hround j' hj'.1]
    rw [List.map_congr_left hm, sum_indicator (List.nodup_range.filter _), rc_bit j hj,
      BitVec.getLsbD_ofNat]
    simp [hxy, hj, hz]
  · simp [hxy, ofBool]

end Arena

section Rows

variable {blocks n : ℕ} {P : ℕ → ℕ → GF256} {pub : List GF256}

/-- The virtual column `v` reads, as the expander's entries make it. -/
def source (v : ℕ) : Source :=
  if v < 1600 then .bit (v / 64) (v % 64)
  else if v < 1632 then .bit 25 (v - 1600)
  else if v < 1657 then .whole (v - 1632)
  else .bit (v - 1657 + 26) 0

theorem sources_eq : expander.sources = (List.range 1659).map source := by
  decide +kernel

theorem virtualTrace_eq {v : ℕ} (r : ℕ) (hv : v < 1659) :
    (table blocks).virtualTrace P v r = (source v).read P r := by
  simp [table, Table.virtualTrace, Expander.virtualTrace, sources_eq, hv]

theorem virtual_bit (r : ℕ) {x y z : ℕ} (hx : x < 5) (hy : y < 5) (hz : z < 64) :
    (table blocks).virtualTrace P (getBitCol x y z) r =
      ofBool ((Coords.toNat (P (x + 5 * y) r)).testBit z) := by
  have h₁ : getBitCol x y z < 1600 := by unfold getBitCol; omega
  have h₂ : getBitCol x y z / 64 = x + 5 * y := by unfold getBitCol; omega
  have h₃ : getBitCol x y z % 64 = z := by unfold getBitCol; omega
  rw [virtualTrace_eq r (by omega)]
  simp only [source, h₁, ↓reduceIte, h₂, h₃, Source.read, ofBool]

theorem virtual_lane (r : ℕ) {x y : ℕ} (hx : x < 5) (hy : y < 5) :
    (table blocks).virtualTrace P (getLaneCol x y) r = P (x + 5 * y) r := by
  have h₁ : ¬getLaneCol x y < 1600 := by unfold getLaneCol; omega
  have h₂ : ¬getLaneCol x y < 1632 := by unfold getLaneCol; omega
  have h₃ : getLaneCol x y < 1657 := by unfold getLaneCol; omega
  have h₄ : getLaneCol x y - 1632 = x + 5 * y := by unfold getLaneCol; omega
  rw [virtualTrace_eq r (by omega)]
  simp only [source, h₁, h₂, h₃, ↓reduceIte, h₄, Source.read]

/-- The 25 lanes the bus key reads on row `r` of the virtual trace `V`, as 64-bit words, lane
`x + 5·y` holding A[x, y]. -/
def lanes (V : ℕ → ℕ → GF256) (r : ℕ) : List (BitVec 64) :=
  (List.range 25).map fun i => BitVec.ofNat 64 (Coords.toNat (V (getLaneCol (i % 5) (i / 5)) r))

theorem lanes_bit (r : ℕ) {x y z : ℕ} (hx : x < 5) (hy : y < 5) (hz : z < 64) :
    Permutation.bit (lanes ((table blocks).virtualTrace P) r) x y z =
      (Coords.toNat (P (x + 5 * y) r)).testBit z := by
  simp only [Permutation.bit, lanes, Permutation.lane_map]
  rw [show (x % 5 + 5 * (y % 5)) % 5 = x by omega, show (x % 5 + 5 * (y % 5)) / 5 = y by omega,
    virtual_lane r hx hy, BitVec.getLsbD_ofNat]
  simp [hz]

/-- Every state bit on row `r` is the field's bit of the lanes on row `r`. -/
theorem bits_of_lanes (r : ℕ) :
    ∀ x < 5, ∀ y < 5, ∀ z < 64,
      (table blocks).virtualTrace P (getBitCol x y z) r =
        ofBool (Permutation.bit (lanes ((table blocks).virtualTrace P) r) x y z) := by
  intro x hx y hy z hz
  rw [virtual_bit r hx hy hz, lanes_bit r hx hy hz]

theorem cadence_at (on : ℕ → Bool) {k j : ℕ} (hk : k < blocks) (hj : j < blockRows) :
    (FixedShape.cadence blockRows blocks 0
      ((List.range blockRows).map fun off => if on off then 1 else 0)).valueAtRow
        (k * blockRows + j) n = ofBool (on j) := by
  unfold blockRows at *
  have hlen : ((List.range 25).map fun off => if on off then (1 : GF256) else 0).length = 25 := by
    simp
  simp only [FixedShape.valueAtRow, cadenceValueAt]
  rw [ite_eq_right (by simp [hlen]), ite_eq_right (by omega),
    show (k * 25 + j - 0) % 25 = j by omega, Permutation.getD_map_range _ _ hj]
  rfl

theorem fixed_holds (h : (table blocks).Holds P n pub) :
    ∀ f ∈ fixedColumns blocks, f.Holds ((table blocks).virtualTrace P) n :=
  List.forall_iff_forall_mem.mp h.2.2.2

theorem row_lt (hfit : blocks * blockRows ≤ 2 ^ n) {k j : ℕ} (hk : k < blocks)
    (hj : j < blockRows) : k * blockRows + j < 2 ^ n := by
  unfold blockRows at *
  omega

theorem sRound_at (h : (table blocks).Holds P n pub) (hfit : blocks * blockRows ≤ 2 ^ n)
    {k j : ℕ} (hk : k < blocks) (hj : j < 24) :
    (table blocks).virtualTrace P sRound (k * blockRows + j) = 1 := by
  have hmem : (⟨sRound, .cadence blockRows blocks 0 ((List.range blockRows).map fun off =>
      if decide (off < 24) then 1 else 0)⟩ : FixedColumn) ∈ fixedColumns blocks := by
    simp [fixedColumns, iotaConstants]
  rw [fixed_holds h _ hmem _ (row_lt hfit hk (by unfold blockRows; omega)),
    cadence_at _ hk (by unfold blockRows; omega)]
  simp [ofBool, hj]

theorem round_at (h : (table blocks).Holds P n pub) (hfit : blocks * blockRows ≤ 2 ^ n)
    {k j j' : ℕ} (hk : k < blocks) (hj : j < 24) (hj' : j' < 24) :
    (table blocks).virtualTrace P (getRoundCol j') (k * blockRows + j) = ofBool (j == j') := by
  have hmem : (⟨getRoundCol j', .cadence blockRows blocks 0 ((List.range blockRows).map fun off =>
      if (decide (j' < 24) && off == j') then 1 else 0)⟩ : FixedColumn) ∈
      fixedColumns blocks := by
    simp only [fixedColumns, List.mem_cons, List.mem_map, List.mem_range]
    right
    right
    exact ⟨j', by omega, rfl⟩
  rw [fixed_holds h _ hmem _ (row_lt hfit hk (by unfold blockRows; omega)),
    cadence_at _ hk (by unfold blockRows; omega)]
  simp [hj']

theorem root_zero (h : (table blocks).Holds P n pub) {r : ℕ} (hr : r < 2 ^ n) {c : ℕ}
    (hc : c < 1600) :
    val (ProgramCell.read ((table blocks).virtualTrace P) (2 ^ n) r) (Arena.roots + c) = 0 := by
  have hmem : Arena.roots + c ∈ (table blocks).ast.roots := by
    rw [table_ast, constraintAst_roots]
    exact List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩
  have hroot := h.2.1 r hr _ hmem
  rw [table_ast] at hroot
  exact hroot

theorem bool_body (nb cx cx1 cx2 fl : Bool)
    (h : ((nb ^^ (cx ^^ (cx2 ^^ (cx1 && cx2)))) ^^ fl) = false) :
    nb = (cx ^^ (!cx1 && cx2) ^^ fl) := by
  revert h
  cases nb <;> cases cx <;> cases cx1 <;> cases cx2 <;> cases fl <;> decide

/-- On a round row, every state bit of the next row is the round's output bit. -/
theorem next_bit (h : (table blocks).Holds P n pub) (hfit : blocks * blockRows ≤ 2 ^ n)
    {k j : ℕ} (hk : k < blocks) (hj : j < 24) {x y z : ℕ} (hx : x < 5) (hy : y < 5)
    (hz : z < 64) :
    Permutation.bit (lanes ((table blocks).virtualTrace P) (k * blockRows + j + 1)) x y z =
      Permutation.bit (Permutation.iota (Permutation.roundConstants.getD j 0)
        (Permutation.chi (Permutation.pi (Permutation.rho (Permutation.theta
          (lanes ((table blocks).virtualTrace P) (k * blockRows + j))))))) x y z := by
  have hr : k * blockRows + j < 2 ^ n := row_lt hfit hk (by unfold blockRows; omega)
  have hr1 : k * blockRows + j + 1 < 2 ^ n := by
    have := row_lt hfit hk (j := j + 1) (by unfold blockRows; omega)
    omega
  have hcur (c : ℕ) :
      ProgramCell.read ((table blocks).virtualTrace P) (2 ^ n) (k * blockRows + j) ⟨c, false⟩ =
        (table blocks).virtualTrace P c (k * blockRows + j) := by
    simp [ProgramCell.read]
  have hnext (c : ℕ) :
      ProgramCell.read ((table blocks).virtualTrace P) (2 ^ n) (k * blockRows + j) ⟨c, true⟩ =
        (table blocks).virtualTrace P c (k * blockRows + j + 1) := by
    simp [ProgramCell.read, Nat.ne_of_lt hr1]
  have hbits : ∀ x < 5, ∀ y < 5, ∀ z < 64,
      ProgramCell.read ((table blocks).virtualTrace P) (2 ^ n) (k * blockRows + j)
          ⟨getBitCol x y z, false⟩ =
        ofBool (Permutation.bit (lanes ((table blocks).virtualTrace P) (k * blockRows + j))
          x y z) := by
    intro x hx y hy z hz
    rw [hcur]
    exact bits_of_lanes _ x hx y hy z hz
  have hround : ∀ j' < 24,
      ProgramCell.read ((table blocks).virtualTrace P) (2 ^ n) (k * blockRows + j)
          ⟨getRoundCol j', false⟩ = ofBool (j == j') := by
    intro j' hj'
    rw [hcur]
    exact round_at h hfit hk hj hj'
  have hc : getBitCol x y z < 1600 := by unfold getBitCol; omega
  have hd : getBitCol x y z / 64 % 5 = x := by unfold getBitCol; omega
  have hq : getBitCol x y z / 64 / 5 = y := by unfold getBitCol; omega
  have hm : getBitCol x y z % 64 = z := by unfold getBitCol; omega
  have hroot := root_zero h hr hc
  rw [val_roots _ hc, val_selector, hcur, sRound_at h hfit hk hj, one_mul, val_bodies _ hc, hd, hq,
    hm, val_nexts _ hc, hnext, bits_of_lanes _ x hx y hy z hz, val_chiIn _ _ hbits hx,
    val_chiIn _ _ hbits (Nat.mod_lt _ (by omega)), val_products _ hc, hd, hq, hm,
    val_chiIn _ _ hbits (Nat.mod_lt _ (by omega)), val_chiIn _ _ hbits (Nat.mod_lt _ (by omega)),
    val_flips _ hj hround x y hz, ofBool_mul, add_zero, ofBool_add, ofBool_add, ofBool_add,
    ofBool_add, ofBool_eq_zero] at hroot
  rw [Permutation.round_bit _ _ hx hy hz]
  exact bool_body _ _ _ _ _ hroot

/-- On a block's round row `j`, the next row's lanes are round `j` of its lanes. -/
theorem round_row (h : (table blocks).Holds P n pub) (hfit : blocks * blockRows ≤ 2 ^ n)
    {k j : ℕ} (hk : k < blocks) (hj : j < 24) :
    lanes ((table blocks).virtualTrace P) (k * blockRows + j + 1) =
      Permutation.iota (Permutation.roundConstants.getD j 0)
        (Permutation.chi (Permutation.pi (Permutation.rho (Permutation.theta
          (lanes ((table blocks).virtualTrace P) (k * blockRows + j)))))) :=
  Permutation.eq_of_bits (by simp [lanes]) (by simp [Permutation.iota])
    fun _ hx _ hy _ hz => next_bit h hfit hk hj hx hy hz

theorem lanes_block (h : (table blocks).Holds P n pub) (hfit : blocks * blockRows ≤ 2 ^ n)
    {k : ℕ} (hk : k < blocks) {m : ℕ} (hm : m ≤ 24) :
    lanes ((table blocks).virtualTrace P) (k * blockRows + m) =
      (Permutation.roundConstants.take m).foldl
        (fun a rc => Permutation.iota rc (Permutation.chi (Permutation.pi (Permutation.rho
          (Permutation.theta a))))) (lanes ((table blocks).virtualTrace P) (k * blockRows)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrc : Permutation.roundConstants[m]? = some (Permutation.roundConstants.getD m 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
        simp only [Permutation.roundConstants, List.length_cons, List.length_nil]
        omega)]
      rfl
    rw [List.take_add_one, hrc, Option.toList_some, List.foldl_append, ← ih (by omega),
      List.foldl_cons, List.foldl_nil, ← round_row h hfit hk (by omega)]
    rfl

/-- On every trace the chiplet's table holds on, at a height that keeps its `blocks` blocks, each
block's lanes on its last row are Keccak-f[1600] of its lanes on its first row. The table's
admission gives that height (`fit_of_admits`), and each lane is its cell whole (`lanes_toNat`). -/
theorem table_permutes (h : (table blocks).Holds P n pub) (hfit : blocks * blockRows ≤ 2 ^ n)
    {k : ℕ} (hk : k < blocks) :
    lanes ((table blocks).virtualTrace P) (k * blockRows + 24) =
      Permutation.permute (lanes ((table blocks).virtualTrace P) (k * blockRows)) := by
  rw [lanes_block h hfit hk le_rfl, List.take_of_length_le (by
    simp [Permutation.roundConstants])]
  rfl

/-- On a row the table holds on, each lane is its cell whole, since the lane's
column keeps the cell in GF(2⁶⁴) and `lanes` reads 64 bits of it. -/
theorem lanes_toNat (h : (table blocks).Holds P n pub) {r : ℕ} (hr : r < 2 ^ n) {x y : ℕ}
    (hx : x < 5) (hy : y < 5) :
    ((lanes ((table blocks).virtualTrace P) r).getD (x + 5 * y) 0).toNat =
      Coords.toNat (P (x + 5 * y) r) := by
  have hc : x + 5 * y < (table blocks).layout.length := by
    simp [table, physicalLayout]
    omega
  have hcell := h.1 _ hc r hr
  have hty : (table blocks).layout[x + 5 * y]'hc = .b64 := by
    simp only [table, physicalLayout]
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
  rw [hty] at hcell
  simp only [lanes, Permutation.getD_map_range _ _ (by omega : x + 5 * y < 25)]
  rw [show (x + 5 * y) % 5 = x by omega, show (x + 5 * y) / 5 = y by omega, virtual_lane r hx hy,
    BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hcell

-- A check that unfolds the virtual layout evaluates all 1659 of its columns.
attribute [local irreducible] virtualLayout

/-- A table admitted at height `n` keeps its blocks, the round selector's
cadence fitting the height (`hekate_program::validate_shape`). -/
theorem fit_of_admits (ha : (table blocks).Admits n) : blocks * blockRows ≤ 2 ^ n := by
  have hcol : virtualLayout[sRound]? = some .bit := by decide +kernel
  have hmem : (⟨sRound, .cadence blockRows blocks 0 ((List.range blockRows).map fun off =>
      if decide (off < 24) then 1 else 0)⟩ : FixedColumn) ∈ (table blocks).fixed := by
    simp [table, fixedColumns, iotaConstants]
  have hround := List.forall_iff_forall_mem.mp ha.2.2.2.1.1 _ hmem
  simp only [FixedColumn.Fits, table, hcol, FixedShape.Valid] at hround
  obtain ⟨-, -, hfit, -⟩ := hround
  unfold blockRows at *
  omega

end Rows

end HekateKeccak
