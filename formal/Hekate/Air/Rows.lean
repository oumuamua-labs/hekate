-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Mathlib.Data.List.Induction
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar

/-!
# Rows

The relation an accepted proof certifies requires, for each table, that the table's constraints
vanish on every row of its trace, and this file states that rule as the verifier's code defines
it. A table's constraint system is hekate's `ConstraintAst`: an arena of `ConstraintExpr` nodes
and the roots that must vanish. Every child precedes its node and every root lies inside the arena
(`ConstraintAst::validate_order`, which the verifier runs on every table it prepares, in
`hekate_program::outer::TableShape::unleveled` through `TableShape::leveled`).

On a trace of `height` rows a `ProgramCell` reads its column on the current row, or with
`next_row` on the next, the last row's next being row 0 (`PolyVariant::get_at` on
`PolyVariant::Shifted`, and the wrap of `hekate_verifier::evaluator::eq_and_k_p_tail`, which
`EvaluatorVerifier::verify` reaches through `hekate_verifier::evaluator::master_weights_at` and
`hekate_verifier::evaluator::eq_and_k_p_at`). The verifier reads every next-row cell from a claim,
and refuses a program whose plan ships none for one (`hekate_verifier::prepared::check_next_reads`).
The wrap matters for every constraint that reads the next row: it holds on the last row too, against
row 0, and a program that means to skip the last row must gate the constraint itself. A trace holds
the system where every root evaluates to zero on every row (`ConstraintAst.Holds`).
-/

@[expose] public section

namespace Hekate

/-- hekate's `hekate_program::ProgramCell`: a column, read on the current row or the next. -/
structure ProgramCell where
  col : ℕ
  nextRow : Bool
deriving DecidableEq, Repr

/-- `PolyVariant::Shifted`'s `get_at`: on row `r` of `height` rows, the cell's column on row `r`,
or on the next row, the last row's next being row 0. -/
def ProgramCell.read {F : Type*} (T : ℕ → ℕ → F) (height r : ℕ) (c : ProgramCell) : F :=
  T c.col (if c.nextRow then (if r + 1 = height then 0 else r + 1) else r)

theorem ProgramCell.read_next_last {F : Type*} (T : ℕ → ℕ → F) {height : ℕ} (h : 0 < height)
    (col : ℕ) : ProgramCell.read T height (height - 1) ⟨col, true⟩ = T col 0 := by
  simp [ProgramCell.read, Nat.sub_add_cancel h]

/-- hekate's `hekate_program::constraint::ConstraintExpr`, each child an index into the arena. -/
inductive ConstraintExpr (F : Type*) where
  | cell : ProgramCell → ConstraintExpr F
  | const : F → ConstraintExpr F
  | add : ℕ → ℕ → ConstraintExpr F
  | mul : ℕ → ℕ → ConstraintExpr F
  | scale : F → ℕ → ConstraintExpr F
  | sum : List ℕ → ConstraintExpr F
deriving DecidableEq

namespace ConstraintExpr

variable {F : Type*}

/-- Every child of the node at index `i` comes before it. -/
def Precedes (i : ℕ) : ConstraintExpr F → Prop
  | cell _ | const _ => True
  | add a b | mul a b => a < i ∧ b < i
  | scale _ a => a < i
  | sum cs => ∀ c ∈ cs, c < i

instance instDecidablePrecedes (i : ℕ) : (e : ConstraintExpr F) → Decidable (e.Precedes i)
  | cell _ => isTrue trivial
  | const _ => isTrue trivial
  | add a b => inferInstanceAs (Decidable (a < i ∧ b < i))
  | mul a b => inferInstanceAs (Decidable (a < i ∧ b < i))
  | scale _ a => inferInstanceAs (Decidable (a < i))
  | sum cs => inferInstanceAs (Decidable (∀ c ∈ cs, c < i))

/-- The node reads no cell at or past column `width`. -/
def ReadsBelow (width : ℕ) : ConstraintExpr F → Prop
  | cell c => c.col < width
  | const _ | add .. | mul .. | scale .. | sum _ => True

instance instDecidableReadsBelow (width : ℕ) :
    (e : ConstraintExpr F) → Decidable (e.ReadsBelow width)
  | cell c => inferInstanceAs (Decidable (c.col < width))
  | const _ | add .. | mul .. | scale .. | sum _ => isTrue trivial

variable [Add F] [Mul F] [Zero F]

/-- The node's value: its cell read through `read`, its children taken from `done`, the values
of the nodes before it. -/
def eval (read : ProgramCell → F) (done : Array F) : ConstraintExpr F → F
  | cell c => read c
  | const v => v
  | add a b => done[a]?.getD 0 + done[b]?.getD 0
  | mul a b => done[a]?.getD 0 * done[b]?.getD 0
  | scale v a => v * done[a]?.getD 0
  | sum cs => (cs.map fun c => done[c]?.getD 0).sum

end ConstraintExpr

/-- hekate's `hekate_program::constraint::ConstraintAst`: the arena in allocation order, and the
roots. -/
structure ConstraintAst (F : Type*) where
  arena : Array (ConstraintExpr F)
  roots : List ℕ
deriving DecidableEq

namespace ConstraintAst

variable {F : Type*}

/-- `validate_order`: every child precedes its node, and every root lies inside the arena. -/
def Ordered (ast : ConstraintAst F) : Prop :=
  (∀ i (h : i < ast.arena.size), ast.arena[i].Precedes i) ∧ ∀ r ∈ ast.roots, r < ast.arena.size

instance (ast : ConstraintAst F) : Decidable ast.Ordered :=
  inferInstanceAs (Decidable ((∀ i (h : i < ast.arena.size), ast.arena[i].Precedes i) ∧
    ∀ r ∈ ast.roots, r < ast.arena.size))

/-- `hekate_program::outer::next_row_reads`: every cell of the arena, on the current row or the
next, reads a column below `width`. -/
def CellsBelow (ast : ConstraintAst F) (width : ℕ) : Prop :=
  ∀ i (h : i < ast.arena.size), ast.arena[i].ReadsBelow width

instance (ast : ConstraintAst F) (width : ℕ) : Decidable (ast.CellsBelow width) :=
  inferInstanceAs (Decidable (∀ i (h : i < ast.arena.size), ast.arena[i].ReadsBelow width))

variable [Add F] [Mul F] [Zero F]

/-- Every node's value on one row, in arena order. -/
def values (ast : ConstraintAst F) (read : ProgramCell → F) : Array F :=
  ast.arena.foldl (fun done e => done.push (e.eval read done)) #[]

/-- Every root vanishes on every row of the trace `T col row` of `height` rows. -/
def Holds (ast : ConstraintAst F) (T : ℕ → ℕ → F) (height : ℕ) : Prop :=
  ∀ r, r < height → ∀ i ∈ ast.roots, (ast.values (ProgramCell.read T height r))[i]?.getD 0 = 0

instance [DecidableEq F] (ast : ConstraintAst F) (T : ℕ → ℕ → F) (height : ℕ) :
    Decidable (ast.Holds T height) :=
  inferInstanceAs (Decidable (∀ r, r < height → ∀ i ∈ ast.roots,
    (ast.values (ProgramCell.read T height r))[i]?.getD 0 = 0))

/-- Arenas whose roots take equal values, root by root, on every reading of the cells. -/
def SameRoots (a b : ConstraintAst F) : Prop :=
  ∀ read : ProgramCell → F, a.roots.map (fun i => (a.values read)[i]?.getD 0) =
    b.roots.map (fun i => (b.values read)[i]?.getD 0)

/-- Arenas with the same roots vanish on the same traces. -/
theorem SameRoots.holds_iff {a b : ConstraintAst F} (h : a.SameRoots b) (T : ℕ → ℕ → F)
    (height : ℕ) : a.Holds T height ↔ b.Holds T height := by
  unfold Holds
  refine forall_congr' fun r => imp_congr_right fun _ => ?_
  have hab := h (ProgramCell.read T height r)
  constructor
  · intro ha
    have hall : ∀ v ∈ b.roots.map (fun i => (b.values (ProgramCell.read T height r))[i]?.getD 0),
        v = 0 := by
      rw [← hab]
      exact List.forall_mem_map.mpr ha
    exact List.forall_mem_map.mp hall
  · intro hb
    have hall : ∀ v ∈ a.roots.map (fun i => (a.values (ProgramCell.read T height r))[i]?.getD 0),
        v = 0 := by
      rw [hab]
      exact List.forall_mem_map.mpr hb
    exact List.forall_mem_map.mp hall

section Values

variable (read : ProgramCell → F)

theorem foldl_size (l : List (ConstraintExpr F)) :
    (l.foldl (fun done e => done.push (e.eval read done)) #[]).size = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih => simp [List.foldl_append, ih]

theorem foldl_getElem? (l : List (ConstraintExpr F)) {i : ℕ} (hi : i < l.length) :
    (l.foldl (fun done e => done.push (e.eval read done)) #[])[i]? =
      some (l[i].eval read
        ((l.take i).foldl (fun done e => done.push (e.eval read done)) #[])) := by
  induction l using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton l e ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Array.getElem?_push, foldl_size]
    rcases Nat.lt_or_ge i l.length with h | h
    · rw [ite_eq_right (by omega), ih h, List.getElem_append_left h,
        List.take_append_of_le_length (Nat.le_of_lt h)]
    · have hi' : i = l.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      subst hi'
      simp

theorem take_foldl_getElem? (l : List (ConstraintExpr F)) {a i : ℕ} (ha : a < i)
    (hi : i ≤ l.length) :
    ((l.take i).foldl (fun done e => done.push (e.eval read done)) #[])[a]? =
      (l.foldl (fun done e => done.push (e.eval read done)) #[])[a]? := by
  rw [foldl_getElem? read (l.take i) (by simp; omega), foldl_getElem? read l (by omega)]
  simp [List.take_take, Nat.min_eq_left (Nat.le_of_lt ha)]

theorem eval_congr {i : ℕ} {d₁ d₂ : Array F} {e : ConstraintExpr F} (he : e.Precedes i)
    (h : ∀ a < i, d₁[a]? = d₂[a]?) : e.eval read d₁ = e.eval read d₂ := by
  cases e with
  | cell c => rfl
  | const v => rfl
  | add a b =>
    simp only [ConstraintExpr.Precedes] at he
    simp only [ConstraintExpr.eval, h a he.1, h b he.2]
  | mul a b =>
    simp only [ConstraintExpr.Precedes] at he
    simp only [ConstraintExpr.eval, h a he.1, h b he.2]
  | scale v a =>
    simp only [ConstraintExpr.Precedes] at he
    simp only [ConstraintExpr.eval, h a he]
  | sum cs =>
    simp only [ConstraintExpr.eval]
    congr 1
    exact List.map_congr_left fun c hc => by rw [h c (he c hc)]

/-- A node whose children precede it has the value of its expression over the arena's values. -/
theorem values_getElem? (l : List (ConstraintExpr F)) (roots : List ℕ) {i : ℕ}
    (hi : i < l.length) (hp : l[i].Precedes i) :
    (ConstraintAst.values ⟨l.toArray, roots⟩ read)[i]? =
      some (l[i].eval read (ConstraintAst.values ⟨l.toArray, roots⟩ read)) := by
  simp only [ConstraintAst.values, List.foldl_toArray]
  rw [foldl_getElem? read l hi]
  congr 1
  exact eval_congr read hp fun a ha => take_foldl_getElem? read l ha (Nat.le_of_lt hi)

end Values

end ConstraintAst

end Hekate
