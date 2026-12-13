-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Tower.Levels

/-!
# Boundaries

A program publishes a value by pinning a cell of its main table to a public input of the instance,
and a table may also pin a cell to a constant. hekate's verifier folds each boundary into the
zerocheck of its table as a term that vanishes off its row, the difference of the cell and its
target weighted at `row_idx`. Base mode checks the term in `HekateVerifier::verify_zerocheck`,
and zero knowledge in a row of the outer statement (`hekate_program::outer::table_record`). It
refuses a boundary whose column lies outside the trace or whose row lies at or past the table's
height, and a public input the instance does not hold (`BoundaryConstraint::resolve_target`).
A chiplet's instance holds no public input, which leaves its boundaries constants
(`HekateVerifier::verify_prepared`).

The relation holds a boundary where the cell of the virtual trace at its column and row equals
its target, every refusal above excluded (`BoundaryConstraint.Holds`).
-/

@[expose] public section

namespace Hekate

/-- A boundary's target, a public input of the instance by its index
or a constant (`hekate_program::constraint::BoundaryTarget`). -/
inductive BoundaryTarget where
  | publicInput (idx : ℕ)
  | constant (v : GF256)
deriving DecidableEq

/-- Resolves the target to its value, or to none for a public input
the instance does not hold (`BoundaryConstraint::resolve_target`). -/
def BoundaryTarget.resolve (pub : List GF256) : BoundaryTarget → Option GF256
  | publicInput idx => pub[idx]?
  | constant v => some v

/-- A boundary pins the cell at a column and a row of a table
to its target (`hekate_program::constraint::BoundaryConstraint`). -/
structure BoundaryConstraint where
  col : ℕ
  row : ℕ
  target : BoundaryTarget
deriving DecidableEq

/-- The boundary holds on the virtual trace `V col row` of a table of `width` columns and `height`
rows, under the instance's public inputs `pub`. -/
def BoundaryConstraint.Holds (b : BoundaryConstraint) (V : ℕ → ℕ → GF256) (width height : ℕ)
    (pub : List GF256) : Prop :=
  b.col < width ∧ b.row < height ∧ b.target.resolve pub = some (V b.col b.row)

instance instDecidableBoundaryHolds (b : BoundaryConstraint) (V : ℕ → ℕ → GF256)
    (width height : ℕ) (pub : List GF256) : Decidable (b.Holds V width height pub) :=
  inferInstanceAs (Decidable (b.col < width ∧ b.row < height ∧
    b.target.resolve pub = some (V b.col b.row)))

/-- The boundary pins a constant, as every boundary of a chiplet does,
since a chiplet's instance holds no public input. -/
def BoundaryConstraint.Constant (b : BoundaryConstraint) : Prop :=
  ∃ v, b.target = .constant v

instance instDecidableBoundaryConstant (b : BoundaryConstraint) : Decidable b.Constant :=
  match h : b.target with
  | .constant v => isTrue ⟨v, h⟩
  | .publicInput _ => isFalse fun ⟨_, hv⟩ => by rw [h] at hv; cases hv

end Hekate
