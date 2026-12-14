-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar

/-!
# Heights

Every table of a proof has its own height, a power of two, and the height belongs to the statement
the proof is about: it precedes every challenge. The main table's height comes from the instance,
and each chiplet's from the proof (`chiplet_rows`), which makes it the prover's choice. The
verifier refuses a height that is not a nonzero power of two or that has more than
`MAX_TABLE_VARS` = 32 variables, a count of chiplet heights other than the program's number of
chiplets, and an instance whose public inputs differ in number from the program's
(`HekateVerifier::verify_prepared`, `hekate_core::config::MAX_TABLE_VARS`). Under the fixed tree it
also refuses heights that no key of its prepared program names (`PreparedProgram::fixed_root`).

A height is therefore given by its variables, a table of `2 ^ n` rows, and the relation takes the
heights as parameters (`Heights`), admitted where the verifier admits them (`Heights.Admitted`).
Under the fixed tree the verifier admits a subset, the keyed heights, and every theorem over
admitted heights covers it. Every theorem about a program quantifies over all admitted heights,
since the prover picks the chiplets'. The fold's floor on the variables of its largest polynomial
bounds the commitment's layout rather than a table, and it stays with the proof system.
-/

@[expose] public section

namespace Hekate

/-- `hekate_core::config::MAX_TABLE_VARS`. -/
def maxTableVars : ℕ := 32

/-- The heights of a proof's tables, each as its variables: the main table's, then each
chiplet's in the program's order. -/
structure Heights where
  main : ℕ
  chiplets : List ℕ
deriving DecidableEq, Repr

/-- The verifier's refusals on heights, for a program of `numChiplets` chiplets. -/
def Heights.Admitted (h : Heights) (numChiplets : ℕ) : Prop :=
  h.main ≤ maxTableVars ∧ h.chiplets.length = numChiplets ∧ ∀ n ∈ h.chiplets, n ≤ maxTableVars

instance (h : Heights) (numChiplets : ℕ) : Decidable (h.Admitted numChiplets) :=
  inferInstanceAs (Decidable (h.main ≤ maxTableVars ∧ h.chiplets.length = numChiplets ∧
    ∀ n ∈ h.chiplets, n ≤ maxTableVars))

end Hekate
