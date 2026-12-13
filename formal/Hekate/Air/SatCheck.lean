-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Air.Sat
public import Hekate.Tower.Compute

/-!
# Deciding `Sat` by evaluation

`satCheck` decides `Sat` with code Lean's evaluator runs, and `satCheck_iff` proves the decision
is `Sat`. The evaluator is what holds the model to hekate's code on concrete traces, and `Sat`'s
own decision gives it nothing to run. Lean's compiler builds no code for a product in GF(2²⁵⁶),
whose nested `QuadraticAlgebra` instances exhaust its recursion, and the constraints and the rank
clocks multiply.

Both run on coordinates instead. The constraints evaluate with exclusive or for sums and `mul256`
for products (`map_values`), and a rank clock is `powBits` over `mul128` (`toNat_rankClock`),
computed once per endpoint and read back on every row (`endpointsC_eq`). Every other conjunct
multiplies nothing and runs through its own decision.
-/

@[expose] public section

namespace Hekate

open Coords

theorem toNat_one128 : toNat (1 : GF128) = 1 := by decide +kernel

theorem toNat_sum (l : List GF256) : toNat l.sum = (l.map toNat).foldr (· ^^^ ·) 0 := by
  induction l with
  | nil => exact toNat_zero
  | cons x l ih => rw [List.sum_cons, toNat_add, ih, List.map_cons, List.foldr_cons]

theorem getD_map_toNat (done : Array GF256) (i : ℕ) :
    (done.map toNat)[i]?.getD 0 = toNat (done[i]?.getD 0) := by
  rw [Array.getElem?_map]
  cases done[i]? with
  | none => exact toNat_zero.symm
  | some v => rfl

namespace ConstraintExpr

/-- `eval` on coordinates, each sum the exclusive or of its terms and each product `mul256`. -/
def evalNat (read : ProgramCell → ℕ) (done : Array ℕ) : ConstraintExpr GF256 → ℕ
  | cell c => read c
  | const v => toNat v
  | add a b => done[a]?.getD 0 ^^^ done[b]?.getD 0
  | mul a b => mul256 (done[a]?.getD 0) (done[b]?.getD 0)
  | scale v a => mul256 (toNat v) (done[a]?.getD 0)
  | sum cs => (cs.map fun c => done[c]?.getD 0).foldr (· ^^^ ·) 0

theorem toNat_eval (read : ProgramCell → GF256) (done : Array GF256) (e : ConstraintExpr GF256) :
    toNat (e.eval read done) = e.evalNat (fun c => toNat (read c)) (done.map toNat) := by
  cases e with
  | cell c => rfl
  | const v => rfl
  | add a b => simp only [eval, evalNat, toNat_add, getD_map_toNat]
  | mul a b => simp only [eval, evalNat, toNat_mul256, getD_map_toNat]
  | scale v a => simp only [eval, evalNat, toNat_mul256, getD_map_toNat]
  | sum cs => simp only [eval, evalNat, toNat_sum, List.map_map, Function.comp_def, getD_map_toNat]

end ConstraintExpr

namespace ConstraintAst

/-- `values` on coordinates. -/
def valuesNat (ast : ConstraintAst GF256) (read : ProgramCell → ℕ) : Array ℕ :=
  ast.arena.foldl (fun done e => done.push (e.evalNat read done)) #[]

theorem map_values (ast : ConstraintAst GF256) (read : ProgramCell → GF256) :
    (ast.values read).map toNat = ast.valuesNat fun c => toNat (read c) := by
  unfold values valuesNat
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  suffices h : ∀ (l : List (ConstraintExpr GF256)) (acc : Array GF256),
      (l.foldl (fun done e => done.push (e.eval read done)) acc).map toNat =
        l.foldl (fun done e => done.push (e.evalNat (fun c => toNat (read c)) done))
          (acc.map toNat) by
    have := h ast.arena.toList #[]
    rwa [Array.map_empty] at this
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons e l ih =>
    intro acc
    rw [List.foldl_cons, List.foldl_cons, ih, Array.map_push, ConstraintExpr.toNat_eval]

/-- `Holds` on coordinates, each row's node values computed once. -/
def holdsNat (ast : ConstraintAst GF256) (T : ℕ → ℕ → GF256) (height : ℕ) : Bool :=
  (List.range height).all fun r =>
    let vs := ast.valuesNat fun c => toNat (ProgramCell.read T height r c)
    ast.roots.all fun i => vs[i]?.getD 0 == 0

theorem holdsNat_iff (ast : ConstraintAst GF256) (T : ℕ → ℕ → GF256) (height : ℕ) :
    ast.holdsNat T height = true ↔ ast.Holds T height := by
  simp only [holdsNat, Holds, List.all_eq_true, List.mem_range, beq_iff_eq]
  refine forall_congr' fun r => imp_congr_right fun _ => forall_congr' fun i =>
    imp_congr_right fun _ => ?_
  rw [← map_values, getD_map_toNat]
  exact ⟨fun h => toNat_injective (h.trans toNat_zero.symm), fun h => by rw [h, toNat_zero]⟩

end ConstraintAst

/-- `rankClock` on coordinates, `powBits` over `mul128` squaring along the exponent's bits. -/
def rankClockNat (base numVars : ℕ) (selector : Option FixedShape) (x : ℕ) : ℕ :=
  match (emitRows numVars selector).idxOf? x with
  | some t => powBits mul128 1 (toNat omega) ((base + t).log2 + 1) (base + t)
  | none => 0

theorem toNat_rankClock (base numVars : ℕ) (selector : Option FixedShape) (x : ℕ) :
    toNat (rankClock base numVars selector x) = rankClockNat base numVars selector x := by
  unfold rankClock rankClockNat
  cases (emitRows numVars selector).idxOf? x with
  | none => exact toNat_zero
  | some t =>
    rw [GF128.toNat_toGF256, ← powBits_eq omega _ _ Nat.lt_log2_self,
      toNat_powBits toNat_mul128, toNat_one128]

theorem rankClock_eq (base numVars : ℕ) (selector : Option FixedShape) (x : ℕ) :
    rankClock base numVars selector x = ofNat (rankClockNat base numVars selector x) := by
  rw [← toNat_rankClock, ofNat_toNat]

namespace Program

/-- `endpoints` with each rank clock computed once on coordinates over the table's rows. -/
def endpointsC (π : Program) (h : Heights) (T : ℕ → ℕ → ℕ → GF256) : List Endpoint :=
  let ps := π.placed h
  ps.zipIdx.map fun (p, k) =>
    ⟨p.busId, p.spec, p.table.virtualTrace (T p.index), p.numVars,
      match p.spec.rankSide with
      | some side =>
        let clock := rankClockNat (rankBase ps k p.busId side) p.numVars p.selectorShape
        let rows := ((List.range (2 ^ p.numVars)).map clock).toArray
        fun x => ofNat (if hx : x < rows.size then rows[x] else clock x)
      | none => fun _ => 0⟩

theorem endpointsC_eq (π : Program) (h : Heights) (T : ℕ → ℕ → ℕ → GF256) :
    π.endpointsC h T = π.endpoints h T := by
  unfold endpointsC endpoints
  refine List.map_congr_left fun ⟨p, k⟩ _ => ?_
  simp only
  cases p.spec.rankSide with
  | none => rfl
  | some side =>
    congr 1
    funext x
    dsimp only
    rw [rankClock_eq]
    split
    · simp
    · rfl

end Program

namespace Table

/-- Every cell of the committed trace lies in its column's field. -/
def typesCheck (t : Table) (P : ℕ → ℕ → GF256) (n : ℕ) : Bool :=
  decide (∀ c (hc : c < t.layout.length), ∀ r, r < 2 ^ n → (t.layout[c]'hc).Contains (P c r))

/-- Every root vanishes on every row. -/
def rulesCheck (t : Table) (P : ℕ → ℕ → GF256) (n : ℕ) : Bool :=
  t.ast.holdsNat (t.virtualTrace P) (2 ^ n)

/-- Every boundary holds. -/
def boundariesCheck (t : Table) (P : ℕ → ℕ → GF256) (n : ℕ) (pub : List GF256) : Bool :=
  decide (List.Forall (fun b => b.Holds (t.virtualTrace P) t.virtualLayout.length (2 ^ n) pub)
    t.boundaries)

/-- Every fixed column holds its shape. -/
def fixedCheck (t : Table) (P : ℕ → ℕ → GF256) (n : ℕ) : Bool :=
  decide (List.Forall (fun f => f.Holds (t.virtualTrace P) n) t.fixed)

def holdsCheck (t : Table) (P : ℕ → ℕ → GF256) (n : ℕ) (pub : List GF256) : Bool :=
  t.typesCheck P n && t.rulesCheck P n && t.boundariesCheck P n pub && t.fixedCheck P n

theorem holdsCheck_iff (t : Table) (P : ℕ → ℕ → GF256) (n : ℕ) (pub : List GF256) :
    t.holdsCheck P n pub = true ↔ t.Holds P n pub := by
  simp only [holdsCheck, typesCheck, rulesCheck, boundariesCheck, fixedCheck, Bool.and_eq_true,
    decide_eq_true_eq, ConstraintAst.holdsNat_iff, Holds, and_assoc]

end Table

namespace Program

/-- Every `Permutation` key cancels on its bus. -/
def permutationCheck (π : Program) (h : Heights) (T : ℕ → ℕ → ℕ → GF256) : Bool :=
  decide (PermutationBalanced (π.endpointsC h T))

/-- Every `Lookup` bus cancels at every position. -/
def lookupCheck (π : Program) (h : Heights) (T : ℕ → ℕ → ℕ → GF256) : Bool :=
  decide (LookupBalanced (π.endpointsC h T))

/-- `Sat`, decided by code Lean's evaluator runs. -/
def satCheck (π : Program) (h : Heights) (pub : List GF256) (T : ℕ → ℕ → ℕ → GF256) : Bool :=
  decide (π.Admits h pub) && π.main.holdsCheck (T 0) h.main pub &&
    (List.finRange π.chiplets.length).all (fun i =>
      π.chiplets[i].holdsCheck (T (i + 1)) (h.chiplets.getD i 0) []) &&
    π.permutationCheck h T && π.lookupCheck h T

theorem satCheck_iff (π : Program) (h : Heights) (pub : List GF256) (T : ℕ → ℕ → ℕ → GF256) :
    π.satCheck h pub T = true ↔ Sat π h pub T := by
  simp only [satCheck, permutationCheck, lookupCheck, Bool.and_eq_true, decide_eq_true_eq,
    Table.holdsCheck_iff, endpointsC_eq, List.all_eq_true, List.mem_finRange, true_implies,
    Fin.forall_iff, Fin.getElem_fin, Sat, and_assoc]

end Program

end Hekate
