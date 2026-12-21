-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import HekateGadgets.Modmul.Chiplet

/-!
# The arena of the plan

The verifier checks the arena that `emit` builds, while the proof that the table
multiplies runs on the roots of its plan. To join the two, each root gets its value
on one row, and `holds_emit` proves that the arena holds on any trace exactly when
every root vanishes on all its rows. The proofs that follow read the plan alone.
-/

@[expose] public section

namespace HekateGadgets.Modmul

open Hekate Coords

/-! ## Values on one row -/

variable (read : ProgramCell → GF256)

/-- The cell's value on the row `read` reads. -/
def Cell.eval (c : Cell) : GF256 := read ⟨c.col, c.next⟩

/-- The form's value, its cells times their weights plus its constant. -/
noncomputable def Lin.eval (l : Lin) : GF256 :=
  (l.terms.map fun t => ofNat t.2 * t.1.eval read).sum + ofNat l.constant

/-- The step's value, its constant or its cell's value plus one. -/
def Step.eval : Step → GF256
  | .const v => ofNat v
  | .cell c => c.eval read + 1

/-- The factor's value, `1 + bit · step`. -/
noncomputable def Factor.eval (f : Factor) : GF256 := 1 + f.bit.eval read * f.step.eval read

/-- The body's value, which is zero, the product of the forms and factors, or the gate's choice. -/
noncomputable def Form.eval : Form → GF256
  | .linear => 0
  | .product lins factors =>
    (lins.map (Lin.eval read)).prod * (factors.map (Factor.eval read)).prod
  | .select gate on off => gate.eval read * (on.eval read + off.eval read) + off.eval read

/-- The root's value, its out plus its body. -/
noncomputable def Root.eval (r : Root) : GF256 := r.out.eval read + r.form.eval read

/-! ## The arena on one row -/

/-- Every node's value on the row `read` reads, as `ConstraintAst.values` computes it. -/
noncomputable def nodeValues (a : Arena) : Array GF256 :=
  a.foldl (fun done e => done.push (e.eval read done)) #[]

/-- Every node value of `a` stands at the same index in `b`. -/
def Keeps (a b : Arena) : Prop :=
  ∀ (i : ℕ) (v : GF256), (nodeValues read a)[i]? = some v → (nodeValues read b)[i]? = some v

/-- `f` extends any arena, keeping its values, and returns one node of value `v`. -/
def Emits (f : Arena → ℕ × Arena) (v : GF256) : Prop :=
  ∀ a, Keeps read a (f a).2 ∧ (nodeValues read (f a).2)[(f a).1]? = some v

/-- `f` extends any arena, keeping its values, and returns nodes of values `vs`. -/
def EmitsAll (f : Arena → List ℕ × Arena) (vs : List GF256) : Prop :=
  ∀ a, Keeps read a (f a).2 ∧
    List.Forall₂ (fun i v => (nodeValues read (f a).2)[i]? = some v) (f a).1 vs

theorem keeps_refl (a : Arena) : Keeps read a a := fun _ _ h => h

theorem Keeps.trans {a b c : Arena} (h₁ : Keeps read a b) (h₂ : Keeps read b c) :
    Keeps read a c :=
  fun i v h => h₂ i v (h₁ i v h)

theorem Keeps.forall₂ {a b : Arena} (h : Keeps read a b) {is : List ℕ} {vs : List GF256}
    (hs : List.Forall₂ (fun i v => (nodeValues read a)[i]? = some v) is vs) :
    List.Forall₂ (fun i v => (nodeValues read b)[i]? = some v) is vs :=
  List.Forall₂.imp h hs

theorem map_getD {d : Array GF256} :
    ∀ {is : List ℕ} {vs : List GF256}, List.Forall₂ (fun i v => d[i]? = some v) is vs →
      is.map (fun i => d[i]?.getD 0) = vs
  | _, _, .nil => rfl
  | _, _, .cons hx hs => by
    have hx' : _ = some _ := hx
    simp only [List.map_cons, hx', Option.getD_some, map_getD hs]

theorem forall_getD_zero {d : Array GF256} :
    ∀ {is : List ℕ} {vs : List GF256}, List.Forall₂ (fun i v => d[i]? = some v) is vs →
      ((∀ i ∈ is, d[i]?.getD 0 = 0) ↔ ∀ v ∈ vs, v = 0)
  | _, _, .nil => by simp
  | _, _, .cons hx hs => by
    have hx' : _ = some _ := hx
    simp only [List.forall_mem_cons, hx', Option.getD_some, forall_getD_zero hs]

theorem nodeValues_push (a : Arena) (e : ConstraintExpr GF256) :
    nodeValues read (a.push e) = (nodeValues read a).push (e.eval read (nodeValues read a)) :=
  Array.foldl_push

theorem size_nodeValues (a : Arena) : (nodeValues read a).size = a.size := by
  rw [nodeValues, ← Array.foldl_toList, ConstraintAst.foldl_size, Array.length_toList]

theorem node_at {e : ConstraintExpr GF256} {a a' : Arena} {j : ℕ} (h : node e a = (j, a')) :
    Keeps read a a' ∧ (nodeValues read a')[j]? = some (e.eval read (nodeValues read a)) := by
  simp only [node, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨fun i v hv => ?_, ?_⟩
  · obtain ⟨hi, -⟩ := Array.getElem?_eq_some_iff.mp hv
    rw [nodeValues_push, Array.getElem?_push, ite_eq_right (by omega), hv]
  · rw [nodeValues_push, ← size_nodeValues read a, Array.getElem?_push_size]

theorem emits_at {f : Arena → ℕ × Arena} {v : GF256} (hf : Emits read f v) {a a' : Arena}
    {i : ℕ} (h : f a = (i, a')) : Keeps read a a' ∧ (nodeValues read a')[i]? = some v := by
  have hv := hf a
  simp only [h] at hv
  exact hv

theorem emitCell_emits (c : Cell) : Emits read (emitCell c) (c.eval read) :=
  fun _ => node_at read (e := .cell ⟨c.col, c.next⟩) rfl

theorem emitTerms_emitsAll (ts : List (Cell × ℕ)) :
    EmitsAll read (emitTerms ts) (ts.map fun t => ofNat t.2 * t.1.eval read) := by
  induction ts with
  | nil => exact fun a => ⟨keeps_refl read a, .nil⟩
  | cons t ts ih =>
    intro a
    obtain ⟨c, w⟩ := t
    rcases h₁ : emitCell c a with ⟨i, a₁⟩
    obtain ⟨k₁, v₁⟩ := emits_at read (emitCell_emits read c) h₁
    rcases h₂ : node (.scale (ofNat w) i) a₁ with ⟨j, a₂⟩
    obtain ⟨k₂, v₂⟩ := node_at read h₂
    rcases h₃ : emitTerms ts a₂ with ⟨js, a₃⟩
    obtain ⟨k₃, v₃⟩ := ih a₂
    simp only [h₃] at k₃ v₃
    have e : emitTerms ((c, w) :: ts) a = (j :: js, a₃) := by
      simp only [emitTerms, h₁, h₂, h₃]
    simp only [e]
    refine ⟨k₁.trans read (k₂.trans read k₃), .cons (k₃ j _ ?_) v₃⟩
    rw [v₂]
    simp only [ConstraintExpr.eval, v₁, Option.getD_some]

theorem emitLin_emits (l : Lin) : Emits read (emitLin l) (l.eval read) := by
  intro a
  rcases h₁ : emitTerms l.terms a with ⟨js, a₁⟩
  obtain ⟨k₁, v₁⟩ := emitTerms_emitsAll read l.terms a
  simp only [h₁] at k₁ v₁
  rcases h₂ : node (.const (ofNat l.constant)) a₁ with ⟨c, a₂⟩
  obtain ⟨k₂, v₂⟩ := node_at read h₂
  rcases h₃ : node (.sum (js ++ [c])) a₂ with ⟨s, a₃⟩
  obtain ⟨k₃, v₃⟩ := node_at read h₃
  have e : emitLin l a = (s, a₃) := by simp only [emitLin, h₁, h₂, h₃]
  simp only [e]
  refine ⟨k₁.trans read (k₂.trans read k₃), ?_⟩
  rw [v₃]
  simp only [ConstraintExpr.eval, List.map_append, map_getD (k₂.forall₂ read v₁),
    List.map_cons, List.map_nil, v₂, Option.getD_some, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero, Lin.eval]

theorem emitFactor_emits (f : Factor) : Emits read (emitFactor f) (f.eval read) := by
  intro a
  obtain ⟨bit, step⟩ := f
  rcases h₁ : emitCell bit a with ⟨b, a₁⟩
  obtain ⟨k₁, v₁⟩ := emits_at read (emitCell_emits read bit) h₁
  cases step with
  | const v =>
    rcases h₂ : node (.const (ofNat v)) a₁ with ⟨st, a₂⟩
    obtain ⟨k₂, v₂⟩ := node_at read h₂
    rcases h₃ : node (.mul b st) a₂ with ⟨p, a₃⟩
    obtain ⟨k₃, v₃⟩ := node_at read h₃
    rcases h₄ : node (.const 1) a₃ with ⟨o, a₄⟩
    obtain ⟨k₄, v₄⟩ := node_at read h₄
    rcases h₅ : node (.add o p) a₄ with ⟨r, a₅⟩
    obtain ⟨k₅, v₅⟩ := node_at read h₅
    have e : emitFactor ⟨bit, .const v⟩ a = (r, a₅) := by
      simp only [emitFactor, h₁, h₂, h₃, h₄, h₅]
    simp only [e]
    refine ⟨k₁.trans read (k₂.trans read (k₃.trans read (k₄.trans read k₅))), ?_⟩
    have hp : (nodeValues read a₄)[p]? = some (bit.eval read * ofNat v) := by
      refine k₄ p _ ?_
      rw [v₃]
      simp only [ConstraintExpr.eval, k₂ b _ v₁, v₂, Option.getD_some]
    rw [v₅]
    simp only [ConstraintExpr.eval, hp, v₄, Option.getD_some, Factor.eval, Step.eval]
  | cell c =>
    rcases h₂ : emitCell c a₁ with ⟨i, a₂⟩
    obtain ⟨k₂, v₂⟩ := emits_at read (emitCell_emits read c) h₂
    rcases h₃ : node (.const 1) a₂ with ⟨o₁, a₃⟩
    obtain ⟨k₃, v₃⟩ := node_at read h₃
    rcases h₄ : node (.add i o₁) a₃ with ⟨st, a₄⟩
    obtain ⟨k₄, v₄⟩ := node_at read h₄
    rcases h₅ : node (.mul b st) a₄ with ⟨p, a₅⟩
    obtain ⟨k₅, v₅⟩ := node_at read h₅
    rcases h₆ : node (.const 1) a₅ with ⟨o, a₆⟩
    obtain ⟨k₆, v₆⟩ := node_at read h₆
    rcases h₇ : node (.add o p) a₆ with ⟨r, a₇⟩
    obtain ⟨k₇, v₇⟩ := node_at read h₇
    have e : emitFactor ⟨bit, .cell c⟩ a = (r, a₇) := by
      simp only [emitFactor, h₁, h₂, h₃, h₄, h₅, h₆, h₇]
    simp only [e]
    refine ⟨k₁.trans read (k₂.trans read (k₃.trans read (k₄.trans read
      (k₅.trans read (k₆.trans read k₇))))), ?_⟩
    have hs : (nodeValues read a₄)[st]? = some (c.eval read + 1) := by
      rw [v₄]
      simp only [ConstraintExpr.eval, k₃ i _ v₂, v₃, Option.getD_some]
    have hp : (nodeValues read a₆)[p]? = some (bit.eval read * (c.eval read + 1)) := by
      refine k₆ p _ ?_
      rw [v₅]
      simp only [ConstraintExpr.eval, k₄ b _ (k₃ b _ (k₂ b _ v₁)), hs, Option.getD_some]
    rw [v₇]
    simp only [ConstraintExpr.eval, hp, v₆, Option.getD_some, Factor.eval, Step.eval]

theorem emitLins_at : ∀ (ls : List Lin) {acc : ℕ} {a a' : Arena} {j : ℕ} {x : GF256},
    (nodeValues read a)[acc]? = some x → emitLins ls acc a = (j, a') →
      Keeps read a a' ∧ (nodeValues read a')[j]? = some (x * (ls.map (Lin.eval read)).prod)
  | [], _, a, _, _, _, hx, h => by
    simp only [emitLins, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨keeps_refl read a, ?_⟩
    rw [hx, List.map_nil, List.prod_nil, mul_one]
  | l :: ls, acc, a, a', j, x, hx, h => by
    rcases h₁ : emitLin l a with ⟨i, a₁⟩
    obtain ⟨k₁, v₁⟩ := emits_at read (emitLin_emits read l) h₁
    rcases h₂ : node (.mul acc i) a₁ with ⟨m, a₂⟩
    obtain ⟨k₂, v₂⟩ := node_at read h₂
    have hm : (nodeValues read a₂)[m]? = some (x * l.eval read) := by
      rw [v₂]
      simp only [ConstraintExpr.eval, k₁ acc x hx, v₁, Option.getD_some]
    have h' : emitLins ls m a₂ = (j, a') := by
      rw [← h]
      simp only [emitLins, h₁, h₂]
    obtain ⟨k₃, v₃⟩ := emitLins_at ls hm h'
    refine ⟨k₁.trans read (k₂.trans read k₃), ?_⟩
    rw [v₃, List.map_cons, List.prod_cons, mul_assoc]

theorem emitFactors_at : ∀ (fs : List Factor) {acc : ℕ} {a a' : Arena} {j : ℕ} {x : GF256},
    (nodeValues read a)[acc]? = some x → emitFactors fs acc a = (j, a') →
      Keeps read a a' ∧ (nodeValues read a')[j]? = some (x * (fs.map (Factor.eval read)).prod)
  | [], _, a, _, _, _, hx, h => by
    simp only [emitFactors, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨keeps_refl read a, ?_⟩
    rw [hx, List.map_nil, List.prod_nil, mul_one]
  | f :: fs, acc, a, a', j, x, hx, h => by
    rcases h₁ : emitFactor f a with ⟨i, a₁⟩
    obtain ⟨k₁, v₁⟩ := emits_at read (emitFactor_emits read f) h₁
    rcases h₂ : node (.mul acc i) a₁ with ⟨m, a₂⟩
    obtain ⟨k₂, v₂⟩ := node_at read h₂
    have hm : (nodeValues read a₂)[m]? = some (x * f.eval read) := by
      rw [v₂]
      simp only [ConstraintExpr.eval, k₁ acc x hx, v₁, Option.getD_some]
    have h' : emitFactors fs m a₂ = (j, a') := by
      rw [← h]
      simp only [emitFactors, h₁, h₂]
    obtain ⟨k₃, v₃⟩ := emitFactors_at fs hm h'
    refine ⟨k₁.trans read (k₂.trans read k₃), ?_⟩
    rw [v₃, List.map_cons, List.prod_cons, mul_assoc]

theorem emitProduct_emits (lins : List Lin) (factors : List Factor) :
    Emits read (emitProduct lins factors) ((Form.product lins factors).eval read) := by
  intro a
  rcases h₁ : node (.const 1) a with ⟨one, a₁⟩
  obtain ⟨k₁, v₁⟩ := node_at read h₁
  rcases h₂ : emitLins lins one a₁ with ⟨acc, a₂⟩
  obtain ⟨k₂, v₂⟩ := emitLins_at read lins v₁ h₂
  rcases h₃ : emitFactors factors acc a₂ with ⟨r, a₃⟩
  obtain ⟨k₃, v₃⟩ := emitFactors_at read factors v₂ h₃
  have e : emitProduct lins factors a = (r, a₃) := by simp only [emitProduct, h₁, h₂, h₃]
  simp only [e]
  refine ⟨k₁.trans read (k₂.trans read k₃), ?_⟩
  rw [v₃]
  simp only [ConstraintExpr.eval, one_mul, Form.eval]

theorem emitRoot_emits (r : Root) : Emits read (emitRoot r) (r.eval read) := by
  intro a
  obtain ⟨out, form⟩ := r
  rcases h₁ : emitLin out a with ⟨o, a₁⟩
  obtain ⟨k₁, v₁⟩ := emits_at read (emitLin_emits read out) h₁
  cases form with
  | linear =>
    have e : emitRoot ⟨out, .linear⟩ a = (o, a₁) := by simp only [emitRoot, h₁]
    simp only [e]
    refine ⟨k₁, ?_⟩
    rw [v₁]
    simp only [Root.eval, Form.eval, add_zero]
  | product lins factors =>
    rcases h₂ : emitProduct lins factors a₁ with ⟨p, a₂⟩
    obtain ⟨k₂, v₂⟩ := emits_at read (emitProduct_emits read lins factors) h₂
    rcases h₃ : node (.add o p) a₂ with ⟨t, a₃⟩
    obtain ⟨k₃, v₃⟩ := node_at read h₃
    have e : emitRoot ⟨out, .product lins factors⟩ a = (t, a₃) := by
      simp only [emitRoot, h₁, h₂, h₃]
    simp only [e]
    refine ⟨k₁.trans read (k₂.trans read k₃), ?_⟩
    rw [v₃]
    simp only [ConstraintExpr.eval, k₂ o _ v₁, v₂, Option.getD_some, Root.eval]
  | select gate on off =>
    rcases h₂ : emitCell gate a₁ with ⟨g, a₂⟩
    obtain ⟨k₂, v₂⟩ := emits_at read (emitCell_emits read gate) h₂
    rcases h₃ : emitLin on a₂ with ⟨n, a₃⟩
    obtain ⟨k₃, v₃⟩ := emits_at read (emitLin_emits read on) h₃
    rcases h₄ : emitLin off a₃ with ⟨f, a₄⟩
    obtain ⟨k₄, v₄⟩ := emits_at read (emitLin_emits read off) h₄
    rcases h₅ : node (.add n f) a₄ with ⟨s, a₅⟩
    obtain ⟨k₅, v₅⟩ := node_at read h₅
    rcases h₆ : node (.mul g s) a₅ with ⟨m, a₆⟩
    obtain ⟨k₆, v₆⟩ := node_at read h₆
    rcases h₇ : node (.add o m) a₆ with ⟨t, a₇⟩
    obtain ⟨k₇, v₇⟩ := node_at read h₇
    rcases h₈ : node (.add t f) a₇ with ⟨u, a₈⟩
    obtain ⟨k₈, v₈⟩ := node_at read h₈
    have e : emitRoot ⟨out, .select gate on off⟩ a = (u, a₈) := by
      simp only [emitRoot, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
    simp only [e]
    refine ⟨k₁.trans read (k₂.trans read (k₃.trans read (k₄.trans read
      (k₅.trans read (k₆.trans read (k₇.trans read k₈)))))), ?_⟩
    have hs : (nodeValues read a₅)[s]? = some (on.eval read + off.eval read) := by
      rw [v₅]
      simp only [ConstraintExpr.eval, k₄ n _ v₃, v₄, Option.getD_some]
    have hm : (nodeValues read a₆)[m]? =
        some (gate.eval read * (on.eval read + off.eval read)) := by
      rw [v₆]
      simp only [ConstraintExpr.eval, k₅ g _ (k₄ g _ (k₃ g _ v₂)), hs, Option.getD_some]
    have ht : (nodeValues read a₇)[t]? =
        some (out.eval read + gate.eval read * (on.eval read + off.eval read)) := by
      rw [v₇]
      simp only [ConstraintExpr.eval, k₆ o _ (k₅ o _ (k₄ o _ (k₃ o _ (k₂ o _ v₁)))), hm,
        Option.getD_some]
    rw [v₈]
    simp only [ConstraintExpr.eval, ht, k₇ f _ (k₆ f _ (k₅ f _ v₄)), Option.getD_some,
      Root.eval, Form.eval, add_assoc]

theorem emitRoots_emitsAll (rs : List Root) :
    EmitsAll read (emitRoots rs) (rs.map (Root.eval read)) := by
  induction rs with
  | nil => exact fun a => ⟨keeps_refl read a, .nil⟩
  | cons r rs ih =>
    intro a
    rcases h₁ : emitRoot r a with ⟨i, a₁⟩
    obtain ⟨k₁, v₁⟩ := emits_at read (emitRoot_emits read r) h₁
    rcases h₂ : emitRoots rs a₁ with ⟨is, a₂⟩
    obtain ⟨k₂, v₂⟩ := ih a₁
    simp only [h₂] at k₂ v₂
    have e : emitRoots (r :: rs) a = (i :: is, a₂) := by simp only [emitRoots, h₁, h₂]
    simp only [e]
    exact ⟨k₁.trans read k₂, .cons (k₂ i _ v₁) v₂⟩

/-- Each root of the arena `emit` builds has the value of its root of the plan. -/
theorem emit_values (roots : List Root) :
    List.Forall₂ (fun i v => (nodeValues read (emit roots).arena)[i]? = some v)
      (emit roots).roots (roots.map (Root.eval read)) := by
  rcases h : emitRoots roots #[] with ⟨is, a⟩
  have e : emit roots = ⟨a, is⟩ := by simp only [emit, h]
  have hv := (emitRoots_emitsAll read roots #[]).2
  simp only [h] at hv
  simp only [e]
  exact hv

/-- `emit`'s arena holds on any trace exactly when every root of the plan vanishes on every row. -/
theorem holds_emit (roots : List Root) (T : ℕ → ℕ → GF256) (height : ℕ) :
    (emit roots).Holds T height ↔
      ∀ r < height, ∀ root ∈ roots, root.eval (ProgramCell.read T height r) = 0 :=
  forall_congr' fun r => imp_congr_right fun _ =>
    (forall_getD_zero (emit_values (ProgramCell.read T height r) roots)).trans
      List.forall_mem_map

end HekateGadgets.Modmul
