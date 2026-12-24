-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import HekateGadgets.IntArith.Packing
public import HekateGadgets.Modmul.Arena
public import HekateGadgets.Modmul.Layout

/-!
# What the builders force

To prove that the table multiplies, the roots of its plan must become equations
on the cells of one row. Every builder of the plan pushes roots, and the lemmas below
give, builder by builder, the equation their vanishing imposes on the cells that
builder returns. For calls of one row they end with the equations of every column
and of every bit of the borrow chain, and for calls of several rows with those of each row
and of the roots that link it to the next, from which X·Y = M·Q + R and R < M follow.
-/

@[expose] public section

namespace HekateGadgets.Modmul

open Hekate Coords IntArith

/-! ## States -/

/-- `s'` keeps the roots of `s` and grows its circuit. -/
def State.Le (s s' : State) : Prop := s.roots <+: s'.roots ∧ Circ.Grows s.circ s'.circ

theorem State.Le.refl (s : State) : s.Le s := ⟨List.prefix_refl _, .refl _⟩

theorem State.Le.trans {a b c : State} (h₁ : a.Le b) (h₂ : b.Le c) : a.Le c :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem le_push (r : Root) (s : State) : s.Le (s.push r) :=
  ⟨List.prefix_append _ _, .refl _⟩

theorem le_fresh (s : State) : s.Le (fresh s).2 :=
  ⟨List.prefix_refl _, (Circ.Grows.refl _).columns 1 .b128⟩

theorem mapState_le {α β : Type} (f : α → State → β × State)
    (hf : ∀ a (s : State), s.Le (f a s).2) :
    ∀ (as : List α) (s : State), s.Le (mapState f as s).2
  | [], s => .refl s
  | a :: as, s => (hf a s).trans (mapState_le f hf as (f a s).2)

theorem foldl_le {α : Type} (step : State → α → State)
    (hstep : ∀ (s : State) a, s.Le (step s a)) :
    ∀ (as : List α) (s : State), s.Le (as.foldl step s)
  | [], s => .refl s
  | a :: as, s => (hstep s a).trans (foldl_le step hstep as (step s a))

theorem mapState_spec {α β : Type} (f : α → State → β × State)
    (P : α → β → State → State → Prop)
    (hf : ∀ a (s : State), s.Le (f a s).2 ∧ P a (f a s).1 s (f a s).2) :
    ∀ (as : List α) (s : State), (mapState f as s).1.length = as.length ∧
      ∀ (i : ℕ) a, as[i]? = some a → ∃ b s₀ s₁, (mapState f as s).1[i]? = some b ∧ s.Le s₀ ∧
        s₁.Le (mapState f as s).2 ∧ P a b s₀ s₁
  | [], s => ⟨rfl, fun i a h => by simp at h⟩
  | a :: as, s => by
    obtain ⟨hlen, hrest⟩ := mapState_spec f P hf as (f a s).2
    have hle := mapState_le f (fun a s => (hf a s).1) as (f a s).2
    refine ⟨by simp [mapState, hlen], fun i b hb => ?_⟩
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      exact ⟨(f a s).1, s, (f a s).2, rfl, .refl s, hle, (hf a s).2⟩
    · simp only [List.getElem?_cons_succ] at hb
      obtain ⟨c, s₀, s₁, hc, h₀, h₁, hP⟩ := hrest i b hb
      exact ⟨c, s₀, s₁, by simpa [mapState] using hc, (hf a s).1.trans h₀, by simpa [mapState]
        using h₁, hP⟩

theorem foldl_spec {α : Type} (step : State → α → State) (P : α → State → State → Prop)
    (hstep : ∀ (s : State) a, s.Le (step s a) ∧ P a s (step s a)) :
    ∀ (as : List α) (s : State), ∀ a ∈ as, ∃ s₀, s.Le s₀ ∧
      (step s₀ a).Le (as.foldl step s) ∧ P a s₀ (step s₀ a)
  | [], _, a, ha => by simp at ha
  | b :: as, s, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨s, .refl s, foldl_le step (fun s a => (hstep s a).1) as (step s a), (hstep s a).2⟩
    · obtain ⟨s₀, h₀, h₁, hP⟩ := foldl_spec step P hstep as (step s b) a ha
      exact ⟨s₀, (hstep s b).1.trans h₀, h₁, hP⟩

/-! ## Values -/

variable (read : ProgramCell → GF256)

/-- Every root of `roots` vanishes on the row `read` reads. -/
def Vanish (roots : List Root) : Prop := ∀ r ∈ roots, r.eval read = 0

theorem Vanish.of_le {s s' : State} (h : s.Le s') (hv : Vanish read s'.roots) :
    Vanish read s.roots :=
  fun r hr => hv r (h.1.subset hr)

/-- The item's value, its form's or its factor's. -/
noncomputable def Item.eval : Item → GF256
  | .lin l => l.eval read
  | .factor f => f.eval read

/-- The affine form each chain's product must equal, from the carry's cells or as given. -/
def Out.lin (k : Consts) : Out → Lin
  | .coords start => Lin.coords start k.basis
  | .check l => l

theorem width_gf256 : Coords.width GF256 = 256 := rfl

theorem ofNat_zero : (ofNat 0 : GF256) = 0 := by
  rw [← toNat_zero (K := GF256), ofNat_toNat]

theorem ofNat_one : (ofNat 1 : GF256) = 1 := by
  rw [← ColumnType.toNat_one, ofNat_toNat]

theorem ofNat_xor {x y : ℕ} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    (ofNat (x ^^^ y) : GF256) = ofNat x + ofNat y := by
  apply toNat_injective
  rw [toNat_add, toNat_ofNat (x ^^^ y) (by rw [width_gf256]; exact Nat.xor_lt_two_pow hx hy),
    toNat_ofNat x (by rw [width_gf256]; exact hx), toNat_ofNat y (by rw [width_gf256]; exact hy)]

theorem Lin.eval_cell (c : Cell) : (Lin.cell c).eval read = c.eval read := by
  simp [Lin.eval, Lin.cell, ofNat_one, ofNat_zero]

theorem Lin.eval_const (v : ℕ) : (Lin.const v).eval read = ofNat v := by
  simp [Lin.eval, Lin.const]

theorem Lin.eval_zero : Lin.zero.eval read = 0 := by
  simp [Lin.eval, Lin.zero, ofNat_zero]

theorem Lin.eval_plus {a b : Lin} (ha : a.constant < 2 ^ 256) (hb : b.constant < 2 ^ 256) :
    (a.plus b).eval read = a.eval read + b.eval read := by
  simp only [Lin.eval, Lin.plus, List.map_append, List.sum_append, ofNat_xor ha hb]
  rw [add_add_add_comm]

theorem Form.eval_product (lins : List Lin) (factors : List Factor) :
    (Form.product lins factors).eval read =
      (lins.map (Lin.eval read)).prod * (factors.map (Factor.eval read)).prod := rfl

theorem Form.eval_single (l : Lin) : (Form.product [l] []).eval read = l.eval read := by
  simp [Form.eval]

/-! ## Roots -/

theorem push_vanish {r : Root} {s : State} (h : Vanish read (s.push r).roots) :
    r.eval read = 0 ∧ Vanish read s.roots :=
  ⟨h r (List.mem_append_right _ (List.mem_singleton_self r)),
    fun r' hr' => h r' (List.mem_append_left _ hr')⟩

theorem product_eq {out : Lin} {lins : List Lin} {factors : List Factor} {s : State}
    (h : Vanish read (product out lins factors s).roots) :
    out.eval read = (Form.product lins factors).eval read :=
  eq_of_add_eq_zero (push_vanish read h).1

theorem select_eq {out gate : Cell} {on off : Lin} {s : State}
    (h : Vanish read (select out gate on off s).roots) :
    out.eval read = gate.eval read * (on.eval read + off.eval read) + off.eval read := by
  have := eq_of_add_eq_zero (push_vanish read h).1
  rwa [Lin.eval_cell] at this

theorem place_eval (item : Item) (lins : List Lin) (factors : List Factor) :
    (Form.product (place item lins factors).1 (place item lins factors).2).eval read =
      (Form.product lins factors).eval read * item.eval read := by
  cases item <;> simp [place, Form.eval, Item.eval, List.prod_append, mul_assoc, mul_comm,
    mul_left_comm]

theorem foldItems_spec (budget : ℕ) :
    ∀ (items : List Item) (lins : List Lin) (factors : List Factor) (used : ℕ) (s : State),
      s.Le (foldItems budget items lins factors used s).2 ∧
        (Vanish read (foldItems budget items lins factors used s).2.roots →
          (Form.product (foldItems budget items lins factors used s).1.1
              (foldItems budget items lins factors used s).1.2).eval read =
            (Form.product lins factors).eval read * (items.map (Item.eval read)).prod)
  | [], lins, factors, used, s => ⟨.refl s, fun _ => by simp [foldItems]⟩
  | item :: items, lins, factors, used, s => by
    by_cases hb : budget < used + item.degree
    · rcases h₁ : fresh s with ⟨cell, s₁⟩
      rcases h₂ : place item [Lin.cell cell] [] with ⟨lins₂, factors₂⟩
      have e : foldItems budget (item :: items) lins factors used s = foldItems budget items
          lins₂ factors₂ (1 + item.degree) (product (Lin.cell cell) lins factors s₁) := by
        simp only [foldItems, hb, ↓reduceIte, h₁, h₂]
      have hp := place_eval read item [Lin.cell cell] []
      rw [h₂] at hp
      have hle₁ : s.Le s₁ := by
        have := le_fresh s
        rwa [h₁] at this
      obtain ⟨hle, hval⟩ := foldItems_spec budget items lins₂ factors₂ (1 + item.degree)
        (product (Lin.cell cell) lins factors s₁)
      rw [e]
      refine ⟨hle₁.trans ((le_push _ _).trans hle), fun hv => ?_⟩
      have hcell := product_eq read (Vanish.of_le read hle hv)
      rw [hval hv, hp, Form.eval_single, hcell, List.map_cons, List.prod_cons, mul_assoc]
    · rcases h₂ : place item lins factors with ⟨lins₂, factors₂⟩
      have e : foldItems budget (item :: items) lins factors used s =
          foldItems budget items lins₂ factors₂ (used + item.degree) s := by
        simp only [foldItems, hb, ↓reduceIte, h₂]
      have hp := place_eval read item lins factors
      rw [h₂] at hp
      obtain ⟨hle, hval⟩ := foldItems_spec budget items lins₂ factors₂ (used + item.degree) s
      rw [e]
      refine ⟨hle, fun hv => ?_⟩
      rw [hval hv, hp, List.map_cons, List.prod_cons, mul_assoc]

theorem fold_spec (g : Geometry) (head : List Lin) (items : List Item) (s : State) :
    s.Le (fold g head items s).2 ∧
      (Vanish read (fold g head items s).2.roots →
        (Form.product (fold g head items s).1.1 (fold g head items s).1.2).eval read =
          (head.map (Lin.eval read)).prod * (items.map (Item.eval read)).prod) := by
  obtain ⟨hle, hval⟩ := foldItems_spec read g.degree items head [] (head.map Lin.degree).sum s
  refine ⟨hle, fun hv => ?_⟩
  rw [fold, hval hv, Form.eval_product, List.map_nil, List.prod_nil, mul_one]

theorem chainCell_spec (g : Geometry) (head : List Lin) (items : List Item) (s : State) :
    s.Le (chainCell g head items s).2 ∧
      (Vanish read (chainCell g head items s).2.roots →
        (chainCell g head items s).1.eval read =
          (head.map (Lin.eval read)).prod * (items.map (Item.eval read)).prod) := by
  obtain ⟨hle, hval⟩ := fold_spec read g head items s
  rcases h₁ : fold g head items s with ⟨⟨lins, factors⟩, s₁⟩
  rcases h₂ : fresh s₁ with ⟨cell, s₂⟩
  have e : chainCell g head items s = (cell, product (Lin.cell cell) lins factors s₂) := by
    simp only [chainCell, h₁, h₂]
  have hle₂ : s₁.Le s₂ := by
    have := le_fresh s₁
    rwa [h₂] at this
  rw [h₁] at hle hval
  rw [e]
  refine ⟨hle.trans (hle₂.trans (le_push _ _)), fun hv => ?_⟩
  have hcell := product_eq read hv
  rw [Lin.eval_cell] at hcell
  rw [hcell, hval (Vanish.of_le read (hle₂.trans (le_push _ _)) hv)]

theorem chain_spec (g : Geometry) (k : Consts) (head : List Lin) (items : List Item) (out : Out)
    (s : State) :
    s.Le (chain g k head items out s) ∧
      (Vanish read (chain g k head items out s).roots →
        (out.lin k).eval read =
          (head.map (Lin.eval read)).prod * (items.map (Item.eval read)).prod) := by
  obtain ⟨hle, hval⟩ := fold_spec read g head items s
  rcases h₁ : fold g head items s with ⟨⟨lins, factors⟩, s₁⟩
  have e : chain g k head items out s = product (out.lin k) lins factors s₁ := by
    cases out <;> simp only [chain, h₁, Out.lin]
  rw [h₁] at hle hval
  rw [e]
  refine ⟨hle.trans (le_push _ _), fun hv => ?_⟩
  rw [product_eq read hv, hval (Vanish.of_le read (le_push _ _) hv)]

theorem squares_spec : ∀ (n : ℕ) (prev : Cell) (s : State),
    s.Le (squares n prev s).2 ∧
      (Vanish read (squares n prev s).2.roots →
        (squares n prev s).1.map (Cell.eval read) =
          (List.range n).map fun i => prev.eval read ^ 2 ^ (i + 1))
  | 0, _, s => ⟨.refl s, fun _ => rfl⟩
  | n + 1, prev, s => by
    rcases h₁ : fresh s with ⟨cell, s₁⟩
    have hle₁ : s.Le s₁ := by
      have := le_fresh s
      rwa [h₁] at this
    obtain ⟨hle, hval⟩ := squares_spec n cell
      (product (Lin.cell cell) [Lin.cell prev, Lin.cell prev] [] s₁)
    rcases h₂ : squares n cell (product (Lin.cell cell) [Lin.cell prev, Lin.cell prev] [] s₁)
      with ⟨rest, s₂⟩
    rw [h₂] at hle hval
    have e : squares (n + 1) prev s = (cell :: rest, s₂) := by
      simp only [squares, h₁, h₂]
    rw [e]
    refine ⟨hle₁.trans ((le_push _ _).trans hle), fun hv => ?_⟩
    have hcell := product_eq read (Vanish.of_le read hle hv)
    simp only [Lin.eval_cell, Form.eval_product, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] at hcell
    rw [List.map_cons, hval hv, List.range_succ_eq_map, List.map_cons, List.map_map, hcell]
    congr 1
    · rw [zero_add, pow_one, pow_two]
    · refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, ← pow_two, ← pow_mul]
      congr 1
      rw [pow_succ 2 (i + 1), Nat.mul_comm]

/-- The factor that raises `base` to the bit `bit`, `1 + bit · (base + 1)`. -/
def bitFactor (bit : Cell) (base : ℕ) : Item := .factor ⟨bit, .const (base ^^^ 1)⟩

theorem frobeniusChain_spec (g : Geometry) (hd : 0 < g.digit) (bits : List Cell)
    (bases : List ℕ) (s : State) :
    s.Le (frobeniusChain g bits bases s).2 ∧
      (Vanish read (frobeniusChain g bits bases s).2.roots →
        (frobeniusChain g bits bases s).1.map (Cell.eval read) =
          (List.range g.digit).map fun i =>
            (((bits.zip bases).map fun (b, base) => bitFactor b base).map
              (Item.eval read)).prod ^ 2 ^ i) := by
  have hitems : ((bits.zip bases).map fun (bit, base) =>
      Item.factor ⟨bit, .const (base ^^^ 1)⟩) =
      (bits.zip bases).map fun (b, base) => bitFactor b base := rfl
  obtain ⟨hle₁, hval₁⟩ := chainCell_spec read g [] ((bits.zip bases).map fun (b, base) =>
    bitFactor b base) s
  rcases h₁ : chainCell g [] ((bits.zip bases).map fun (b, base) => bitFactor b base) s
    with ⟨first, s₁⟩
  obtain ⟨hle₂, hval₂⟩ := squares_spec read (g.digit - 1) first s₁
  rcases h₂ : squares (g.digit - 1) first s₁ with ⟨rest, s₂⟩
  rw [h₁] at hle₁ hval₁
  rw [h₂] at hle₂ hval₂
  have e : frobeniusChain g bits bases s = (first :: rest, s₂) := by
    simp only [frobeniusChain, hitems, h₁, h₂]
  rw [e]
  refine ⟨hle₁.trans hle₂, fun hv => ?_⟩
  obtain ⟨d, hdg⟩ : ∃ d, g.digit = d + 1 := ⟨g.digit - 1, by omega⟩
  rw [List.map_cons, hval₂ hv, hval₁ (Vanish.of_le read hle₂ hv), hdg, List.range_succ_eq_map,
    List.map_cons, List.map_map, show d + 1 - 1 = d by omega]
  simp only [List.map_nil, List.prod_nil, one_mul, pow_zero, pow_one, Function.comp_def,
    List.map_map, Nat.succ_eq_add_one]

theorem carry_spec (g : Geometry) (k : Consts) (w : Words) (offset : ℕ) (s : State) :
    (carry g k w offset s).1 = s.circ.numVirtual ∧ s.Le (carry g k w offset s).2 ∧
      Circ.Grows (s.circ.columns g.coords g.coordType).2 (carry g k w offset s).2.circ ∧
      (Vanish read (carry g k w offset s).2.roots →
        (Lin.coords s.circ.numVirtual k.basis).eval read =
          (((List.range g.carryBits).map fun t =>
            bitFactor (here (w.bit (offset + t))) (pow2.getD t 0)).map (Item.eval read)).prod) := by
  have hitems : ((List.range g.carryBits).map fun t =>
      Item.factor ⟨here (w.bit (offset + t)), .const (pow2.getD t 0 ^^^ 1)⟩) =
      (List.range g.carryBits).map fun t => bitFactor (here (w.bit (offset + t))) (pow2.getD t 0) :=
    rfl
  obtain ⟨hle, hval⟩ := chain_spec read g k [] ((List.range g.carryBits).map fun t =>
    bitFactor (here (w.bit (offset + t))) (pow2.getD t 0)) (.coords s.circ.numVirtual)
    { s with circ := (s.circ.columns g.coords g.coordType).2 }
  refine ⟨rfl, ?_, hle.2, fun hv => ?_⟩
  · exact ⟨hle.1, ((Circ.Grows.refl _).columns g.coords g.coordType).trans hle.2⟩
  · have := hval hv
    simp only [Out.lin, List.map_nil, List.prod_nil, one_mul] at this
    exact this

theorem le_spare (w : Words) (used : ℕ) (s : State) : s.Le (spare w used s) :=
  foldl_le _ (fun _ _ => le_push _ _) _ s

theorem le_pin (gate : Lin) (words : List Lin) (s : State) : s.Le (pin gate words s) :=
  foldl_le _ (fun _ _ => le_push _ _) _ s

/-! ## Calls of one row -/

/-- The first phase of `single`, the powers (G^xᵢ)^(2^s) of x's limbs that y's bits select. -/
def singleFrobs (g : Geometry) (c : SingleCols) (s : State) : List (List Cell) × State :=
  mapState (fun i s =>
    frobeniusChain g ((List.range (g.limbBits i)).map fun t => here (c.x.bit (g.limb * i + t)))
      pow2 s) (List.range g.limbs) s

/-- The second phase of `single`, the cells of each carry between two columns of the product. -/
def singleGammas (g : Geometry) (k : Consts) (c : SingleCols) (s : State) :
    List (Option ℕ) × State :=
  mapState (fun col s =>
    if col = 0 ∨ col = g.columns then (none, s)
    else
      let (start, s) := carry g k c.carry ((col - 1) * g.carryBits) s
      (some start, s)) (List.range (g.columns + 1)) s

/-- The roots `single` pushes for column `col`, from its carry in to its carry out. -/
def singleChain (g : Geometry) (k : Consts) (c : SingleCols) (frob : List (List Cell))
    (gammas : List (Option ℕ)) (s : State) (col : ℕ) : State :=
  chain g k [(gamma k (gammas.getD col none)).scaled k.kappa] (singleItems g k c frob col)
    (.check (frobGamma k (gammas.getD (col + 1) none))) s

/-- The state `single` reaches once it has pushed every column's chain. -/
def singleColumns (g : Geometry) (k : Consts) (c : SingleCols) (s : State) : State :=
  (List.range g.columns).foldl (singleChain g k c (singleFrobs g c s).1
    (singleGammas g k c (singleFrobs g c s).2).1) (singleGammas g k c (singleFrobs g c s).2).2

theorem single_eq (g : Geometry) (k : Consts) (c : SingleCols) (s : State) :
    single g k c s = pin ((Lin.const 1).plus (Lin.cell (here c.emit.col)))
      ((c.x.cols ++ c.y.cols).map fun col => Lin.cell (here col)) (match c.reduction with
      | some red => spare red.borrow (g.width - 1) (spare c.carry
          ((g.columns - 1) * g.carryBits) (spare red.q g.qBits ((List.range g.width).foldl
            (fun s t => singleBorrow g c.r red.borrow t s) (singleColumns g k c s))))
      | none => spare c.carry ((g.columns - 1) * g.carryBits) (singleColumns g k c s)) := rfl

theorem singleFrobs_spec (g : Geometry) (hd : 0 < g.digit) (c : SingleCols) (s : State) :
    s.Le (singleFrobs g c s).2 ∧ (singleFrobs g c s).1.length = g.limbs ∧
      ∀ i < g.limbs, ∃ (cells : List Cell) (s₁ : State), (singleFrobs g c s).1[i]? = some cells ∧
        s₁.Le (singleFrobs g c s).2 ∧ (Vanish read s₁.roots →
          cells.map (Cell.eval read) = (List.range g.digit).map fun e =>
            ((((List.range (g.limbBits i)).map fun t => here (c.x.bit (g.limb * i + t))).zip
              pow2).map fun p => (bitFactor p.1 p.2).eval read).prod ^ 2 ^ e) := by
  have hle : ∀ i (s : State), s.Le (frobeniusChain g ((List.range (g.limbBits i)).map fun t =>
      here (c.x.bit (g.limb * i + t))) pow2 s).2 :=
    fun i s => (frobeniusChain_spec read g hd _ _ s).1
  obtain ⟨hlen, hall⟩ := mapState_spec _ (fun i cells _ s₁ => Vanish read s₁.roots →
    cells.map (Cell.eval read) = (List.range g.digit).map fun e =>
      ((((List.range (g.limbBits i)).map fun t => here (c.x.bit (g.limb * i + t))).zip
        pow2).map fun p => (bitFactor p.1 p.2).eval read).prod ^ 2 ^ e)
    (fun i s => ⟨hle i s, fun hv => by
      rw [(frobeniusChain_spec read g hd _ _ s).2 hv, List.map_map]
      rfl⟩) (List.range g.limbs) s
  refine ⟨mapState_le _ hle _ s, by rw [singleFrobs, hlen, List.length_range], fun i hi => ?_⟩
  obtain ⟨cells, s₀, s₁, hc, -, h₁, hP⟩ := hall i i (List.getElem?_range hi)
  exact ⟨cells, s₁, hc, h₁, hP⟩

/-- The carry into column `col` as the product of its bit factors, G raised to the carry. -/
noncomputable def carryProduct (g : Geometry) (c : SingleCols) (col : ℕ) : GF256 :=
  (((List.range g.carryBits).map fun t =>
    bitFactor (here (c.carry.bit ((col - 1) * g.carryBits + t))) (pow2.getD t 0)).map
      (Item.eval read)).prod

theorem singleGammas_spec (g : Geometry) (k : Consts) (c : SingleCols) (s : State) :
    s.Le (singleGammas g k c s).2 ∧ (singleGammas g k c s).1.length = g.columns + 1 ∧
      ∀ col < g.columns + 1, ∃ (γ : Option ℕ) (s₀ s₁ : State),
        (singleGammas g k c s).1[col]? = some γ ∧ s.Le s₀ ∧ s₁.Le (singleGammas g k c s).2 ∧
        ((col = 0 ∨ col = g.columns) → γ = none) ∧
        (¬(col = 0 ∨ col = g.columns) → γ = some s₀.circ.numVirtual ∧
          Circ.Grows (s₀.circ.columns g.coords g.coordType).2 s₁.circ ∧
          (Vanish read s₁.roots →
            (Lin.coords s₀.circ.numVirtual k.basis).eval read = carryProduct read g c col)) := by
  let f : ℕ → State → Option ℕ × State := fun col s =>
    if col = 0 ∨ col = g.columns then (none, s)
    else
      let (start, s) := carry g k c.carry ((col - 1) * g.carryBits) s
      (some start, s)
  have hf : ∀ col (s : State), s.Le (f col s).2 ∧
      ((col = 0 ∨ col = g.columns) → (f col s).1 = none) ∧
      (¬(col = 0 ∨ col = g.columns) → (f col s).1 = some s.circ.numVirtual ∧
        Circ.Grows (s.circ.columns g.coords g.coordType).2 (f col s).2.circ ∧
        (Vanish read (f col s).2.roots →
          (Lin.coords s.circ.numVirtual k.basis).eval read = carryProduct read g c col)) := by
    intro col s
    by_cases hc : col = 0 ∨ col = g.columns
    · simp only [f, hc, ↓reduceIte, not_true_eq_false, IsEmpty.forall_iff, and_true]
      exact ⟨.refl s, fun _ => trivial⟩
    · obtain ⟨hst, hle, hgrow, hval⟩ := carry_spec read g k c.carry ((col - 1) * g.carryBits) s
      have e : f col s = (some (carry g k c.carry ((col - 1) * g.carryBits) s).1,
          (carry g k c.carry ((col - 1) * g.carryBits) s).2) := by
        simp only [f, hc, ↓reduceIte]
      rw [e]
      exact ⟨hle, fun h => absurd h hc, fun _ => ⟨by rw [hst], hgrow, hval⟩⟩
  obtain ⟨hlen, hall⟩ := mapState_spec f (fun col γ s₀ s₁ =>
    ((col = 0 ∨ col = g.columns) → γ = none) ∧
    (¬(col = 0 ∨ col = g.columns) → γ = some s₀.circ.numVirtual ∧
      Circ.Grows (s₀.circ.columns g.coords g.coordType).2 s₁.circ ∧
      (Vanish read s₁.roots →
        (Lin.coords s₀.circ.numVirtual k.basis).eval read = carryProduct read g c col)))
    (fun col s => ⟨(hf col s).1, (hf col s).2⟩) (List.range (g.columns + 1)) s
  refine ⟨mapState_le f (fun col s => (hf col s).1) _ s, by rw [singleGammas, hlen,
    List.length_range], fun col hcol => ?_⟩
  obtain ⟨γ, s₀, s₁, hγ, h₀, h₁, hP⟩ := hall col col (List.getElem?_range hcol)
  exact ⟨γ, s₀, s₁, hγ, h₀, h₁, hP⟩

theorem singleChains_spec (g : Geometry) (k : Consts) (c : SingleCols) (frob : List (List Cell))
    (gammas : List (Option ℕ)) (s : State) :
    s.Le ((List.range g.columns).foldl (singleChain g k c frob gammas) s) ∧
      ∀ col < g.columns, ∃ s₁ : State,
        s₁.Le ((List.range g.columns).foldl (singleChain g k c frob gammas) s) ∧
        (Vanish read s₁.roots → (frobGamma k (gammas.getD (col + 1) none)).eval read =
          ((gamma k (gammas.getD col none)).scaled k.kappa).eval read *
            ((singleItems g k c frob col).map (Item.eval read)).prod) := by
  have hstep : ∀ (s : State) col, s.Le (singleChain g k c frob gammas s col) ∧
      (Vanish read (singleChain g k c frob gammas s col).roots →
        (frobGamma k (gammas.getD (col + 1) none)).eval read =
          ((gamma k (gammas.getD col none)).scaled k.kappa).eval read *
            ((singleItems g k c frob col).map (Item.eval read)).prod) := by
    intro s col
    obtain ⟨hle, hval⟩ := chain_spec read g k [(gamma k (gammas.getD col none)).scaled k.kappa]
      (singleItems g k c frob col) (.check (frobGamma k (gammas.getD (col + 1) none))) s
    refine ⟨hle, fun hv => ?_⟩
    have := hval hv
    simpa [Out.lin] using this
  refine ⟨foldl_le _ (fun s col => (hstep s col).1) _ s, fun col hcol => ?_⟩
  obtain ⟨s₀, -, h₁, hP⟩ := foldl_spec (singleChain g k c frob gammas)
    (fun col _ s₁ => Vanish read s₁.roots → (frobGamma k (gammas.getD (col + 1) none)).eval read =
      ((gamma k (gammas.getD col none)).scaled k.kappa).eval read *
        ((singleItems g k c frob col).map (Item.eval read)).prod)
    hstep (List.range g.columns) s col (List.mem_range.mpr hcol)
  exact ⟨_, h₁, hP⟩

/-- The equation of bit `t` of the borrow chain, which subtracts r from M − 1. -/
def SingleBorrowEq (g : Geometry) (r borrow : Words) (t : ℕ) : Prop :=
  let a := (g.rMax.getD (t / 32) 0).testBit (t % 32)
  let carryIn := if t = 0 then Lin.zero else Lin.cell (here (borrow.bit (t - 1)))
  let carryOut := if t + 1 < g.width then Lin.cell (here (borrow.bit t)) else Lin.zero
  (carryOut.plus carryIn).eval read =
    ((Lin.const (if a then 0 else 1)).plus carryIn).eval read *
      ((Lin.cell (here (r.bit t))).plus carryIn).eval read

theorem singleBorrows_spec (g : Geometry) (r borrow : Words) (s : State) :
    s.Le ((List.range g.width).foldl (fun s t => singleBorrow g r borrow t s) s) ∧
      ∀ t < g.width, ∃ s₁ : State,
        s₁.Le ((List.range g.width).foldl (fun s t => singleBorrow g r borrow t s) s) ∧
        (Vanish read s₁.roots → SingleBorrowEq read g r borrow t) := by
  have hstep : ∀ (s : State) t, s.Le (singleBorrow g r borrow t s) ∧
      (Vanish read (singleBorrow g r borrow t s).roots → SingleBorrowEq read g r borrow t) := by
    intro s t
    refine ⟨le_push _ _, fun hv => ?_⟩
    have := product_eq read hv
    simpa [SingleBorrowEq, Form.eval_product] using this
  refine ⟨foldl_le _ (fun s t => (hstep s t).1) _ s, fun t ht => ?_⟩
  obtain ⟨s₀, -, h₁, hP⟩ := foldl_spec (fun s t => singleBorrow g r borrow t s)
    (fun t _ s₁ => Vanish read s₁.roots → SingleBorrowEq read g r borrow t) hstep
    (List.range g.width) s t (List.mem_range.mpr ht)
  exact ⟨_, h₁, hP⟩

theorem singleColumns_le (g : Geometry) (k : Consts) (c : SingleCols) (s : State) :
    (singleColumns g k c s).Le (single g k c s) := by
  rw [single_eq]
  refine State.Le.trans ?_ (le_pin _ _ _)
  cases c.reduction with
  | some red =>
    exact (singleBorrows_spec (fun _ => 0) g c.r red.borrow _).1.trans ((le_spare _ _ _).trans
      ((le_spare _ _ _).trans (le_spare _ _ _)))
  | none => exact le_spare _ _ _

theorem le_single (g : Geometry) (hd : 0 < g.digit) (k : Consts) (c : SingleCols) (s : State) :
    s.Le (single g k c s) :=
  (singleFrobs_spec (fun _ => 0) g hd c s).1.trans
    ((singleGammas_spec (fun _ => 0) g k c _).1.trans
      ((singleChains_spec (fun _ => 0) g k c _ _ _).1.trans (singleColumns_le g k c s)))

/-! ## Calls of several rows -/

/-- The first phase of `systolic`, the input columns for partial products and carries. -/
def systolicOpen (g : Geometry) (s : State) : (ℕ × ℕ × ℕ × ℕ) × State :=
  let carried := g.slots - g.limbDigits
  let (uIn, circ) := s.circ.columns carried .b128
  let (tIn, circ) := circ.columns carried .b128
  let (ownIn, circ) := circ.columns 1 .b128
  let (tailIn, circ) := circ.columns 1 .b128
  ((uIn, tIn, ownIn, tailIn), { s with circ := circ })

/-- The second phase of `systolic`, the powers (G^xₖ)^(2^s) and (G^−Mₖ)^(2^s) of the row's limbs. -/
def systolicFrobs (g : Geometry) (c : SystolicCols) (s : State) :
    (List Cell × List Cell) × State :=
  let (f, s) := frobeniusChain g ((List.range g.limb).map fun t => here (c.x.bit t)) pow2 s
  let (h, s) := frobeniusChain g ((List.range g.limb).map fun t => here (c.m.bit t)) npow2 s
  ((f, h), s)

/-- The third phase of `systolic`, the cells of the carries of the row's own and tail chains. -/
def systolicCarries (g : Geometry) (k : Consts) (c : SystolicCols) (s : State) :
    (List ℕ × List ℕ) × State :=
  let (own, s) := mapState (fun u s => carry g k c.carry (u * g.carryBits) s)
    (List.range g.limbDigits) s
  let (tail, s) := mapState (fun p s => carry g k c.carry ((g.limbDigits + p) * g.carryBits) s)
    (List.range g.limbDigits) s
  ((own, tail), s)

/-- Partial product of slot `j + g.limbDigits`, input `j` of the next row, zero past the slots. -/
def systolicProduced (g : Geometry) (uOut : List (Option Cell)) (j : ℕ) : Lin :=
  match uOut.getD (j + g.limbDigits) none with
  | some cell => Lin.cell cell
  | none => Lin.zero

/-- The last phase of `systolic`, the tail and borrow chains and the roots that link rows. -/
def systolicFinish (g : Geometry) (k : Consts) (c : SystolicCols) (ins : ℕ × ℕ × ℕ × ℕ)
    (own tail : List ℕ) (uOut : List (Option Cell)) (s : State) : State :=
  let m := g.limbDigits
  let carried := g.slots - m
  let (uIn, tIn, ownIn, tailIn) := ins
  let s := (List.range m).foldl (fun s p =>
    let gam := if p = 0 then Lin.cell (here tailIn)
      else Lin.coords (tail.getD (p - 1) 0) k.basis
    chain g k [Lin.cell (here (tIn + p)), gam.scaled k.kappa] []
      (.check (Lin.coords (tail.getD p 0) k.frobBasis)) s) s
  let s := (List.range g.limb).foldl (fun s t => systolicBorrow c t s) s
  let last := Lin.cell (here c.last.col)
  let topBorrow := Lin.cell (here (c.borrow.bit (g.limb - 1)))
  let s := product Lin.zero [last, (Lin.const 1).plus topBorrow] [] s
  let s := product Lin.zero
    [last, (Lin.coords (tail.getD (m - 1) 0) k.basis).plus (Lin.const k.gBeta)] [] s
  let hold := (Lin.const 1).plus last
  let s := (c.y.cols ++ c.q.cols).foldl (fun s col =>
    product Lin.zero [hold, (Lin.cell (next col)).plus (Lin.cell (here col))] [] s) s
  let s := [c.x, c.r, c.m].foldl (fun s sh => shifted sh g.limbWords hold s) s
  let s := spare c.q g.qBits s
  let s := spare c.carry (2 * m * g.carryBits) s
  let s := pin (Lin.cell (here c.idle.col)) (idleWords c) s
  let gate := here c.last.col
  let one := Lin.const 1
  let s := (List.range carried).foldl (fun s j =>
    select (next (uIn + j)) gate one (systolicProduced g uOut j) s) s
  let s := (List.range carried).foldl (fun s p =>
    select (next (tIn + p)) gate (systolicProduced g uOut p)
      (if p + m < carried then Lin.cell (here (tIn + p + m)) else one) s) s
  let ownOut := Lin.coords (own.getD (m - 1) 0) k.basis
  let tailOut := Lin.coords (tail.getD (m - 1) 0) k.basis
  let s := select (next ownIn) gate (Lin.const k.gBeta) ownOut s
  let s := select (next tailIn) gate ownOut tailOut s
  select (next c.bIn.col) gate Lin.zero topBorrow s

theorem systolic_eq (g : Geometry) (k : Consts) (c : SystolicCols) (s : State) :
    systolic g k c s =
      let O := systolicOpen g s
      let F := systolicFrobs g c O.2
      let C := systolicCarries g k c F.2
      let U := mapState (slot g k c O.1.1 O.1.2.2.1 F.1.1 F.1.2 C.1.1) (List.range g.slots) C.2
      systolicFinish g k c O.1 C.1.1 C.1.2 U.1 U.2 := rfl

/-- The equations that the vanishing roots of `systolicFinish` impose on the cells of one row. -/
structure SystolicFinishEqs (g : Geometry) (k : Consts) (c : SystolicCols)
    (ins : ℕ × ℕ × ℕ × ℕ) (own tail : List ℕ) (uOut : List (Option Cell)) : Prop where
  closeTail : ∀ p < g.limbDigits, (Lin.coords (tail.getD p 0) k.frobBasis).eval read =
    (here (ins.2.1 + p)).eval read *
      ((if p = 0 then Lin.cell (here ins.2.2.2)
        else Lin.coords (tail.getD (p - 1) 0) k.basis).scaled k.kappa).eval read
  borrow : ∀ t < g.limb,
    ((Lin.cell (here (c.borrow.bit t))).plus
        (if t = 0 then Lin.cell (here c.bIn.col) else Lin.cell (here (c.borrow.bit (t - 1))))).eval
      read =
    (((Lin.const 1).plus (Lin.cell (here (c.r.bit t)))).plus
        (if t = 0 then Lin.cell (here c.bIn.col) else Lin.cell (here (c.borrow.bit (t - 1))))).eval
      read *
    ((Lin.cell (here (c.m.bit t))).plus
        (if t = 0 then Lin.cell (here c.bIn.col) else Lin.cell (here (c.borrow.bit (t - 1))))).eval
      read
  top : (Lin.zero).eval read = (Form.product [Lin.cell (here c.last.col),
    (Lin.const 1).plus (Lin.cell (here (c.borrow.bit (g.limb - 1))))] []).eval read
  closeTop : (Lin.zero).eval read = (Form.product [Lin.cell (here c.last.col),
    (Lin.coords (tail.getD (g.limbDigits - 1) 0) k.basis).plus (Lin.const k.gBeta)] []).eval read
  hold : ∀ col ∈ c.y.cols ++ c.q.cols, (Lin.zero).eval read =
    (Form.product [(Lin.const 1).plus (Lin.cell (here c.last.col)),
      (Lin.cell (next col)).plus (Lin.cell (here col))] []).eval read
  shift : ∀ sh ∈ [c.x, c.r, c.m], ∀ p ∈ sh.cols.zipIdx, (Lin.zero).eval read =
    (Form.product [(Lin.const 1).plus (Lin.cell (here c.last.col)),
      (Lin.cell (next p.1)).plus (match sh.cols[p.2 + g.limbWords]? with
        | some src => Lin.cell (here src)
        | none => Lin.zero)] []).eval read
  idle : ∃ s, Vanish read (pin (Lin.cell (here c.idle.col)) (idleWords c) s).roots
  uNext : ∀ j < g.slots - g.limbDigits, (next (ins.1 + j)).eval read =
    (here c.last.col).eval read *
      ((Lin.const 1).eval read + (systolicProduced g uOut j).eval read) +
      (systolicProduced g uOut j).eval read
  tNext : ∀ p < g.slots - g.limbDigits, (next (ins.2.1 + p)).eval read =
    (here c.last.col).eval read * ((systolicProduced g uOut p).eval read +
      (if p + g.limbDigits < g.slots - g.limbDigits then
        Lin.cell (here (ins.2.1 + p + g.limbDigits)) else Lin.const 1).eval read) +
      (if p + g.limbDigits < g.slots - g.limbDigits then
        Lin.cell (here (ins.2.1 + p + g.limbDigits)) else Lin.const 1).eval read
  ownNext : (next ins.2.2.1).eval read =
    (here c.last.col).eval read * ((Lin.const k.gBeta).eval read +
      (Lin.coords (own.getD (g.limbDigits - 1) 0) k.basis).eval read) +
      (Lin.coords (own.getD (g.limbDigits - 1) 0) k.basis).eval read
  tailNext : (next ins.2.2.2).eval read =
    (here c.last.col).eval read *
      ((Lin.coords (own.getD (g.limbDigits - 1) 0) k.basis).eval read +
        (Lin.coords (tail.getD (g.limbDigits - 1) 0) k.basis).eval read) +
      (Lin.coords (tail.getD (g.limbDigits - 1) 0) k.basis).eval read
  bNext : (next c.bIn.col).eval read =
    (here c.last.col).eval read * ((Lin.zero).eval read +
      (Lin.cell (here (c.borrow.bit (g.limb - 1)))).eval read) +
      (Lin.cell (here (c.borrow.bit (g.limb - 1)))).eval read

theorem systolicFinish_spec (g : Geometry) (k : Consts) (c : SystolicCols)
    (ins : ℕ × ℕ × ℕ × ℕ) (own tail : List ℕ) (uOut : List (Option Cell)) (s : State) :
    s.Le (systolicFinish g k c ins own tail uOut s) ∧
      (Vanish read (systolicFinish g k c ins own tail uOut s).roots →
        SystolicFinishEqs read g k c ins own tail uOut) := by
  obtain ⟨uIn, tIn, ownIn, tailIn⟩ := ins
  let tailStep : State → ℕ → State := fun s p =>
    let gam := if p = 0 then Lin.cell (here tailIn)
      else Lin.coords (tail.getD (p - 1) 0) k.basis
    chain g k [Lin.cell (here (tIn + p)), gam.scaled k.kappa] []
      (.check (Lin.coords (tail.getD p 0) k.frobBasis)) s
  have hTail : ∀ (s : State) p, s.Le (tailStep s p) ∧ (Vanish read (tailStep s p).roots →
      (Lin.coords (tail.getD p 0) k.frobBasis).eval read =
        (here (tIn + p)).eval read *
          ((if p = 0 then Lin.cell (here tailIn)
            else Lin.coords (tail.getD (p - 1) 0) k.basis).scaled k.kappa).eval read) := by
    intro s p
    obtain ⟨hle, hval⟩ := chain_spec read g k _ [] (.check (Lin.coords (tail.getD p 0)
      k.frobBasis)) s
    refine ⟨hle, fun hv => ?_⟩
    have := hval hv
    simp only [Out.lin, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Lin.eval_cell] at this
    rw [this]
  set s1 := (List.range g.limbDigits).foldl tailStep s with hs1
  set s2 := (List.range g.limb).foldl (fun s t => systolicBorrow c t s) s1 with hs2
  set s3 := product Lin.zero [Lin.cell (here c.last.col),
    (Lin.const 1).plus (Lin.cell (here (c.borrow.bit (g.limb - 1))))] [] s2 with hs3
  set s4 := product Lin.zero [Lin.cell (here c.last.col),
    (Lin.coords (tail.getD (g.limbDigits - 1) 0) k.basis).plus (Lin.const k.gBeta)] [] s3
    with hs4
  set s5 := (c.y.cols ++ c.q.cols).foldl (fun s col => product Lin.zero
    [(Lin.const 1).plus (Lin.cell (here c.last.col)),
      (Lin.cell (next col)).plus (Lin.cell (here col))] [] s) s4 with hs5
  set s6 := [c.x, c.r, c.m].foldl (fun s sh => shifted sh g.limbWords
    ((Lin.const 1).plus (Lin.cell (here c.last.col))) s) s5 with hs6
  set s7 := pin (Lin.cell (here c.idle.col)) (idleWords c)
    (spare c.carry (2 * g.limbDigits * g.carryBits) (spare c.q g.qBits s6)) with hs7
  set s8 := (List.range (g.slots - g.limbDigits)).foldl (fun s j =>
    select (next (uIn + j)) (here c.last.col) (Lin.const 1) (systolicProduced g uOut j) s) s7
    with hs8
  set s9 := (List.range (g.slots - g.limbDigits)).foldl (fun s p =>
    select (next (tIn + p)) (here c.last.col) (systolicProduced g uOut p)
      (if p + g.limbDigits < g.slots - g.limbDigits then
        Lin.cell (here (tIn + p + g.limbDigits)) else Lin.const 1) s) s8 with hs9
  set s10 := select (next ownIn) (here c.last.col) (Lin.const k.gBeta)
    (Lin.coords (own.getD (g.limbDigits - 1) 0) k.basis) s9 with hs10
  set s11 := select (next tailIn) (here c.last.col)
    (Lin.coords (own.getD (g.limbDigits - 1) 0) k.basis)
    (Lin.coords (tail.getD (g.limbDigits - 1) 0) k.basis) s10 with hs11
  set s12 := select (next c.bIn.col) (here c.last.col) Lin.zero
    (Lin.cell (here (c.borrow.bit (g.limb - 1)))) s11 with hs12
  have e : systolicFinish g k c (uIn, tIn, ownIn, tailIn) own tail uOut s = s12 := rfl
  rw [e]
  have h12 : s11.Le s12 := le_push _ _
  have h11 : s10.Le s12 := (le_push _ _).trans h12
  have h10 : s9.Le s12 := (le_push _ _).trans h11
  have h9 : s8.Le s12 := (foldl_le _ (fun _ _ => le_push _ _) _ _).trans h10
  have h8 : s7.Le s12 := (foldl_le _ (fun _ _ => le_push _ _) _ _).trans h9
  have h7 : s6.Le s12 :=
    (((le_spare _ _ _).trans (le_spare _ _ _)).trans (le_pin _ _ _)).trans h8
  have h6 : s5.Le s12 :=
    (foldl_le _ (fun s sh => foldl_le _ (fun _ _ => le_push _ _) _ s) _ _).trans h7
  have h5 : s4.Le s12 := (foldl_le _ (fun _ _ => le_push _ _) _ _).trans h6
  have h4 : s3.Le s12 := (le_push _ _).trans h5
  have h3 : s2.Le s12 := (le_push _ _).trans h4
  have h2 : s1.Le s12 := (foldl_le _ (fun _ _ => le_push _ _) _ _).trans h3
  have h1 : s.Le s12 := (foldl_le _ (fun s p => (hTail s p).1) _ _).trans h2
  refine ⟨h1, fun hv => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> try dsimp only
  · intro p hp
    obtain ⟨s₀, -, hl, hP⟩ := foldl_spec tailStep (fun p _ s₁ => Vanish read s₁.roots →
      (Lin.coords (tail.getD p 0) k.frobBasis).eval read =
        (here (tIn + p)).eval read *
          ((if p = 0 then Lin.cell (here tailIn)
            else Lin.coords (tail.getD (p - 1) 0) k.basis).scaled k.kappa).eval read)
      hTail _ s p (List.mem_range.mpr hp)
    exact hP (Vanish.of_le read (hl.trans h2) hv)
  · intro t ht
    obtain ⟨s₀, -, hl, hP⟩ := foldl_spec (fun s t => systolicBorrow c t s)
      (fun t _ s₁ => Vanish read s₁.roots → _) (fun s t => ⟨le_push _ _, fun hv =>
        product_eq read hv⟩) _ s1 t (List.mem_range.mpr ht)
    have := hP (Vanish.of_le read (hl.trans h3) hv)
    simpa [Form.eval_product] using this
  · exact product_eq read (Vanish.of_le read h4 hv)
  · exact product_eq read (Vanish.of_le read h5 hv)
  · intro col hcol
    obtain ⟨s₀, -, hl, hP⟩ := foldl_spec (fun s col => product Lin.zero
      [(Lin.const 1).plus (Lin.cell (here c.last.col)),
        (Lin.cell (next col)).plus (Lin.cell (here col))] [] s)
      (fun col _ s₁ => Vanish read s₁.roots → _) (fun s col => ⟨le_push _ _, fun hv =>
        product_eq read hv⟩) _ s4 col hcol
    exact hP (Vanish.of_le read (hl.trans h6) hv)
  · intro sh hsh p hp
    obtain ⟨s₀, -, hl, hP⟩ := foldl_spec (fun s sh => shifted sh g.limbWords
      ((Lin.const 1).plus (Lin.cell (here c.last.col))) s)
      (fun sh s₀ s₁ => ∀ p ∈ sh.cols.zipIdx, Vanish read s₁.roots → (Lin.zero).eval read =
        (Form.product [(Lin.const 1).plus (Lin.cell (here c.last.col)),
          (Lin.cell (next p.1)).plus (match sh.cols[p.2 + g.limbWords]? with
            | some src => Lin.cell (here src)
            | none => Lin.zero)] []).eval read)
      (fun s sh => ⟨foldl_le _ (fun _ _ => le_push _ _) _ s, fun p hp hv => by
        obtain ⟨s₀, -, hl, hP⟩ := foldl_spec (fun s (p : ℕ × ℕ) => product Lin.zero
          [(Lin.const 1).plus (Lin.cell (here c.last.col)),
            (Lin.cell (next p.1)).plus (match sh.cols[p.2 + g.limbWords]? with
              | some src => Lin.cell (here src)
              | none => Lin.zero)] [] s)
          (fun p _ s₁ => Vanish read s₁.roots → _) (fun s p => ⟨le_push _ _, fun hv =>
            product_eq read hv⟩) _ s p hp
        exact hP (Vanish.of_le read hl hv)⟩) _ s5 sh hsh
    exact hP p hp (Vanish.of_le read (hl.trans h7) hv)
  · exact ⟨_, Vanish.of_le read h8 hv⟩
  · intro j hj
    obtain ⟨s₀, -, hl, hP⟩ := foldl_spec (fun s j =>
      select (next (uIn + j)) (here c.last.col) (Lin.const 1) (systolicProduced g uOut j) s)
      (fun j _ s₁ => Vanish read s₁.roots → _) (fun s j => ⟨le_push _ _, fun hv =>
        select_eq read hv⟩) _ s7 j (List.mem_range.mpr hj)
    exact hP (Vanish.of_le read (hl.trans h9) hv)
  · intro p hp
    obtain ⟨s₀, -, hl, hP⟩ := foldl_spec (fun s p =>
      select (next (tIn + p)) (here c.last.col) (systolicProduced g uOut p)
        (if p + g.limbDigits < g.slots - g.limbDigits then
          Lin.cell (here (tIn + p + g.limbDigits)) else Lin.const 1) s)
      (fun p _ s₁ => Vanish read s₁.roots → _) (fun s p => ⟨le_push _ _, fun hv =>
        select_eq read hv⟩) _ s8 p (List.mem_range.mpr hp)
    exact hP (Vanish.of_le read (hl.trans h10) hv)
  · exact select_eq read (Vanish.of_le read h11 hv)
  · exact select_eq read (Vanish.of_le read h12 hv)
  · exact select_eq read hv

theorem le_slot (g : Geometry) (k : Consts) (c : SystolicCols) (uIn ownIn : ℕ) (f h : List Cell)
    (own : List ℕ) (j : ℕ) (s : State) : s.Le (slot g k c uIn ownIn f h own j s).2 := by
  by_cases hjm : j < g.limbDigits
  · simp only [slot, hjm, ↓reduceIte]
    exact (chain_spec (fun _ => 0) g _ _ _ _ s).1
  · simp only [slot, hjm, ↓reduceIte]
    exact (chainCell_spec (fun _ => 0) g _ _ s).1

end HekateGadgets.Modmul
