-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Transcript.Encoding

/-!
# The Merkle multiproof

Every value the verifier reads from fold and outer openings has to come from the leaf committed
under the tree's root, or the opened values are free and binding fails. Both openings are
checked, in `hekate_verifier::fold::verify` and `hekate_core::ligero::verify_opening`, by
`hekate_crypto::merkle::MerkleTree::verify_batch`, which replays the multiproof from the opened
leaves up to the root (`hekate_crypto::merkle::walk`), each leaf hashed from the opened values
(`hekate_verifier::fold::open_tree`, `ligero::column_leaves`). This file transcribes that replay
at both arities over hash `H` left uninterpreted, its digests `dw` bytes wide, and proves that
once the walk accepts every opened leaf is the committed one, unless `H` collides.

Acceptance gives every opened leaf its chain of groups up to the root, each group
holding its node at its slot and hashing to the next (`walk_path`). Two such chains
for one index under one root, leaf count and arity run through the same positions and
meet at the root, and the first level where their digests agree holds two different
preimages of one digest under `H` (`walk_binding`). Openings that differ in the bytes
hashed into their leaves give two such preimages too (`walk_binding_contents`).

The hash's collision resistance, which `TRUSTED.md` takes on paper, turns these theorems into
the binding of every tree the fold and the outer argument open, which their soundness assumes.
-/

@[expose] public section

namespace Hekate.Merkle

/-- Children per internal node of one tree, `hekate_crypto::merkle::MerkleArity`. -/
inductive Arity where
  | two
  | four
deriving DecidableEq

/-- Base-two logarithm of the children per node, `MerkleArity::log`. -/
def Arity.log : Arity → ℕ
  | .two => 1
  | .four => 2

/-- Children per node, `MerkleArity::children`. -/
def Arity.children (a : Arity) : ℕ := 2 ^ a.log

/-- Last byte of every node preimage at this arity (`MerkleArity::tag`),
`Node` or `Node4` of `hekate_crypto::merkle::Tag`. -/
def Arity.tag : Arity → Fin 256
  | .two => 1
  | .four => 2

/-- Children per group at `height` (`hekate_crypto::merkle::step`),
four only on four-ary tree with two or more levels above `height`. -/
def step (height depth : ℕ) (a : Arity) : Arity :=
  match a, depth - height with
  | .four, _ + 2 => .four
  | _, _ => .two

/-- Parent digest of group `cs` (`hekate_crypto::merkle::hash_node`), the hash of the children's
bytes back to back and then the tag, as `hekate_crypto::merkle::write_node` lays them out. -/
def node (H : List (Fin 256) → List (Fin 256)) (s : Arity) (cs : List (List (Fin 256))) :
    List (Fin 256) :=
  H (cs.flatten ++ [s.tag])

/-- `⌈log₂ q⌉`, as `hekate_crypto::merkle::layer_log` reads it off the bit length of `q - 1`. -/
def ceilLog2 (q : ℕ) : ℕ := if q ≤ 1 then 0 else Nat.log2 (q - 1) + 1

/-- Levels from the root down to the multiproof layer, `⌈log₂ queries⌉`
capped at `depth` and on four-ary tree moved down to the next even height
unless the layer is the root (`hekate_crypto::merkle::layer_log`). -/
def layerLog (queries depth : ℕ) (a : Arity) : ℕ :=
  match a, min (ceilLog2 queries) depth with
  | .two, layer => layer
  | .four, 0 => 0
  | .four, l + 1 => l + 1 + (depth - (l + 1)) % 2

/-- Next `n` children from position `pos` on, as `hekate_crypto::merkle::walk`
fills every group and the layer, each the frontier's node at its position or else
the proof's next digest. It returns `none` once the proof's digests run out. -/
def fill : ℕ → ℕ → List (ℕ × List (Fin 256)) → List (List (Fin 256)) →
    Option (List (List (Fin 256)) × List (ℕ × List (Fin 256)) × List (List (Fin 256)))
  | 0, _, fr, sib => some ([], fr, sib)
  | n + 1, pos, (idx, d) :: rest, sib =>
    if idx = pos then
      (fill n (pos + 1) rest sib).map fun r => (d :: r.1, r.2)
    else
      match sib with
      | s :: sib' => (fill n (pos + 1) ((idx, d) :: rest) sib').map fun r => (s :: r.1, r.2)
      | [] => none
  | n + 1, pos, [], sib =>
    match sib with
    | s :: sib' => (fill n (pos + 1) [] sib').map fun r => (s :: r.1, r.2)
    | [] => none

/-- Frontier one level up, each parent hashed from the group its first remaining child
fills, as `hekate_crypto::merkle::walk` builds every level below the layer. Every
group takes at least one node, and `fuel`, the frontier's length, bounds them. -/
def level (H : List (Fin 256) → List (Fin 256)) (s : Arity) :
    ℕ → List (ℕ × List (Fin 256)) → List (List (Fin 256)) →
      Option (List (ℕ × List (Fin 256)) × List (List (Fin 256)))
  | _, [], sib => some ([], sib)
  | 0, _ :: _, _ => none
  | fuel + 1, (idx, d) :: rest, sib =>
    match fill s.children (idx / 2 ^ s.log * 2 ^ s.log) ((idx, d) :: rest) sib with
    | some (g, fr, sib') =>
      (level H s fuel fr sib').map fun r => ((idx / 2 ^ s.log, node H s g) :: r.1, r.2)
    | none => none

/-- Frontier at the layer, reached from height `h` level by level while more
than `top` levels remain, as `hekate_crypto::merkle::walk`'s first loop
climbs. Every level raises the height, and `fuel`, the depth, bounds them. -/
def climb (H : List (Fin 256) → List (Fin 256)) (a : Arity) (depth top : ℕ) :
    ℕ → ℕ → List (ℕ × List (Fin 256)) → List (List (Fin 256)) →
      Option (List (ℕ × List (Fin 256)) × List (List (Fin 256)))
  | 0, h, fr, sib => if top < depth - h then none else some (fr, sib)
  | fuel + 1, h, fr, sib =>
    if top < depth - h then
      match level H (step h depth a) fr.length fr sib with
      | some (fr', sib') => climb H a depth top fuel (h + (step h depth a).log) fr' sib'
      | none => none
    else some (fr, sib)

/-- Digests `w` bytes wide that `chunks_exact` cuts from bytes whose length `w`
divides, each one accepted by `hekate_crypto::hashers::Digest::from_slice`. -/
def chunks (w : ℕ) : ℕ → List (Fin 256) → List (List (Fin 256))
  | 0, _ => []
  | fuel + 1, bs => if bs.isEmpty then [] else bs.take w :: chunks w fuel (bs.drop w)

/-- Layer hashed group by group from height `h` until one node
remains, as `hekate_crypto::merkle::walk`'s last loop reduces it. -/
def reduce (H : List (Fin 256) → List (Fin 256)) (a : Arity) (depth : ℕ) :
    ℕ → ℕ → List (List (Fin 256)) → List (List (Fin 256))
  | 0, _, layer => layer
  | fuel + 1, h, layer =>
    if 1 < layer.length then
      reduce H a depth fuel (h + (step h depth a).log)
        ((chunks' (step h depth a).children layer).map (node H (step h depth a)))
    else layer
where
  chunks' (k : ℕ) (l : List (List (Fin 256))) : List (List (List (Fin 256))) :=
    (List.range (l.length / k)).map fun p => (l.drop (p * k)).take k

/-- Whether the opened leaves lie below `n` with strictly ascending
indices, as `hekate_crypto::merkle::walk` checks them. -/
def ascending (n : ℕ) : List (ℕ × List (Fin 256)) → Bool
  | [] => true
  | [(i, _)] => decide (i < n)
  | (i, _) :: (j, d) :: rest => decide (i < j) && ascending n ((j, d) :: rest)

/-- Verdict of `hekate_crypto::merkle::MerkleTree::verify_batch`, which runs
`hekate_crypto::merkle::walk` on the two byte strings of `hekate_crypto::merkle::Multiproof` and
accepts only when every digest of both is used and the layer reduces to `root`. -/
def walk (H : List (Fin 256) → List (Fin 256)) (dw : ℕ) (root : List (Fin 256))
    (numLeaves queries : ℕ) (leaves : List (ℕ × List (Fin 256)))
    (siblings unreached : List (Fin 256)) (a : Arity) : Bool :=
  if numLeaves = 2 ^ Nat.log2 numLeaves ∧ 0 < numLeaves ∧ leaves ≠ [] ∧ siblings.length % dw = 0 ∧
      unreached.length % dw = 0 ∧ ascending numLeaves leaves = true then
    let depth := Nat.log2 numLeaves
    let top := layerLog queries depth a
    match climb H a depth top depth 0 leaves (chunks dw siblings.length siblings) with
    | some (fr, []) =>
      match fill (2 ^ top) 0 fr (chunks dw unreached.length unreached) with
      | some (layer, _, []) => (reduce H a depth top (depth - top) layer).head? == some root
      | _ => false
    | _ => false
  else false

/-- Chain of groups from digest `d` at height `h` and position `i` up to
digest `d'` at height `h'` and position `i'`, each group holding its node at
its slot with every member `dw` bytes wide and hashing to the next node. -/
inductive Path (H : List (Fin 256) → List (Fin 256)) (a : Arity) (dw depth : ℕ) :
    ℕ → ℕ → List (Fin 256) → ℕ → ℕ → List (Fin 256) → Prop
  | refl (h i d) : Path H a dw depth h i d h i d
  | cons {h i d h' i' d'} (g : List (List (Fin 256))) :
      h < depth → g.length = (step h depth a).children →
      g[i % (step h depth a).children]? = some d → (∀ x ∈ g, x.length = dw) →
      Path H a dw depth (h + (step h depth a).log) (i / (step h depth a).children)
        (node H (step h depth a) g) h' i' d' →
      Path H a dw depth h i d h' i' d'

namespace Path

variable {H : List (Fin 256) → List (Fin 256)} {a : Arity} {dw depth : ℕ}

theorem trans {h i d h' i' d' h'' i'' d''} (p : Path H a dw depth h i d h' i' d')
    (q : Path H a dw depth h' i' d' h'' i'' d'') : Path H a dw depth h i d h'' i'' d'' := by
  induction p with
  | refl => exact q
  | cons g hd hl hs hw _ ih => exact .cons g hd hl hs hw (ih q)

/-- Two paths from one position up to one digest at the root's height, starting
from different digests, give two different preimages of one digest under `H`. -/
theorem collision {h i d d' h' i' r} (p : Path H a dw depth h i d h' i' r)
    (p' : Path H a dw depth h i d' h' i' r) (htop : h' = depth) (hd : d ≠ d') :
    ∃ x y, x ≠ y ∧ H x = H y := by
  induction p generalizing d' with
  | refl =>
    cases p' with
    | refl => exact absurd rfl hd
    | cons _ hlt => exact absurd (htop ▸ hlt) (lt_irrefl _)
  | @cons hh _ _ _ _ _ g hlt hl hs hw rest ih =>
    cases p' with
    | refl => exact absurd (htop ▸ hlt) (lt_irrefl _)
    | cons g' _ hl' hs' hw' rest' =>
      by_cases hn : node H (step hh depth a) g = node H (step hh depth a) g'
      · have hg : g ≠ g' := fun e => by
          subst e
          exact hd (Option.some_injective _ (hs.symm.trans hs'))
        refine ⟨g.flatten ++ [(step hh depth a).tag], g'.flatten ++ [(step hh depth a).tag], ?_,
          hn⟩
        intro e
        exact hg (Transcript.flatten_inj_of_width (hl.trans hl'.symm) hw hw' e).1
      · exact ih rest' htop hn

end Path

theorem chunks_width {w : ℕ} :
    ∀ (fuel : ℕ) (bs : List (Fin 256)), bs.length % w = 0 → ∀ x ∈ chunks w fuel bs, x.length = w
  | 0, _, _, _, hx => by simp [chunks] at hx
  | fuel + 1, bs, hm, x, hx => by
    unfold chunks at hx
    split at hx
    · simp at hx
    · rename_i hne
      have hpos : 0 < bs.length := by
        cases bs with
        | nil => simp at hne
        | cons => simp
      have hw : 0 < w := by
        rcases Nat.eq_zero_or_pos w with rfl | hw
        · rw [Nat.mod_zero] at hm
          omega
        · exact hw
      have hdvd : w ∣ bs.length := Nat.dvd_of_mod_eq_zero hm
      have hle : w ≤ bs.length := Nat.le_of_dvd hpos hdvd
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [List.length_take, hle]
      · refine chunks_width fuel _ ?_ x hx
        rw [List.length_drop]
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hdvd (dvd_refl w))

/-- On frontier strictly ascending from `pos`, `fill` returns `n`
children holding every frontier node of the span at its slot, draws
the rest from the siblings and leaves the frontier past the span. -/
theorem fill_spec : ∀ (n pos : ℕ) (F : List (ℕ × List (Fin 256))) (sib g : List (List (Fin 256)))
    (F' : List (ℕ × List (Fin 256))) (sib' : List (List (Fin 256))),
    fill n pos F sib = some (g, F', sib') → F.Pairwise (fun p q => p.1 < q.1) →
    (∀ q ∈ F, pos ≤ q.1) →
    g.length = n ∧ (∀ q ∈ F, q.1 < pos + n → g[q.1 - pos]? = some q.2) ∧
      F' = F.filter (fun q => pos + n ≤ q.1) ∧ (∀ x ∈ g, (∃ q ∈ F, q.2 = x) ∨ x ∈ sib) ∧
      (∀ x ∈ sib', x ∈ sib)
  | 0, pos, F, sib, g, F', sib', h, _, hge => by
    simp only [fill, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨rfl, fun q hq hlt => absurd (hge q hq) (by omega), ?_, by simp, fun _ hx => hx⟩
    rw [List.filter_eq_self.mpr (fun q hq => by simpa using hge q hq)]
  | n + 1, pos, (idx, d) :: rest, sib, g, F', sib', h, hs, hge => by
    have hrest : ∀ q ∈ rest, idx < q.1 := fun q hq => (List.pairwise_cons.mp hs).1 q hq
    have hidx : pos ≤ idx := hge (idx, d) (by simp)
    unfold fill at h
    split at h
    · rename_i heq
      subst heq
      obtain ⟨⟨g1, F1, sib1⟩, h1, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨hl, hg, hF, hm, hsib⟩ := fill_spec n (idx + 1) rest sib g1 F1 sib1 h1
        (List.pairwise_cons.mp hs).2 (fun q hq => hrest q hq)
      refine ⟨by simp [hl], ?_, ?_, ?_, hsib⟩
      · intro q hq hlt
        rcases List.mem_cons.mp hq with rfl | hq
        · simp
        · have h1 := hrest q hq
          have := hg q hq (by omega)
          rw [show q.1 - idx = (q.1 - (idx + 1)) + 1 by omega]
          simpa using this
      · rw [hF, List.filter_cons_of_neg (by simp)]
        congr 1
        funext q
        simp only [decide_eq_decide]
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl ⟨(idx, x), by simp, rfl⟩
        · rcases hm x hx with ⟨q, hq, rfl⟩ | hx
          · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
          · exact Or.inr hx
    · rename_i hne
      split at h
      · rename_i s sib1
        obtain ⟨⟨g1, F1, sib2⟩, h1, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        have hge' : ∀ q ∈ (idx, d) :: rest, pos + 1 ≤ q.1 := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · show pos + 1 ≤ idx
            omega
          · have := hrest q hq
            omega
        obtain ⟨hl, hg, hF, hm, hsib⟩ := fill_spec n (pos + 1) ((idx, d) :: rest) sib1 g1 F1 sib2
          h1 hs hge'
        refine ⟨by simp [hl], ?_, ?_, ?_, fun x hx => List.mem_cons_of_mem _ (hsib x hx)⟩
        · intro q hq hlt
          have h1 := hge' q hq
          have := hg q hq (by omega)
          rw [show q.1 - pos = (q.1 - (pos + 1)) + 1 by omega]
          simpa using this
        · rw [hF]
          congr 1
          funext q
          simp only [decide_eq_decide]
          omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr (by simp)
          · rcases hm x hx with hq | hx
            · exact Or.inl hq
            · exact Or.inr (List.mem_cons_of_mem _ hx)
      · simp at h
  | n + 1, pos, [], sib, g, F', sib', h, _, _ => by
    unfold fill at h
    split at h
    · rename_i s sib1
      obtain ⟨⟨g1, F1, sib2⟩, h1, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨hl, -, hF, hm, hsib⟩ := fill_spec n (pos + 1) [] sib1 g1 F1 sib2 h1 (by simp)
        (by simp)
      refine ⟨by simp [hl], by simp, by simpa using hF, ?_,
        fun x hx => List.mem_cons_of_mem _ (hsib x hx)⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr (by simp)
      · rcases hm x hx with ⟨q, hq, _⟩ | hx
        · simp at hq
        · exact Or.inr (List.mem_cons_of_mem _ hx)
    · simp at h

/-- On strictly ascending frontier of `dw`-byte digests, every node lands at its slot in some group
of `dw`-byte members whose hash is its parent in the next frontier, which ascends strictly again. -/
theorem level_spec {H : List (Fin 256) → List (Fin 256)} {dw : ℕ} (hH : ∀ x, (H x).length = dw)
    (s : Arity) :
    ∀ (fuel : ℕ) (F : List (ℕ × List (Fin 256))) (sib : List (List (Fin 256)))
      (F' : List (ℕ × List (Fin 256))) (sib' : List (List (Fin 256))),
    level H s fuel F sib = some (F', sib') → F.Pairwise (fun p q => p.1 < q.1) →
    (∀ q ∈ F, q.2.length = dw) → (∀ x ∈ sib, x.length = dw) →
    (∀ q ∈ F, ∃ g : List (List (Fin 256)), g.length = s.children ∧
        g[q.1 % s.children]? = some q.2 ∧ (∀ x ∈ g, x.length = dw) ∧
        (q.1 / s.children, node H s g) ∈ F') ∧
      (∀ q' ∈ F', ∃ q ∈ F, q'.1 = q.1 / s.children) ∧
      F'.Pairwise (fun p q => p.1 < q.1) ∧ (∀ q ∈ F', q.2.length = dw) ∧
      (∀ x ∈ sib', x.length = dw)
  | fuel, [], sib, F', sib', h, _, _, hsib => by
    have e : level H s fuel [] sib = some ([], sib) := by cases fuel <;> rfl
    rw [e] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, by simp, List.Pairwise.nil, by simp, hsib⟩
  | 0, _ :: _, _, _, _, h, _, _, _ => by simp [level] at h
  | fuel + 1, (idx, d) :: rest, sib, F', sib', h, hs, hwF, hsib => by
    have hc : s.children = 2 ^ s.log := rfl
    have hcpos : 0 < s.children := by rw [hc]; exact Nat.two_pow_pos _
    set c := s.children with hcdef
    set P := idx / 2 ^ s.log with hP
    have hPc : P * 2 ^ s.log = P * c := by rw [hc]
    unfold level at h
    split at h
    · rename_i g F2 sib2 hfill
      obtain ⟨⟨F3, sib3⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hrest : ∀ q ∈ rest, idx < q.1 := fun q hq => (List.pairwise_cons.mp hs).1 q hq
      have hlo : P * c ≤ idx := by
        rw [← hPc, hP]
        exact Nat.div_mul_le_self idx _
      have hge : ∀ q ∈ (idx, d) :: rest, P * 2 ^ s.log ≤ q.1 := by
        intro q hq
        rw [hPc]
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hlo
        · exact le_of_lt (lt_of_le_of_lt hlo (hrest q hq))
      obtain ⟨hl, hg, hF2, hm, hsib2⟩ := fill_spec c (P * 2 ^ s.log) _ sib g F2 sib2 hfill hs hge
      rw [hPc] at hg hF2
      have hs2 : F2.Pairwise (fun p q => p.1 < q.1) := by
        rw [hF2]
        exact hs.filter _
      have hw2 : ∀ q ∈ F2, q.2.length = dw := by
        intro q hq
        rw [hF2] at hq
        exact hwF q (List.mem_filter.mp hq).1
      have hsibw2 : ∀ x ∈ sib2, x.length = dw := fun x hx => hsib x (hsib2 x hx)
      obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := level_spec hH s fuel F2 sib2 F3 sib3 h2 hs2 hw2 hsibw2
      have hgw : ∀ x ∈ g, x.length = dw := by
        intro x hx
        rcases hm x hx with ⟨q, hq, rfl⟩ | hx
        · exact hwF q hq
        · exact hsib x hx
      refine ⟨?_, ?_, ?_, ?_, ih5⟩
      · intro q hq
        by_cases hlt : q.1 < P * c + c
        · have hqlo : P * c ≤ q.1 := by
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hlo
            · exact le_of_lt (lt_of_le_of_lt hlo (hrest q hq'))
          have hdiv : q.1 / c = P :=
            Nat.div_eq_of_lt_le hqlo (by rw [Nat.succ_mul]; exact hlt)
          have hmod : q.1 % c = q.1 - P * c := by
            rw [Nat.mod_eq_sub_mul_div, hdiv, Nat.mul_comm]
          refine ⟨g, hl, ?_, hgw, ?_⟩
          · rw [hmod]
            exact hg q hq hlt
          · rw [hdiv]
            exact List.mem_cons_self
        · have hq2 : q ∈ F2 := by
            rw [hF2]
            exact List.mem_filter.mpr ⟨hq, by simpa using hlt⟩
          obtain ⟨g', hl', hs', hw', hmem⟩ := ih1 q hq2
          exact ⟨g', hl', hs', hw', List.mem_cons_of_mem _ hmem⟩
      · intro q' hq'
        rcases List.mem_cons.mp hq' with rfl | hq'
        · refine ⟨(idx, d), List.mem_cons_self, ?_⟩
          show P = idx / c
          rw [hP, hc]
        · obtain ⟨q, hq, he⟩ := ih2 q' hq'
          rw [hF2] at hq
          exact ⟨q, (List.mem_filter.mp hq).1, he⟩
      · refine List.Pairwise.cons ?_ ih3
        intro q' hq'
        obtain ⟨q, hq, he⟩ := ih2 q' hq'
        rw [hF2] at hq
        have hq1 : P * c + c ≤ q.1 := by simpa using (List.mem_filter.mp hq).2
        rw [he]
        exact (Nat.le_div_iff_mul_le hcpos).mpr (by rw [Nat.succ_mul]; exact hq1)
      · intro q' hq'
        rcases List.mem_cons.mp hq' with rfl | hq'
        · exact hH _
        · exact ih4 q' hq'
    · simp at h

theorem step_two (h depth : ℕ) : step h depth .two = .two := rfl

theorem step_four_of_le {h depth : ℕ} (hd : h + 2 ≤ depth) : step h depth .four = .four := by
  obtain ⟨k, hk⟩ : ∃ k, depth - h = k + 2 := ⟨depth - h - 2, by omega⟩
  simp [step, hk]

theorem step_four_of_lt {h depth : ℕ} (hd : depth < h + 2) : step h depth .four = .two := by
  unfold step
  split
  · omega
  · rfl

theorem Arity.children_eq (s : Arity) : s.children = 2 ^ s.log := rfl

/-- Height `h` sits at or below the layer `top` levels under the root, and on
four-ary tree its distance below the layer is even unless the layer is the root. -/
def Aligned (a : Arity) (depth top h : ℕ) : Prop :=
  top ≤ depth ∧ h ≤ depth - top ∧ (a = .two ∨ top = 0 ∨ 2 ∣ depth - top - h)

theorem Aligned.step {a : Arity} {depth top h : ℕ} (al : Aligned a depth top h)
    (hlt : top < depth - h) : h < depth ∧ Aligned a depth top (h + (step h depth a).log) := by
  obtain ⟨htop, hh, hpar⟩ := al
  refine ⟨by omega, htop, ?_⟩
  cases a with
  | two =>
    rw [step_two]
    exact ⟨by simp [Arity.log]; omega, Or.inl rfl⟩
  | four =>
    rcases hpar with hpar | hpar | hpar
    · cases hpar
    · subst hpar
      by_cases h2 : h + 2 ≤ depth
      · rw [step_four_of_le h2]
        exact ⟨by simp [Arity.log]; omega, Or.inr (Or.inl rfl)⟩
      · rw [step_four_of_lt (by omega)]
        exact ⟨by simp [Arity.log]; omega, Or.inr (Or.inl rfl)⟩
    · obtain ⟨k, hk⟩ := hpar
      have h2 : h + 2 ≤ depth := by omega
      rw [step_four_of_le h2]
      refine ⟨by simp [Arity.log]; omega, Or.inr (Or.inr ⟨k - 1, ?_⟩)⟩
      simp [Arity.log]
      omega

theorem Path.pos {H : List (Fin 256) → List (Fin 256)} {a : Arity} {dw depth : ℕ}
    {h i d h' i' d'} (p : Path H a dw depth h i d h' i' d') : h ≤ h' ∧ i' = i / 2 ^ (h' - h) := by
  induction p with
  | refl => simp
  | @cons hh ii _ _ _ _ g hlt _ _ _ _ ih =>
    obtain ⟨hle, hi⟩ := ih
    refine ⟨by omega, ?_⟩
    rw [hi, Arity.children_eq, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    congr 2
    omega

/-- From aligned height, every node of strictly ascending frontier of `dw`-byte digests
reaches some node of the frontier at the layer, which ascends strictly again. -/
theorem climb_spec {H : List (Fin 256) → List (Fin 256)} {dw : ℕ} (hH : ∀ x, (H x).length = dw)
    (a : Arity) (depth top : ℕ) :
    ∀ (fuel h : ℕ) (F : List (ℕ × List (Fin 256))) (sib : List (List (Fin 256)))
      (F' : List (ℕ × List (Fin 256))) (sib' : List (List (Fin 256))),
    climb H a depth top fuel h F sib = some (F', sib') → F.Pairwise (fun p q => p.1 < q.1) →
    (∀ q ∈ F, q.2.length = dw) → (∀ x ∈ sib, x.length = dw) → Aligned a depth top h →
    (∀ q ∈ F, ∃ q' ∈ F', Path H a dw depth h q.1 q.2 (depth - top) q'.1 q'.2) ∧
      F'.Pairwise (fun p q => p.1 < q.1) ∧ (∀ q ∈ F', q.2.length = dw) ∧
      (∀ x ∈ sib', x.length = dw)
  | 0, h, F, sib, F', sib', hc, hs, hw, hsib, al => by
    simp only [climb] at hc
    split at hc
    · simp at hc
    · rename_i hge
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      have he : h = depth - top := by have := al.2.1; omega
      subst he
      exact ⟨fun q hq => ⟨q, hq, .refl _ _ _⟩, hs, hw, hsib⟩
  | fuel + 1, h, F, sib, F', sib', hc, hs, hw, hsib, al => by
    simp only [climb] at hc
    split at hc
    · rename_i hlt
      obtain ⟨hdepth, al'⟩ := al.step hlt
      split at hc
      · rename_i F2 sib2 hlev
        obtain ⟨l1, -, l3, l4, l5⟩ := level_spec hH (step h depth a) F.length F sib F2 sib2 hlev hs
          hw hsib
        obtain ⟨c1, c2, c3, c4⟩ := climb_spec hH a depth top fuel _ F2 sib2 F' sib' hc l3 l4 l5 al'
        refine ⟨?_, c2, c3, c4⟩
        intro q hq
        obtain ⟨g, hl, hslot, hgw, hmem⟩ := l1 q hq
        obtain ⟨q', hq', hp⟩ := c1 _ hmem
        exact ⟨q', hq', .cons g hdepth hl hslot hgw hp⟩
      · simp at hc
    · rename_i hge
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      have he : h = depth - top := by have := al.2.1; omega
      subst he
      exact ⟨fun q hq => ⟨q, hq, .refl _ _ _⟩, hs, hw, hsib⟩

theorem Arity.log_pos (s : Arity) : 1 ≤ s.log := by cases s <;> simp [Arity.log]

theorem step_log_le {h depth : ℕ} (a : Arity) (hlt : h < depth) :
    (step h depth a).log ≤ depth - h := by
  cases a with
  | two => simp [step_two, Arity.log]; omega
  | four =>
    by_cases h2 : h + 2 ≤ depth
    · rw [step_four_of_le h2]; simp [Arity.log]; omega
    · rw [step_four_of_lt (by omega)]; simp [Arity.log]; omega

/-- When reducing `2 ^ (depth - h)` digests `dw` bytes wide at height
`h` ends on `root`, every one of them reaches `root` at position 0. -/
theorem reduce_spec {H : List (Fin 256) → List (Fin 256)} {dw : ℕ} (hH : ∀ x, (H x).length = dw)
    (a : Arity) (depth : ℕ) (root : List (Fin 256)) :
    ∀ (fuel h : ℕ) (layer : List (List (Fin 256))), layer.length = 2 ^ (depth - h) →
    depth - h ≤ fuel → h ≤ depth → (∀ x ∈ layer, x.length = dw) →
    (reduce H a depth fuel h layer).head? = some root →
    ∀ p (hp : p < layer.length), Path H a dw depth h p layer[p] depth 0 root
  | 0, h, layer, hlen, hfuel, hle, _, hr, p, hp => by
    have he : h = depth := by omega
    subst he
    simp only [Nat.sub_self, pow_zero] at hlen
    have hp0 : p = 0 := by omega
    subst hp0
    simp only [reduce] at hr
    have e : layer[0] = root := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp] at hr
      exact Option.some_injective _ hr
    rw [e]
    exact .refl _ _ _
  | fuel + 1, h, layer, hlen, hfuel, hle, hw, hr, p, hp => by
    simp only [reduce] at hr
    split at hr
    · rename_i hgt
      have hdh : h < depth := by
        by_contra hc
        have : depth - h = 0 := by omega
        rw [this, pow_zero] at hlen
        omega
      have hlog := step_log_le a hdh
      have hlog1 := Arity.log_pos (step h depth a)
      set s := step h depth a with hs
      set c := s.children with hcdef
      have hc : c = 2 ^ s.log := rfl
      have hcpos : 0 < c := by rw [hc]; exact Nat.two_pow_pos _
      have hdvd : c ∣ layer.length := by
        rw [hlen, hc]
        exact Nat.pow_dvd_pow 2 hlog
      set layer' := (reduce.chunks' c layer).map (node H s) with hl'
      have hlen' : layer'.length = 2 ^ (depth - (h + s.log)) := by
        simp only [hl', reduce.chunks', List.length_map, List.length_range, hlen, hc]
        rw [Nat.pow_div hlog (by norm_num), Nat.sub_sub]
      have hw' : ∀ x ∈ layer', x.length = dw := by
        intro x hx
        simp only [hl', List.mem_map] at hx
        obtain ⟨_, _, rfl⟩ := hx
        exact hH _
      have ih := reduce_spec hH a depth root fuel (h + s.log) layer' hlen' (by omega) (by omega)
        hw' hr
      have hP : p / c < layer.length / c := Nat.div_lt_div_of_lt_of_dvd hdvd hp
      have hPc : p / c * c + c ≤ layer.length := by
        have := Nat.mul_le_mul_right c (Nat.succ_le_of_lt hP)
        rw [Nat.succ_mul, Nat.div_mul_cancel hdvd] at this
        exact this
      have hPl : p / c < layer'.length := by
        simp only [hl', reduce.chunks', List.length_map, List.length_range]
        exact hP
      have hgroup : layer'[p / c] = node H s ((layer.drop (p / c * c)).take c) := by
        simp [hl', reduce.chunks']
      have hrest := ih (p / c) hPl
      rw [hgroup] at hrest
      refine .cons ((layer.drop (p / c * c)).take c) hdh ?_ ?_ ?_ hrest
      · rw [List.length_take, List.length_drop]
        exact Nat.min_eq_left (by omega)
      · have hmod : p % c < c := Nat.mod_lt _ hcpos
        have hsum : p / c * c + p % c = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p c
        show ((layer.drop (p / c * c)).take c)[p % c]? = some layer[p]
        rw [List.getElem?_take_of_lt hmod, List.getElem?_drop, hsum, List.getElem?_eq_getElem hp]
      · intro x hx
        exact hw x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    · rename_i hle1
      have h1 : layer.length = 1 := by
        have : 0 < layer.length := by rw [hlen]; exact Nat.two_pow_pos _
        omega
      have hdh : depth - h = 0 := by
        rw [h1] at hlen
        exact (Nat.pow_eq_one.mp hlen.symm).resolve_left (by norm_num)
      have he : h = depth := by omega
      subst he
      have hp0 : p = 0 := by omega
      subst hp0
      have e : layer[0] = root := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp] at hr
        exact Option.some_injective _ hr
      rw [e]
      exact .refl _ _ _

theorem ascending_spec (n : ℕ) :
    ∀ F : List (ℕ × List (Fin 256)), ascending n F = true →
      F.Pairwise (fun p q => p.1 < q.1) ∧ ∀ q ∈ F, q.1 < n
  | [], _ => ⟨List.Pairwise.nil, by simp⟩
  | [(i, d)], h => ⟨List.pairwise_singleton _ _, by simpa [ascending] using h⟩
  | (i, d) :: (j, e) :: rest, h => by
    simp only [ascending, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hij, hrest⟩ := h
    obtain ⟨hs, hb⟩ := ascending_spec n ((j, e) :: rest) hrest
    refine ⟨List.Pairwise.cons ?_ hs, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hij
      · exact lt_trans hij ((List.pairwise_cons.mp hs).1 q hq)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact lt_trans hij (hb (j, e) (by simp))
      · exact hb q hq

theorem layerLog_le (q depth : ℕ) (a : Arity) : layerLog q depth a ≤ depth := by
  unfold layerLog
  split <;> omega

theorem aligned_layerLog (q depth : ℕ) (a : Arity) : Aligned a depth (layerLog q depth a) 0 := by
  refine ⟨layerLog_le q depth a, by omega, ?_⟩
  cases a with
  | two => exact Or.inl rfl
  | four =>
    right
    unfold layerLog
    split
    · contradiction
    · exact Or.inl rfl
    · exact Or.inr (by omega)

/-- Every leaf that accepted multiproof opens has `Path` from height 0 up to `root` at the tree's depth. -/
theorem walk_path {H : List (Fin 256) → List (Fin 256)} {dw : ℕ} (hH : ∀ x, (H x).length = dw)
    {root : List (Fin 256)} {n queries : ℕ} {leaves : List (ℕ × List (Fin 256))}
    {siblings unreached : List (Fin 256)} {a : Arity} (hw : ∀ q ∈ leaves, q.2.length = dw)
    (h : walk H dw root n queries leaves siblings unreached a = true) :
    ∀ q ∈ leaves, Path H a dw (Nat.log2 n) 0 q.1 q.2 (Nat.log2 n) 0 root := by
  unfold walk at h
  split at h
  · rename_i hcond
    obtain ⟨hpow, -, -, hsm, hum, hasc⟩ := hcond
    obtain ⟨hsorted, hbound⟩ := ascending_spec n leaves hasc
    have htle : layerLog queries (Nat.log2 n) a ≤ Nat.log2 n := layerLog_le queries _ a
    dsimp only at h
    split at h
    · rename_i fr hclimb
      split at h
      · rename_i layer rest hfill
        have hr : (reduce H a (Nat.log2 n) (layerLog queries (Nat.log2 n) a)
            (Nat.log2 n - layerLog queries (Nat.log2 n) a) layer).head? = some root := by
          simpa using h
        have hsibw := chunks_width (w := dw) siblings.length siblings hsm
        have hunw := chunks_width (w := dw) unreached.length unreached hum
        obtain ⟨c1, c2, c3, -⟩ := climb_spec hH a _ _ _ 0 leaves _ fr [] hclimb hsorted hw hsibw
          (aligned_layerLog queries _ a)
        obtain ⟨hlen, hg, -, hm, -⟩ := fill_spec _ 0 fr _ layer rest [] hfill c2
          (fun _ _ => Nat.zero_le _)
        have hlw : ∀ x ∈ layer, x.length = dw := by
          intro x hx
          rcases hm x hx with ⟨q, hq, rfl⟩ | hx
          · exact c3 q hq
          · exact hunw x hx
        have hred := reduce_spec hH a _ root _ _ layer (by rw [hlen]; congr 1; omega)
          (by omega) (by omega) hlw hr
        intro q hq
        obtain ⟨q', hq', hp⟩ := c1 q hq
        obtain ⟨-, hpos⟩ := hp.pos
        have hq'lt : q'.1 < 2 ^ layerLog queries (Nat.log2 n) a := by
          rw [hpos, Nat.sub_zero, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
            Nat.add_sub_cancel' htle, ← hpow]
          exact hbound q hq
        have hslot := hg q' hq' (by simpa using hq'lt)
        rw [Nat.sub_zero] at hslot
        have hlt : q'.1 < layer.length := by rw [hlen]; exact hq'lt
        have heq : layer[q'.1] = q'.2 := by
          rw [List.getElem?_eq_getElem hlt] at hslot
          exact Option.some_injective _ hslot
        have hrest := hred q'.1 hlt
        rw [heq] at hrest
        exact hp.trans hrest
      · simp at h
    · simp at h
  · simp at h

/-- Two accepted multiproofs against one root that open one index to different
leaf digests give two different preimages of one digest under `H`. -/
theorem walk_binding {H : List (Fin 256) → List (Fin 256)} {dw : ℕ}
    (hH : ∀ x, (H x).length = dw) {root : List (Fin 256)} {n queries queries' : ℕ}
    {leaves leaves' : List (ℕ × List (Fin 256))} {siblings unreached siblings' unreached' :
      List (Fin 256)} {a : Arity}
    (hw : ∀ q ∈ leaves, q.2.length = dw) (hw' : ∀ q ∈ leaves', q.2.length = dw)
    (h : walk H dw root n queries leaves siblings unreached a = true)
    (h' : walk H dw root n queries' leaves' siblings' unreached' a = true) {i : ℕ}
    {d d' : List (Fin 256)} (hd : (i, d) ∈ leaves) (hd' : (i, d') ∈ leaves') (hne : d ≠ d') :
    ∃ x y, x ≠ y ∧ H x = H y :=
  Path.collision (walk_path hH hw h (i, d) hd) (walk_path hH hw' h' (i, d') hd') rfl hne

/-- Two accepted multiproofs against one root that open one index to different contents, each
leaf hashed from its bytes and the tree's tag as `hekate_crypto::merkle::hash_symbol_leaf`
hashes it, give two different preimages of one digest under `H`. -/
theorem walk_binding_contents {H : List (Fin 256) → List (Fin 256)} {dw : ℕ}
    (hH : ∀ x, (H x).length = dw) {root : List (Fin 256)} {n queries queries' : ℕ}
    {leaves leaves' : List (ℕ × List (Fin 256))} {siblings unreached siblings' unreached' :
      List (Fin 256)} {a : Arity}
    (hw : ∀ q ∈ leaves, q.2.length = dw) (hw' : ∀ q ∈ leaves', q.2.length = dw)
    (h : walk H dw root n queries leaves siblings unreached a = true)
    (h' : walk H dw root n queries' leaves' siblings' unreached' a = true) {i : ℕ} {tag : Fin 256}
    {c c' : List (Fin 256)} (hd : (i, H (c ++ [tag])) ∈ leaves)
    (hd' : (i, H (c' ++ [tag])) ∈ leaves') (hne : c ≠ c') :
    ∃ x y, x ≠ y ∧ H x = H y := by
  by_cases e : H (c ++ [tag]) = H (c' ++ [tag])
  · exact ⟨c ++ [tag], c' ++ [tag], fun he => hne (List.append_cancel_right he), e⟩
  · exact walk_binding hH hw hw' h h' hd hd' e

end Hekate.Merkle
