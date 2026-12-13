-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Ring

/-!
# The transcript's bytes

hekate's Fiat-Shamir transcript is one running hash over a stream of bytes, and a challenge
reads the leading bytes of the stream's digest through its label (`Transcript::challenge_field`,
`hekate_crypto::transcript::Transcript`). A challenge binds what was absorbed before it only if
the stream determines it, which fails when two different transcripts write one stream.

hekate frames each operation to rule that out. A label is its bytes zero-padded
to a multiple of eight, with no length of its own (`absorb_label`). A message
carries its length as eight little-endian bytes, a `u64` is eight bytes, a field
element has its type's width and a list of field elements carries its count, each
payload padded to a multiple of eight, and a challenge re-absorbs its digest
(`append_message`, `append_u64`, `append_field`, `append_field_list`, `squeeze`).

A label alone is ambiguous, "ab" and "ab\0" padding to the same eight bytes, and the stream
is therefore decoded against what the verifier knows of each operation before reading it, its
kind, label and widths (`Shape`). Against its shape every operation decodes in front of any
continuation (`Op.bytes_append_inj`). Two transcripts with one list of shapes that write one
stream are one transcript (`encode_append_inj`), and two whose streams agree up to any operation
agree on every operation before it (`take_eq_of_encode`), the property
`Hekate.Transcript.Schedule` builds on for each challenge.
-/

@[expose] public section

namespace Hekate.Transcript

/-- `Transcript::pad`: zeros up to the next multiple of eight. -/
def pad (n : ℕ) : List (Fin 256) := List.replicate ((8 - n % 8) % 8) 0

/-- `Transcript::absorb_label`: the label's bytes and their padding. -/
def labelBytes (label : List (Fin 256)) : List (Fin 256) := label ++ pad label.length

/-- The `k` low bytes of `v`, least significant first (`u64::to_le_bytes` for `k = 8`). -/
def leBytes : ℕ → ℕ → List (Fin 256)
  | 0, _ => []
  | k + 1, v => ⟨v % 256, Nat.mod_lt _ (by norm_num)⟩ :: leBytes k (v / 256)

/-- The number that little-endian bytes stand for. -/
def fromLE : List (Fin 256) → ℕ
  | [] => 0
  | b :: bs => b.val + 256 * fromLE bs

theorem length_leBytes (k v : ℕ) : (leBytes k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [leBytes, ih]

theorem fromLE_leBytes (k v : ℕ) : fromLE (leBytes k v) = v % 256 ^ k := by
  induction k generalizing v with
  | zero => exact (Nat.mod_one v).symm
  | succ k ih =>
    simp only [leBytes, fromLE, ih]
    rw [pow_succ', Nat.mod_mul]

theorem leBytes_inj {k v v' : ℕ} (hv : v < 256 ^ k) (hv' : v' < 256 ^ k)
    (h : leBytes k v = leBytes k v') : v = v' := by
  have := congrArg fromLE h
  rwa [fromLE_leBytes, fromLE_leBytes, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv'] at this

/-- Lists of equal-width chunks with one count are determined by their concatenation. -/
theorem flatten_inj_of_width {w : ℕ} :
    ∀ {es es' : List (List (Fin 256))} {s s' : List (Fin 256)}, es.length = es'.length →
      (∀ e ∈ es, e.length = w) → (∀ e ∈ es', e.length = w) →
      es.flatten ++ s = es'.flatten ++ s' → es = es' ∧ s = s'
  | [], [], _, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | e :: es, e' :: es', s, s', hn, hw, hw', h => by
    simp only [List.flatten_cons, List.append_assoc] at h
    obtain ⟨rfl, hrest⟩ := List.append_inj h
      ((hw e (by simp)).trans (hw' e' (by simp)).symm)
    obtain ⟨rfl, rfl⟩ := flatten_inj_of_width (by simpa using hn)
      (fun x hx => hw x (by simp [hx])) (fun x hx => hw' x (by simp [hx])) hrest
    exact ⟨rfl, rfl⟩

/-- What the verifier knows of an operation before reading it: its kind, its label and its
widths. -/
inductive Shape where
  | message (label : List (Fin 256))
  | u64 (label : List (Fin 256))
  | field (label : List (Fin 256)) (width : ℕ)
  | fieldList (label : List (Fin 256)) (width : ℕ)
  | challenge (label : List (Fin 256)) (width : ℕ)
deriving DecidableEq

/-- One transcript operation as the verifier performs it. -/
inductive Op where
  /-- `Transcript::append_message`: a label and a payload. -/
  | message (label payload : List (Fin 256))
  /-- `Transcript::append_u64`. -/
  | u64 (label : List (Fin 256)) (value : ℕ)
  /-- `Transcript::append_field`: an element serialized in `width` bytes. -/
  | field (label : List (Fin 256)) (width : ℕ) (bytes : List (Fin 256))
  /-- `Transcript::append_field_list`: elements serialized in `width` bytes each, as
  `hekate_crypto::hashers::Hasher::update_fields` writes them. -/
  | fieldList (label : List (Fin 256)) (width : ℕ) (elems : List (List (Fin 256)))
  /-- `Transcript::squeeze`: the label, then the `width`-byte digest of the stream before it. -/
  | challenge (label : List (Fin 256)) (width : ℕ) (digest : List (Fin 256))

namespace Op

def shape : Op → Shape
  | message l _ => .message l
  | u64 l _ => .u64 l
  | field l w _ => .field l w
  | fieldList l w _ => .fieldList l w
  | challenge l w _ => .challenge l w

/-- The operation fits its shape: a payload and a count below 2⁶⁴, a `u64` below 2⁶⁴, and every
element and digest of its declared width. -/
def Valid : Op → Prop
  | message _ p => p.length < 2 ^ 64
  | u64 _ v => v < 2 ^ 64
  | field _ w b => b.length = w
  | fieldList _ w es => es.length < 2 ^ 64 ∧ ∀ e ∈ es, e.length = w
  | challenge _ w d => d.length = w

/-- The bytes the operation writes into the hash. -/
def bytes : Op → List (Fin 256)
  | message l p => labelBytes l ++ leBytes 8 p.length ++ p ++ pad p.length
  | u64 l v => labelBytes l ++ leBytes 8 v
  | field l _ b => labelBytes l ++ b ++ pad b.length
  | fieldList l _ es =>
    labelBytes l ++ leBytes 8 es.length ++ es.flatten ++ pad es.flatten.length
  | challenge l _ d => labelBytes l ++ d

/-- Against its shape an operation decodes in front of any continuation. -/
theorem bytes_append_inj {o o' : Op} {s s' : List (Fin 256)} (hs : o.shape = o'.shape)
    (hv : o.Valid) (hv' : o'.Valid) (h : o.bytes ++ s = o'.bytes ++ s') : o = o' ∧ s = s' := by
  have h64 : (2 : ℕ) ^ 64 = 256 ^ 8 := by norm_num
  cases o <;> cases o' <;> simp only [shape, reduceCtorEq, Shape.message.injEq,
    Shape.u64.injEq, Shape.field.injEq, Shape.fieldList.injEq, Shape.challenge.injEq] at hs
  · case message.message l p l' p' =>
    subst hs
    simp only [bytes, List.append_assoc] at h
    have h1 := List.append_cancel_left h
    obtain ⟨hlen, h2⟩ := List.append_inj h1 (by simp [length_leBytes])
    have hp : p.length = p'.length :=
      leBytes_inj (h64 ▸ hv) (h64 ▸ hv') hlen
    obtain ⟨rfl, h3⟩ := List.append_inj h2 hp
    exact ⟨rfl, List.append_cancel_left h3⟩
  · case u64.u64 l v l' v' =>
    subst hs
    simp only [bytes, List.append_assoc] at h
    obtain ⟨hb, rfl⟩ := List.append_inj (List.append_cancel_left h)
      (by simp [length_leBytes])
    exact ⟨by rw [leBytes_inj (h64 ▸ hv) (h64 ▸ hv') hb], rfl⟩
  · case field.field l w b l' w' b' =>
    obtain ⟨rfl, rfl⟩ := hs
    simp only [bytes, List.append_assoc] at h
    obtain ⟨rfl, h2⟩ := List.append_inj (List.append_cancel_left h)
      (hv.trans hv'.symm)
    exact ⟨rfl, List.append_cancel_left h2⟩
  · case fieldList.fieldList l w es l' w' es' =>
    obtain ⟨rfl, rfl⟩ := hs
    simp only [bytes, List.append_assoc] at h
    obtain ⟨hn, h2⟩ := List.append_inj (List.append_cancel_left h)
      (by simp [length_leBytes])
    have hcount : es.length = es'.length := leBytes_inj (h64 ▸ hv.1) (h64 ▸ hv'.1) hn
    obtain ⟨rfl, h3⟩ := flatten_inj_of_width hcount hv.2 hv'.2 h2
    exact ⟨rfl, List.append_cancel_left h3⟩
  · case challenge.challenge l w d l' w' d' =>
    obtain ⟨rfl, rfl⟩ := hs
    simp only [bytes, List.append_assoc] at h
    obtain ⟨rfl, rfl⟩ := List.append_inj (List.append_cancel_left h) (hv.trans hv'.symm)
    exact ⟨rfl, rfl⟩

end Op

/-- The stream a transcript writes, digests included. -/
def encode (ops : List Op) : List (Fin 256) := ops.flatMap Op.bytes

/-- Two transcripts of one shape, every operation valid, that write one stream in front of any
continuations, are one transcript. -/
theorem encode_append_inj :
    ∀ {ops ops' : List Op} {s s' : List (Fin 256)}, ops.map Op.shape = ops'.map Op.shape →
      (∀ o ∈ ops, o.Valid) → (∀ o ∈ ops', o.Valid) →
      encode ops ++ s = encode ops' ++ s' → ops = ops' ∧ s = s'
  | [], [], _, _, _, _, _, h => ⟨rfl, by simpa [encode] using h⟩
  | o :: ops, o' :: ops', s, s', hs, hv, hv', h => by
    simp only [List.map_cons, List.cons.injEq] at hs
    simp only [encode, List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, hrest⟩ := Op.bytes_append_inj hs.1 (hv o (by simp)) (hv' o' (by simp)) h
    obtain ⟨rfl, rfl⟩ := encode_append_inj hs.2 (fun x hx => hv x (by simp [hx]))
      (fun x hx => hv' x (by simp [hx])) (by simpa [encode] using hrest)
    exact ⟨rfl, rfl⟩

/-- The stream up to any operation determines every operation before it: two transcripts with one
list of shapes, every operation valid, whose streams agree up to their `k`-th operation agree on
the `k` operations before it. -/
theorem take_eq_of_encode {ops ops' : List Op} (hs : ops.map Op.shape = ops'.map Op.shape)
    (hv : ∀ o ∈ ops, o.Valid) (hv' : ∀ o ∈ ops', o.Valid) (k : ℕ)
    (h : encode (ops.take k) = encode (ops'.take k)) : ops.take k = ops'.take k :=
  (encode_append_inj (s := []) (s' := []) (by rw [List.map_take, List.map_take, hs])
    (fun o ho => hv o (List.mem_of_mem_take ho)) (fun o ho => hv' o (List.mem_of_mem_take ho))
    (by simpa using h)).1

end Hekate.Transcript
