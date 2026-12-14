-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: AGPL-3.0-only

module

public import Hekate.Tower.Coords
public import Hekate.Tower.Trace

/-!
# The levels GF(2¹⁶) to GF(2²⁵⁶)

Hekate commits its cells in GF(2¹²⁸) and draws its challenges from GF(2²⁵⁶), and every level from
GF(2⁸) up is the field of a column type or of the challenges. hekate-math builds each level as
GF(2^(2m)) = GF(2^m)[X] / (X² + X + τ), an element held as `lo + hi·X`. Here each level is the
one below's `QuadraticAlgebra _ τ 1`, where ω² = τ + ω, an element held as `re + im·ω`, with
hekate-math's τ at each level: τ₈ = 0x20 in GF(2⁸), and above it the τ below times ω, as
hekate-math's `TAU` constants are (`Block16::TAU` = 0x2000 and up).

Each level is a field. The kernel computes Tr τ₈ = 1 (`trace_τ8`),
`trace_mul_omega` carries the trace 1 up to every τ (`trace_τ16` to `trace_τ128`),
and `noRoot_of_trace` turns it into the hypothesis of Mathlib's `Field` instance.

A level is a `def` with its instances given once, each the instance of the `QuadraticAlgebra` it
names. Instance search then stops at the level's name and finds one path, where through an
`abbrev` it would walk every level below, two paths at each.

A level's `Fintype` instance is `noncomputable`: its value lists every element
of the level, which a Lean executable importing this file would build at startup.
-/

@[expose] public section

namespace Hekate

open QuadraticAlgebra

/-- τ over GF(2⁸): x⁵, hekate-math's `Block8::EXTENSION_TAU` = 0x20. -/
def τ8 : GF8 := ⟨0x20#8⟩

theorem trace_τ8 : trace 8 τ8 = 1 := by decide +kernel

instance : Fact (NoRoot τ8) :=
  ⟨noRoot_of_trace GF8.card (by rw [trace_τ8]; exact one_ne_zero)⟩

/-- GF(2¹⁶): hekate-math's `Block16`. -/
def GF16 := QuadraticAlgebra GF8 τ8 1

instance : Field GF16 := (inferInstance : Field (QuadraticAlgebra GF8 τ8 1))
instance : DecidableEq GF16 := (inferInstance : DecidableEq (QuadraticAlgebra GF8 τ8 1))

noncomputable instance : Fintype GF16 := (inferInstance : Fintype (QuadraticAlgebra GF8 τ8 1))

instance : CharP GF16 2 := (inferInstance : CharP (QuadraticAlgebra GF8 τ8 1) 2)
instance : Coords GF16 := (inferInstance : Coords (QuadraticAlgebra GF8 τ8 1))

theorem GF16.card : Fintype.card GF16 = 2 ^ 16 := by
  show Fintype.card (QuadraticAlgebra GF8 τ8 1) = _
  rw [card_quadratic, GF8.card, ← pow_mul]

/-- τ over GF(2¹⁶): τ8·ω, hekate-math's `Block16::TAU` = 0x2000. -/
def τ16 : GF16 := (⟨0, τ8⟩ : QuadraticAlgebra GF8 τ8 1)

theorem trace_τ16 : trace 16 τ16 = 1 := by
  have hτ : (⟨0, τ8⟩ : QuadraticAlgebra GF8 τ8 1) =
      algebraMap GF8 (QuadraticAlgebra GF8 τ8 1) τ8 * ω := by
    ext <;> simp
  have h := trace_mul_omega (τ := τ8) GF8.card τ8
  rw [← hτ, trace_τ8, map_one] at h
  exact h

instance : Fact (NoRoot τ16) :=
  ⟨noRoot_of_trace GF16.card (by rw [trace_τ16]; exact one_ne_zero)⟩

/-- GF(2³²): hekate-math's `Block32`. -/
def GF32 := QuadraticAlgebra GF16 τ16 1

instance : Field GF32 := (inferInstance : Field (QuadraticAlgebra GF16 τ16 1))
instance : DecidableEq GF32 := (inferInstance : DecidableEq (QuadraticAlgebra GF16 τ16 1))

noncomputable instance : Fintype GF32 := (inferInstance : Fintype (QuadraticAlgebra GF16 τ16 1))

instance : CharP GF32 2 := (inferInstance : CharP (QuadraticAlgebra GF16 τ16 1) 2)
instance : Coords GF32 := (inferInstance : Coords (QuadraticAlgebra GF16 τ16 1))

theorem GF32.card : Fintype.card GF32 = 2 ^ 32 := by
  show Fintype.card (QuadraticAlgebra GF16 τ16 1) = _
  rw [card_quadratic, GF16.card, ← pow_mul]

/-- τ over GF(2³²): τ16·ω, hekate-math's `Block32::TAU` = 0x2000_0000. -/
def τ32 : GF32 := (⟨0, τ16⟩ : QuadraticAlgebra GF16 τ16 1)

theorem trace_τ32 : trace 32 τ32 = 1 := by
  have hτ : (⟨0, τ16⟩ : QuadraticAlgebra GF16 τ16 1) =
      algebraMap GF16 (QuadraticAlgebra GF16 τ16 1) τ16 * ω := by
    ext <;> simp
  have h := trace_mul_omega (τ := τ16) GF16.card τ16
  rw [← hτ, trace_τ16, map_one] at h
  exact h

instance : Fact (NoRoot τ32) :=
  ⟨noRoot_of_trace GF32.card (by rw [trace_τ32]; exact one_ne_zero)⟩

/-- GF(2⁶⁴): hekate-math's `Block64`. -/
def GF64 := QuadraticAlgebra GF32 τ32 1

instance : Field GF64 := (inferInstance : Field (QuadraticAlgebra GF32 τ32 1))
instance : DecidableEq GF64 := (inferInstance : DecidableEq (QuadraticAlgebra GF32 τ32 1))

noncomputable instance : Fintype GF64 := (inferInstance : Fintype (QuadraticAlgebra GF32 τ32 1))

instance : CharP GF64 2 := (inferInstance : CharP (QuadraticAlgebra GF32 τ32 1) 2)
instance : Coords GF64 := (inferInstance : Coords (QuadraticAlgebra GF32 τ32 1))

theorem GF64.card : Fintype.card GF64 = 2 ^ 64 := by
  show Fintype.card (QuadraticAlgebra GF32 τ32 1) = _
  rw [card_quadratic, GF32.card, ← pow_mul]

/-- τ over GF(2⁶⁴): τ32·ω, hekate-math's `Block64::TAU` = 0x2000_0000_0000_0000. -/
def τ64 : GF64 := (⟨0, τ32⟩ : QuadraticAlgebra GF32 τ32 1)

theorem trace_τ64 : trace 64 τ64 = 1 := by
  have hτ : (⟨0, τ32⟩ : QuadraticAlgebra GF32 τ32 1) =
      algebraMap GF32 (QuadraticAlgebra GF32 τ32 1) τ32 * ω := by
    ext <;> simp
  have h := trace_mul_omega (τ := τ32) GF32.card τ32
  rw [← hτ, trace_τ32, map_one] at h
  exact h

instance : Fact (NoRoot τ64) :=
  ⟨noRoot_of_trace GF64.card (by rw [trace_τ64]; exact one_ne_zero)⟩

/-- GF(2¹²⁸): hekate-math's `Block128`. -/
def GF128 := QuadraticAlgebra GF64 τ64 1

instance : Field GF128 := (inferInstance : Field (QuadraticAlgebra GF64 τ64 1))
instance : DecidableEq GF128 := (inferInstance : DecidableEq (QuadraticAlgebra GF64 τ64 1))

noncomputable instance : Fintype GF128 := (inferInstance : Fintype (QuadraticAlgebra GF64 τ64 1))

instance : CharP GF128 2 := (inferInstance : CharP (QuadraticAlgebra GF64 τ64 1) 2)
instance : Coords GF128 := (inferInstance : Coords (QuadraticAlgebra GF64 τ64 1))

theorem GF128.card : Fintype.card GF128 = 2 ^ 128 := by
  show Fintype.card (QuadraticAlgebra GF64 τ64 1) = _
  rw [card_quadratic, GF64.card, ← pow_mul]

/-- τ over GF(2¹²⁸): τ64·ω, hekate-math's `Block128::TAU`, bit 125. -/
def τ128 : GF128 := (⟨0, τ64⟩ : QuadraticAlgebra GF64 τ64 1)

theorem trace_τ128 : trace 128 τ128 = 1 := by
  have hτ : (⟨0, τ64⟩ : QuadraticAlgebra GF64 τ64 1) =
      algebraMap GF64 (QuadraticAlgebra GF64 τ64 1) τ64 * ω := by
    ext <;> simp
  have h := trace_mul_omega (τ := τ64) GF64.card τ64
  rw [← hτ, trace_τ64, map_one] at h
  exact h

instance : Fact (NoRoot τ128) :=
  ⟨noRoot_of_trace GF128.card (by rw [trace_τ128]; exact one_ne_zero)⟩

/-- GF(2²⁵⁶): hekate-math's `Block256`, the field every Hekate program is built and proven
over. -/
def GF256 := QuadraticAlgebra GF128 τ128 1

instance : Field GF256 := (inferInstance : Field (QuadraticAlgebra GF128 τ128 1))
instance : DecidableEq GF256 := (inferInstance : DecidableEq (QuadraticAlgebra GF128 τ128 1))

noncomputable instance : Fintype GF256 := (inferInstance : Fintype (QuadraticAlgebra GF128 τ128 1))

instance : CharP GF256 2 := (inferInstance : CharP (QuadraticAlgebra GF128 τ128 1) 2)
instance : Coords GF256 := (inferInstance : Coords (QuadraticAlgebra GF128 τ128 1))

theorem GF256.card : Fintype.card GF256 = 2 ^ 256 := by
  show Fintype.card (QuadraticAlgebra GF128 τ128 1) = _
  rw [card_quadratic, GF128.card, ← pow_mul]

end Hekate
