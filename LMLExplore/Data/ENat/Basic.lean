/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Cast.WithTop
import Mathlib.Order.SuccPred.ENat

/-!
# Extended natural numbers and natural numbers

This file relates `WithTop ℕ` to `ℕ` through the cast `(n : WithTop ℕ)`, which is `Nat.cast`
rather than the coercion `WithTop.some n`, and gives the values of `ENat.toNat` and
`ENat.toENNReal` at terms of type `WithTop ℕ`, such as the values of a stopping time: Mathlib states
them for `ℕ∞`, which is `WithTop ℕ` only up to unfolding its definition.

## Main statements

* `ENat.natCast_toNat_min`: the minimum of `t : WithTop ℕ` and the cast `(n : WithTop ℕ)` is
  finite, so its value as a natural number casts back to it.
* `ENat.natCast_toNat_min_le_toENNReal`: this natural number, cast to `ℝ≥0∞`, is at most
  `ENat.toENNReal t`.
* `ENat.one_le_toNat_min`: the minimum of `t ≥ 1` and `n ≥ 1`, as a natural number, is at
  least `1`.
* `ENat.toENNReal_withTop_add`: `ENat.toENNReal (s + t) = ENat.toENNReal s + ENat.toENNReal t` for
  `s t : WithTop ℕ`.
* `ENat.toReal_toENNReal`: the real number of `ENat.toENNReal t` is `ENat.toNat t`, both being `0`
  for `t = ⊤`.
* `ENat.toNat_withTop_natCast`, `ENat.toENNReal_withTop_natCast`: the values of `ENat.toNat` and
  `ENat.toENNReal` at the cast `(n : WithTop ℕ)` of a natural number; `ENat.toENNReal_withTop_zero`
  and `ENat.toENNReal_withTop_one` are the cases of `0` and `1`.
* `ENat.toENNReal_withTop_sub`: `ENat.toENNReal (s - t) = ENat.toENNReal s - ENat.toENNReal t` for
  `s t : WithTop ℕ`.
* `WithTop.untopA_natCast`, `WithTop.natCast_untopA`: `WithTop.untopA` inverts the cast
  `ℕ → WithTop ℕ` on finite values, on which it is `ENat.toNat` (`WithTop.untopA_eq_toNat`).
* `WithTop.natCast_untopA_le_toENNReal`: the cast of `t.untopA` to `ℝ≥0∞` is at most
  `ENat.toENNReal t`, for every `t : WithTop ℕ`.
* `WithTop.one_le_iff_ne_zero`: an element of `WithTop ℕ` is at least `1` iff it is not `0`.
* `WithTop.ne_top_of_le_natCast`: an element below the cast of a natural number is finite.
* `WithTop.exists_eq_natCast_of_ne_top`, `WithTop.exists_eq_natCast_of_forall_ne_top`: a finite
  element of `WithTop ℕ` is the cast of a natural number, and a function with finite values in
  `WithTop ℕ` is the cast of a function with values in `ℕ`.
* `WithTop.setOf_natCast_lt_eq_coe_range`: for a finite `x : WithTop ℕ`, the set of the natural
  numbers `t < x` is `Finset.range (ENat.toNat x)`.

## Implementation notes

`ENat.toReal_toENNReal` is adapted from
`Ramdas2026Complete/ForLMLExplore/EValues/InformationBound/AlarmTime.lean` in
`RemyDegenne/Ramdas2026Complete` at commit `2f4e03df30bb`.
-/

public section

open scoped ENNReal

namespace ENat

/-- The value of `ENat.toNat` at the cast `(n : WithTop ℕ)` of a natural number is `n`. This is
`ENat.toNat_natCast` with the cast into `WithTop ℕ`, as in the values of a random time: `simp` and
`rw` do not apply `ENat.toNat_natCast` to such terms, which are not `ℕ∞`-typed up to reducible
transparency. -/
@[simp]
theorem toNat_withTop_natCast (n : ℕ) : ENat.toNat (n : WithTop ℕ) = n :=
  ENat.toNat_natCast n

/-- The value of `ENat.toENNReal` at the cast `(n : WithTop ℕ)` of a natural number is `n`. This is
`ENat.toENNReal_coe` with the cast into `WithTop ℕ`. -/
@[simp]
theorem toENNReal_withTop_natCast (n : ℕ) : ENat.toENNReal (n : WithTop ℕ) = n :=
  ENat.toENNReal_coe n

/-- The value of `ENat.toENNReal` at `(0 : WithTop ℕ)` is `0`. -/
@[simp]
theorem toENNReal_withTop_zero : ENat.toENNReal (0 : WithTop ℕ) = 0 :=
  ENat.toENNReal_zero

/-- The value of `ENat.toENNReal` at `(1 : WithTop ℕ)` is `1`. -/
@[simp]
theorem toENNReal_withTop_one : ENat.toENNReal (1 : WithTop ℕ) = 1 :=
  ENat.toENNReal_one

/-- The truncated difference `s - t` in `WithTop ℕ` maps to `ENat.toENNReal s - ENat.toENNReal t`.
This is `ENat.toENNReal_sub` with the subtraction of `WithTop ℕ`, as in the time `τ ω - n` that a
random time `τ` takes after the time `n`. -/
@[simp]
theorem toENNReal_withTop_sub (s t : WithTop ℕ) :
    ENat.toENNReal (s - t : WithTop ℕ) = ENat.toENNReal s - ENat.toENNReal t :=
  ENat.toENNReal_sub s t

/-- The minimum of `t : WithTop ℕ` and the cast `(n : WithTop ℕ)` is finite, so its value as a
natural number casts back to it. -/
theorem natCast_toNat_min (t : WithTop ℕ) (n : ℕ) :
    ((ENat.toNat (min t n : WithTop ℕ) : ℕ) : WithTop ℕ) = min t n :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_right _ _))

/-- The minimum of `t : WithTop ℕ` and the cast `(n : WithTop ℕ)`, read as a natural number and cast
to `ℝ≥0∞`, is at most `ENat.toENNReal t`. -/
theorem natCast_toNat_min_le_toENNReal (t : WithTop ℕ) (n : ℕ) :
    ((ENat.toNat (min t n : WithTop ℕ) : ℕ) : ℝ≥0∞) ≤ ENat.toENNReal t := by
  rw [← toENNReal_withTop_natCast, natCast_toNat_min]
  exact ENat.toENNReal_mono (min_le_left _ _)

/-- The minimum of `t ≥ 1` and a natural number `n ≥ 1`, as a natural number, is at least `1`. -/
theorem one_le_toNat_min {t : WithTop ℕ} (ht : 1 ≤ t) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ ENat.toNat (min t n : WithTop ℕ) := by
  rw [← Nat.cast_le (α := WithTop ℕ), natCast_toNat_min, Nat.cast_one]
  exact le_min ht (mod_cast hn)

/-- The sum `s + t` in `WithTop ℕ` maps to `ENat.toENNReal s + ENat.toENNReal t`. This is
`ENat.toENNReal_add` with the addition of `WithTop ℕ`, as in `n + τ ω` for a random time `τ` with
values in `WithTop ℕ`: `simp` does not apply `ENat.toENNReal_add` to such terms, which are not
`ℕ∞`-typed up to reducible transparency. -/
@[simp]
theorem toENNReal_withTop_add (s t : WithTop ℕ) :
    ENat.toENNReal (s + t : WithTop ℕ) = ENat.toENNReal s + ENat.toENNReal t :=
  ENat.toENNReal_add s t

/-- The real number of `ENat.toENNReal t` is `ENat.toNat t`, both being `0` for `t = ⊤`. -/
@[simp]
theorem toReal_toENNReal (t : WithTop ℕ) : (ENat.toENNReal t).toReal = ENat.toNat t := by
  cases t using ENat.recTopCoe <;> simp

end ENat

namespace WithTop

/-- `WithTop.untopA` of the cast `(n : WithTop ℕ)` is `n`. -/
@[simp]
theorem untopA_natCast (n : ℕ) : (n : WithTop ℕ).untopA = n := by
  rw [Nat.cast_withTop, untopA_eq_untop coe_ne_top, untop_coe]

/-- The value `x.untopA` of a finite `x : WithTop ℕ` casts back to `x`. -/
theorem natCast_untopA {x : WithTop ℕ} (hx : x ≠ ⊤) : (x.untopA : WithTop ℕ) = x := by
  rw [Nat.cast_withTop, untopA_eq_untop hx, coe_untop]

/-- The value `x.untopA` of a finite `x : WithTop ℕ` is `ENat.toNat x`. -/
theorem untopA_eq_toNat {x : WithTop ℕ} (hx : x ≠ ⊤) : x.untopA = ENat.toNat x := by
  rw [← ENat.toNat_withTop_natCast x.untopA, natCast_untopA hx]

/-- The value `t.untopA` of `t : WithTop ℕ`, cast to `ℝ≥0∞`, is at most `ENat.toENNReal t`. -/
theorem natCast_untopA_le_toENNReal (t : WithTop ℕ) : (t.untopA : ℝ≥0∞) ≤ ENat.toENNReal t := by
  rcases eq_or_ne t ⊤ with rfl | ht
  · exact le_top.trans_eq ENat.toENNReal_top.symm
  · rw [← ENat.toENNReal_withTop_natCast]
    exact ENat.toENNReal_le.2 (natCast_untopA ht).le

/-- An element of `WithTop ℕ` is at least `1` iff it is not `0`. This is `Order.one_le_iff_ne_zero`
with the order, `0` and `1` of `WithTop ℕ`, as in the values of a random time: `ℕ∞` unfolds to
`WithTop ℕ`, on which the instance `SuccAddOrder` of `ℕ∞` is not found. -/
theorem one_le_iff_ne_zero {x : WithTop ℕ} : 1 ≤ x ↔ x ≠ 0 :=
  Order.one_le_iff_ne_zero (α := ℕ∞)

/-- An element of `WithTop α` below the cast `(n : WithTop α)` of a natural number is finite. -/
theorem ne_top_of_le_natCast {α : Type*} [AddMonoidWithOne α] [PartialOrder α] {x : WithTop α}
    {n : ℕ} (h : x ≤ n) : x ≠ ⊤ :=
  ne_top_of_le_ne_top (natCast_ne_top n) h

/-- A finite element of `WithTop ℕ` is the cast `(n : WithTop ℕ)` of a natural number. Unlike
`ENat.ne_top_iff_exists`, stated for `ℕ∞`, the cast is the one into `WithTop ℕ`, so the equation
rewrites terms of type `WithTop ℕ`. -/
theorem exists_eq_natCast_of_ne_top {x : WithTop ℕ} (hx : x ≠ ⊤) : ∃ n : ℕ, x = n :=
  ⟨x.untopA, (natCast_untopA hx).symm⟩

/-- For a finite `x : WithTop ℕ`, the set of the natural numbers `t < x` is
`Finset.range (ENat.toNat x)`. -/
theorem setOf_natCast_lt_eq_coe_range {x : WithTop ℕ} (hx : x ≠ ⊤) :
    {t : ℕ | (t : WithTop ℕ) < x} = Finset.range (ENat.toNat x) := by
  obtain ⟨n, rfl⟩ := exists_eq_natCast_of_ne_top hx
  ext t
  simp

/-- A function with finite values in `WithTop ℕ` is the cast of a function with values in `ℕ`. -/
theorem exists_eq_natCast_of_forall_ne_top {α : Type*} {f : α → WithTop ℕ} (h : ∀ a, f a ≠ ⊤) :
    ∃ g : α → ℕ, f = fun a ↦ (g a : WithTop ℕ) :=
  ⟨fun a ↦ (f a).untopA, funext fun a ↦ (natCast_untopA (h a)).symm⟩

end WithTop
