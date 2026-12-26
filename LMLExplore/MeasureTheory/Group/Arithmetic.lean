/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# The σ-algebra of the units of a monoid

Mathlib gives the units `Mˣ` of a monoid `M` with a σ-algebra the σ-algebra pulled back from `M`. If
the singletons of `M` are measurable, then so are those of `Mˣ`. In particular every set of signs
`ε : ℤˣ` is measurable, as `ℤˣ` is finite.

## Main statements

* `Units.instMeasurableSingletonClass`: the units of a monoid with measurable singletons have
  measurable singletons.
-/

public section

/-- The units of a monoid with measurable singletons have measurable singletons. -/
instance Units.instMeasurableSingletonClass {M : Type*} [Monoid M] [MeasurableSpace M]
    [MeasurableSingletonClass M] : MeasurableSingletonClass Mˣ where
  measurableSet_singleton u :=
    ⟨{(u : M)}, measurableSet_singleton _, by ext v; simp [Units.val_inj]⟩
