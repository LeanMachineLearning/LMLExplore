/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Monotonicity and growth of the integer square root

`Nat.sqrt` is monotone, as `Real.sqrt` is (`Real.sqrt_monotone`), and tends to `∞`, as `Real.sqrt`
does (`Real.tendsto_sqrt_atTop`). With `Monotone.pow_const`, the time map `k ↦ Nat.sqrt k ^ 2`,
which rounds `k` down to a perfect square, is monotone: it is the clock of a filtration sampled at
the ends of the blocks `[j ^ 2, (j + 1) ^ 2)` of observations.

## Main statements

* `Nat.sqrt_monotone`: `Nat.sqrt` is monotone.
* `Nat.tendsto_sqrt_atTop`: `Nat.sqrt` tends to `∞`.
-/

public section

open Filter

namespace Nat

/-- The integer square root is monotone. -/
theorem sqrt_monotone : Monotone Nat.sqrt := fun _ _ h ↦ sqrt_le_sqrt h

/-- The integer square root tends to `∞`. -/
theorem tendsto_sqrt_atTop : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.2 fun b ↦ ⟨b ^ 2, fun _ hk ↦ Nat.le_sqrt'.2 hk⟩

end Nat
